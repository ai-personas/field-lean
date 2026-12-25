import FieldLean.ConstructiveReal
import FieldLean.ConstructiveCalculus
import FieldLean.ConstructiveAnalysisExp

set_option autoImplicit false

namespace AxiomaticCircuits

/-!
# Constructive Multi-Node MNA Continuum ODE & Itoh-Abe Midpoint Convergence

Closes Frontier Gap 3 in zero-axiom stock Lean 4.15.0 (`Init`-only, `0` `simp`, `0` `funext`):
1. Multi-node `CauchyReal` incidence calculus, exact Tellegen coboundary-divergence duality
   (`mnaReal_tellegen_adjoint`, `mnaReal_tellegen_orthog`), and skew-symmetric multi-port
   gyrator quadratic-form neutrality (`mnaReal_skew_gyrator_quadForm_zero`).
2. General constructive uniform-derivative antitone theorem (`hasUniformDeriv_nonpos_antitone`)
   without requiring uniform continuity of the derivative, nonlinear passive
   `ContinuumMnaNetwork V E` ODE formulation (`IsContinuumMnaSolutionOn` over `HasUniformDeriv`),
   constructive Lyapunov contraction, and continuum IVP uniqueness
   (`continuumMna_contraction_and_ivp_unique`).
3. Unconditional Itoh-Abe / implicit-midpoint step energy dissipation balance for arbitrary
   non-negative step sizes `h` (`itohAbe_midpoint_step_energy_balance`).
4. Global `O(h^2)` (`h^4` squared capacitive energy and unweighted nodal `l^2` error)
   convergence of implicit-midpoint trajectories to the exact continuum MNA trajectory
   (`itohAbe_midpoint_converges_to_continuumMna`) via square-completion Young absorption
   and telescoping induction on `N : Nat`, with zero Gronwall exponential blowup in branch
   Lipschitz slope and zero small-`h` step restriction.
5. Concrete 2-node gyrator-coupled RC witness with transcendental `realExp` trajectory
   (`twoNodeExpGyrator_isContinuumMnaSolution`) and concrete discrete convergence witnesses.
-/

private theorem cmo_mul_sub_l (x y z : CauchyReal) :
    realMul x (realSub y z) ≈ᵣ realSub (realMul x y) (realMul x z) :=
  realEquiv_trans (realMul_congr (realEquiv_refl x) (realSub_eq_add_neg y z))
    (realEquiv_trans (realLeft_distrib x y (realNeg z))
      (realEquiv_trans (realAdd_congr (realEquiv_refl _) (realMul_neg_right x z))
        (realEquiv_symm (realSub_eq_add_neg (realMul x y) (realMul x z)))))

private theorem cmo_mul_sub_r (x y z : CauchyReal) :
    realMul (realSub x y) z ≈ᵣ realSub (realMul x z) (realMul y z) :=
  realEquiv_trans (realMul_comm (realSub x y) z)
    (realEquiv_trans (cmo_mul_sub_l z x y)
      (realSub_congr (realMul_comm z x) (realMul_comm z y)))

private theorem cmo_le_of_sub_nonpos {a b : CauchyReal}
    (h : realSub a b ≤ᵣ realZero) : a ≤ᵣ b := by
  have h1 : realAdd (realSub a b) b ≤ᵣ realAdd realZero b :=
    realAdd_le_add h (realLe_refl b)
  have hL : realAdd (realSub a b) b ≈ᵣ a :=
    realEquiv_trans (realAdd_congr (realSub_eq_add_neg a b) (realEquiv_refl b))
      (realEquiv_trans (realAdd_assoc a (realNeg b) b)
        (realEquiv_trans (realAdd_congr (realEquiv_refl a) (realNeg_add_cancel b))
          (realAdd_zero a)))
  exact realLe_congr hL (realZero_add b) h1

private theorem cmo_sub_zero_imp_equiv {a b : CauchyReal}
    (h : realSub a b ≈ᵣ realZero) : a ≈ᵣ b := by
  have h1 : realAdd (realSub a b) b ≈ᵣ realAdd realZero b :=
    realAdd_congr h (realEquiv_refl b)
  have hL : a ≈ᵣ realAdd (realSub a b) b :=
    realEquiv_symm
      (realEquiv_trans (realAdd_congr (realSub_eq_add_neg a b) (realEquiv_refl b))
        (realEquiv_trans (realAdd_assoc a (realNeg b) b)
          (realEquiv_trans (realAdd_congr (realEquiv_refl a) (realNeg_add_cancel b))
            (realAdd_zero a))))
  exact realEquiv_trans hL (realEquiv_trans h1 (realZero_add b))

private theorem cmo_equiv_imp_sub_zero {a b : CauchyReal}
    (h : a ≈ᵣ b) : realSub a b ≈ᵣ realZero :=
  realEquiv_trans (realSub_congr h (realEquiv_refl b)) (realSub_self b)

private theorem cmo_zero_le_one : realZero ≤ᵣ realOne :=
  realLe_congr (realEquiv_refl realZero) (realMul_one realOne) (realSq_nonneg realOne)

private theorem cmo_rat_le_trans {a b c : FieldLeanRat}
    (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  (realOfRat_le_iff a c).mp
    (realLe_trans ((realOfRat_le_iff a b).mpr h1) ((realOfRat_le_iff b c).mpr h2))

private theorem cmo_realOfNat_nonneg (n : Nat) : realZero ≤ᵣ realOfNat n :=
  (realOfRat_le_iff 0 (ratNatCast n)).mpr (ratNatCast_nonneg n)

private theorem cmo_realOfNat_add (a b : Nat) :
    realAdd (realOfNat a) (realOfNat b) ≈ᵣ realOfNat (a + b) := by
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  show ratAbs ((ratNatCast a + ratNatCast b) - ratNatCast (a + b)) ≤ invSucc k
  rw [← ratNatCast_add, sub_self, ratAbs_zero]
  exact invSucc_nonneg k

private theorem cmo_one_eq_realOfNat_one : realOne ≈ᵣ realOfNat 1 :=
  (realOfRat_equiv_iff 1 (ratNatCast 1)).mpr (Eq.symm ratNatCast_one)

private theorem cmo_realOfNat_succ_mul_invSucc_cancel (b m : Nat) :
    realMul (realOfNat (b + 1)) (realOfRat (invSucc ((b + 1) * (m + 1) - 1))) ≈ᵣ
      realOfRat (invSucc m) := by
  intro j
  refine ⟨0, fun _ _ => ?_⟩
  show ratAbs (ratNatCast (b + 1) * invSucc ((b + 1) * (m + 1) - 1) - invSucc m) ≤ invSucc j
  rw [@invSucc_mul_eq b m, sub_self, ratAbs_zero]
  exact invSucc_nonneg j

private theorem cmo_pos_and_invPos_nonneg {x : CauchyReal} (hx : RealPos x) :
    realZero ≤ᵣ x ∧ realZero ≤ᵣ realInvPos x hx := by
  have hxNn : realZero ≤ᵣ x := by
    intro k
    refine ⟨hx.start, fun n hn => ?_⟩
    have h0 : (0 : FieldLeanRat) ≤ x.seq n :=
      cmo_rat_le_trans (invSucc_nonneg hx.idx) (hx.bound n hn)
    have h1 := ord_add_le_add_right (invSucc_nonneg k) (x.seq n)
    rw [zero_add, add_comm] at h1
    exact cmo_rat_le_trans h0 h1
  have hProd : realZero ≤ᵣ realMul x (realMul (realInvPos x hx) (realInvPos x hx)) :=
    realMul_nonneg hxNn (realSq_nonneg (realInvPos x hx))
  have hId : realMul x (realMul (realInvPos x hx) (realInvPos x hx)) ≈ᵣ realInvPos x hx :=
    realEquiv_trans (realEquiv_symm (realMul_assoc x (realInvPos x hx) (realInvPos x hx)))
      (realEquiv_trans (realMul_congr (realMul_invPos_cancel x hx) (realEquiv_refl _))
        (realOne_mul (realInvPos x hx)))
  exact ⟨hxNn, realLe_congr (realEquiv_refl realZero) hId hProd⟩

def cmoTwo : CauchyReal := realAdd realOne realOne
def cmoFour : CauchyReal := realAdd cmoTwo cmoTwo

private theorem cmoTwo_mul_two : realMul cmoTwo cmoTwo ≈ᵣ cmoFour :=
  realEquiv_trans
    (realRight_distrib realOne realOne cmoTwo)
    (realAdd_congr (realOne_mul cmoTwo) (realOne_mul cmoTwo))

private theorem cmoTwo_eq_rat : cmoTwo ≈ᵣ realOfRat (ratNatCast 2) := by
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  show ratAbs ((1 + 1) - ratNatCast 2) ≤ invSucc k
  have h2 : ratNatCast 2 = 1 + 1 := by
    rw [ratNatCast_add 1 1, ratNatCast_one]
  rw [h2, sub_self, ratAbs_zero]
  exact invSucc_nonneg k

private def cmoTwoRatPos : RealPos (realOfRat (ratNatCast 2)) :=
  realPos_of_rat_pos (ratNatCast_pos 1)

private def cmoHalf : CauchyReal :=
  realInvPos (realOfRat (ratNatCast 2)) cmoTwoRatPos

private theorem cmoTwo_nonneg : realZero ≤ᵣ cmoTwo :=
  realLe_congr (realZero_add realZero) (realEquiv_refl cmoTwo)
    (realAdd_le_add cmo_zero_le_one cmo_zero_le_one)

private theorem cmoFour_nonneg : realZero ≤ᵣ cmoFour :=
  realLe_congr (realZero_add realZero) (realEquiv_refl cmoFour)
    (realAdd_le_add cmoTwo_nonneg cmoTwo_nonneg)

private theorem cmoHalf_nonneg : realZero ≤ᵣ cmoHalf :=
  (cmo_pos_and_invPos_nonneg cmoTwoRatPos).2

private theorem cmoTwo_mul_half : realMul cmoTwo cmoHalf ≈ᵣ realOne :=
  realEquiv_trans
    (realMul_congr cmoTwo_eq_rat (realEquiv_refl cmoHalf))
    (realMul_invPos_cancel (realOfRat (ratNatCast 2)) cmoTwoRatPos)

private theorem cmo_double_as_two_prod (x : CauchyReal) :
    realAdd x x ≈ᵣ realMul cmoTwo x :=
  realEquiv_symm
    (realEquiv_trans (realRight_distrib realOne realOne x)
      (realAdd_congr (realOne_mul x) (realOne_mul x)))

private theorem cmo_half_mul_double (x : CauchyReal) :
    realMul cmoHalf (realAdd x x) ≈ᵣ x :=
  realEquiv_trans
    (realMul_congr (realEquiv_refl cmoHalf) (cmo_double_as_two_prod x))
    (realEquiv_trans
      (realEquiv_symm (realMul_assoc cmoHalf cmoTwo x))
      (realEquiv_trans
        (realMul_congr
          (realEquiv_trans (realMul_comm cmoHalf cmoTwo) cmoTwo_mul_half)
          (realEquiv_refl x))
        (realOne_mul x)))

private theorem cmo_zero_of_double_zero {s : CauchyReal}
    (h : realAdd s s ≈ᵣ realZero) : s ≈ᵣ realZero :=
  realEquiv_trans (realEquiv_symm (cmo_half_mul_double s))
    (realEquiv_trans (realMul_congr (realEquiv_refl cmoHalf) h)
      (realMul_zero_right cmoHalf))

private theorem cmo_le_zero_of_forall_invSucc {x : CauchyReal}
    (h : ∀ k : Nat, x ≤ᵣ realOfRat (invSucc k)) : x ≤ᵣ realZero := by
  intro k
  obtain ⟨N, hN⟩ := h (2 * k + 1) (2 * k + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hStep : x.seq n ≤ invSucc (2 * k + 1) + invSucc (2 * k + 1) := hN n hn
  rw [invSucc_add_invSucc_eq k] at hStep
  show x.seq n ≤ 0 + invSucc k
  rw [zero_add]
  exact hStep

private theorem cmo_half_le_one : cmoHalf ≤ᵣ realOne := by
  have hDouble : realAdd cmoHalf cmoHalf ≈ᵣ realOne :=
    realEquiv_trans (cmo_double_as_two_prod cmoHalf) cmoTwo_mul_half
  exact realLe_congr (realAdd_zero cmoHalf) hDouble
    (realAdd_le_add (realLe_refl cmoHalf) cmoHalf_nonneg)

private theorem cmo_sq_zero_le_zero {x : CauchyReal}
    (hx2 : realMul x x ≈ᵣ realZero) : x ≤ᵣ realZero := by
  apply cmo_le_zero_of_forall_invSucc
  intro k
  let eps : CauchyReal := realOfRat (invSucc k)
  have hEpsPos : RealPos eps := realPos_of_rat_pos (invSucc_pos k)
  have hEpsNn : realZero ≤ᵣ eps := realOfRat_invSucc_nonneg k
  let y : CauchyReal := realMul x (realInvPos eps hEpsPos)
  have hy2 : realMul y y ≈ᵣ realZero := by
    have hSwap : realMul y y ≈ᵣ
        realMul (realMul x x) (realMul (realInvPos eps hEpsPos) (realInvPos eps hEpsPos)) :=
      realEquiv_trans (realMul_assoc x (realInvPos eps hEpsPos) y)
        (realEquiv_trans
          (realMul_congr (realEquiv_refl x)
            (realEquiv_trans
              (realEquiv_symm (realMul_assoc (realInvPos eps hEpsPos) x (realInvPos eps hEpsPos)))
              (realEquiv_trans
                (realMul_congr (realMul_comm (realInvPos eps hEpsPos) x) (realEquiv_refl _))
                (realMul_assoc x (realInvPos eps hEpsPos) (realInvPos eps hEpsPos)))))
          (realEquiv_symm (realMul_assoc x x _)))
    exact realEquiv_trans hSwap
      (realEquiv_trans (realMul_congr hx2 (realEquiv_refl _)) (realMul_zero_left _))
  have hSq : realZero ≤ᵣ realMul (realSub y realOne) (realSub y realOne) :=
    realSq_nonneg (realSub y realOne)
  have hExp : realMul (realSub y realOne) (realSub y realOne) ≈ᵣ
      realSub realOne (realAdd y y) := by
    have h1 : realMul (realSub y realOne) (realSub y realOne) ≈ᵣ
        realSub (realSub (realMul y y) (realMul y realOne))
          (realSub (realMul realOne y) (realMul realOne realOne)) :=
      realEquiv_trans (cmo_mul_sub_r y realOne (realSub y realOne))
        (realSub_congr (cmo_mul_sub_l y y realOne) (cmo_mul_sub_l realOne y realOne))
    have hA : realSub (realMul y y) (realMul y realOne) ≈ᵣ realNeg y :=
      realEquiv_trans (realSub_congr hy2 (realMul_one y)) (realZero_sub y)
    have hB : realSub (realMul realOne y) (realMul realOne realOne) ≈ᵣ realSub y realOne :=
      realSub_congr (realOne_mul y) (realOne_mul realOne)
    have hNegSub : realNeg (realSub y realOne) ≈ᵣ realAdd (realNeg y) realOne :=
      realEquiv_trans (realNeg_congr (realSub_eq_add_neg y realOne))
        (realEquiv_trans (realNeg_add y (realNeg realOne))
          (realAdd_congr (realEquiv_refl (realNeg y)) (realNeg_neg realOne)))
    have hRearr : realAdd (realNeg y) (realAdd (realNeg y) realOne) ≈ᵣ
        realSub realOne (realAdd y y) :=
      realEquiv_trans (realEquiv_symm (realAdd_assoc (realNeg y) (realNeg y) realOne))
        (realEquiv_trans (realAdd_comm (realAdd (realNeg y) (realNeg y)) realOne)
          (realEquiv_trans
            (realAdd_congr (realEquiv_refl realOne) (realEquiv_symm (realNeg_add y y)))
            (realEquiv_symm (realSub_eq_add_neg realOne (realAdd y y)))))
    exact realEquiv_trans h1
      (realEquiv_trans (realSub_congr hA hB)
        (realEquiv_trans (realSub_eq_add_neg (realNeg y) (realSub y realOne))
          (realEquiv_trans (realAdd_congr (realEquiv_refl _) hNegSub) hRearr)))
  have h2y_le_1 : realAdd y y ≤ᵣ realOne :=
    realLe_of_realSub_nonneg (realLe_congr (realEquiv_refl realZero) hExp hSq)
  have hy_eq : realMul eps y ≈ᵣ x :=
    realEquiv_trans (realMul_comm eps y)
      (realEquiv_trans (realMul_assoc x (realInvPos eps hEpsPos) eps)
        (realEquiv_trans
          (realMul_congr (realEquiv_refl x)
            (realEquiv_trans (realMul_comm (realInvPos eps hEpsPos) eps)
              (realMul_invPos_cancel eps hEpsPos)))
          (realMul_one x)))
  have h2x_le_eps : realAdd x x ≤ᵣ eps :=
    realLe_congr
      (realEquiv_trans (realLeft_distrib eps y y) (realAdd_congr hy_eq hy_eq))
      (realMul_one eps)
      (realMul_le_mul_of_nonneg_left hEpsNn h2y_le_1)
  have hx_le_half : x ≤ᵣ realMul cmoHalf eps :=
    realLe_congr (cmo_half_mul_double x) (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_left cmoHalf_nonneg h2x_le_eps)
  exact realLe_trans hx_le_half
    (realLe_congr (realEquiv_refl _) (realOne_mul eps)
      (realMul_le_mul_of_nonneg_right hEpsNn cmo_half_le_one))

private theorem cmo_sq_eq_zero_imp_zero {x : CauchyReal}
    (hx2 : realMul x x ≈ᵣ realZero) : x ≈ᵣ realZero := by
  have hLe : x ≤ᵣ realZero := cmo_sq_zero_le_zero hx2
  have hNegSq : realMul (realNeg x) (realNeg x) ≈ᵣ realZero :=
    realEquiv_trans (realMul_neg_left x (realNeg x))
      (realEquiv_trans (realNeg_congr (realMul_neg_right x x))
        (realEquiv_trans (realNeg_neg (realMul x x)) hx2))
  have hNegLe : realNeg x ≤ᵣ realZero := cmo_sq_zero_le_zero hNegSq
  have hGe : realZero ≤ᵣ x :=
    realLe_congr
      (realNeg_add_cancel x)
      (realZero_add x)
      (realAdd_le_add hNegLe (realLe_refl x))
  exact realLe_antisymm hLe hGe

private theorem cmo_self_le_abs (x : CauchyReal) : x ≤ᵣ realAbs x := by
  intro k
  refine ⟨0, fun n _ => ?_⟩
  have h0 : x.seq n ≤ (realAbs x).seq n := le_ratAbs_self (x.seq n)
  have h1 : (realAbs x).seq n ≤ (realAbs x).seq n + invSucc k := by
    have hAdd := ord_add_le_add_right (invSucc_nonneg k) ((realAbs x).seq n)
    rw [zero_add, add_comm] at hAdd
    exact hAdd
  exact cmo_rat_le_trans h0 h1

private theorem cmo_abs_sub_bound {u v : CauchyReal} {Bu Bv : Nat}
    (hu : realAbs u ≤ᵣ realOfNat Bu) (hv : realAbs v ≤ᵣ realOfNat Bv) :
    realAbs (realSub u v) ≤ᵣ realOfNat (Bu + Bv) := by
  have h1 : realAbs (realSub u v) ≤ᵣ realAdd (realAbs u) (realAbs v) :=
    realLe_trans
      (realLe_of_equiv (realAbs_congr (realSub_eq_add_neg u v)))
      (realLe_congr (realEquiv_refl _)
        (realAdd_congr (realEquiv_refl (realAbs u)) (realAbs_neg v))
        (realAbs_add_le u (realNeg v)))
  exact realLe_trans h1
    (realLe_congr (realEquiv_refl _) (cmo_realOfNat_add Bu Bv) (realAdd_le_add hu hv))

private theorem cmo_diff_sq_factor (a b : CauchyReal) :
    realSub (realMul a a) (realMul b b) ≈ᵣ
      realMul (realAdd a b) (realSub a b) := by
  have hR : realMul (realAdd a b) (realSub a b) ≈ᵣ
      realSub (realAdd (realMul a a) (realMul b a))
        (realAdd (realMul a b) (realMul b b)) :=
    realEquiv_trans (cmo_mul_sub_l (realAdd a b) a b)
      (realSub_congr (realRight_distrib a b a) (realRight_distrib a b b))
  have hMid :
      realSub (realAdd (realMul a a) (realMul b a))
        (realAdd (realMul a b) (realMul b b)) ≈ᵣ
      realAdd (realSub (realMul a a) (realMul b b))
        (realSub (realMul b a) (realMul a b)) :=
    realEquiv_trans (realSub_eq_add_neg _ _)
      (realEquiv_trans
        (realAdd_congr (realEquiv_refl _) (realNeg_add (realMul a b) (realMul b b)))
        (realEquiv_trans
          (realAdd_assoc (realMul a a) (realMul b a) _)
          (realEquiv_trans
            (realAdd_congr (realEquiv_refl _)
              (realEquiv_trans
                (realEquiv_symm (realAdd_assoc (realMul b a) (realNeg (realMul a b)) (realNeg (realMul b b))))
                (realEquiv_trans
                  (realAdd_comm (realAdd (realMul b a) (realNeg (realMul a b))) (realNeg (realMul b b)))
                  (realAdd_congr (realEquiv_refl _)
                    (realEquiv_symm (realSub_eq_add_neg (realMul b a) (realMul a b)))))))
            (realEquiv_trans
              (realEquiv_symm (realAdd_assoc (realMul a a) (realNeg (realMul b b)) _))
              (realAdd_congr
                (realEquiv_symm (realSub_eq_add_neg (realMul a a) (realMul b b)))
                (realEquiv_refl _))))))
  have hCancel : realSub (realMul b a) (realMul a b) ≈ᵣ realZero :=
    cmo_equiv_imp_sub_zero (realMul_comm b a)
  exact realEquiv_symm
    (realEquiv_trans hR
      (realEquiv_trans hMid
        (realEquiv_trans (realAdd_congr (realEquiv_refl _) hCancel)
          (realAdd_zero _))))

/-! ## Section 1: Finite-Dimensional `CauchyReal` Vector Sums, Inner Products & Tellegen Duality -/

/-- Constructive finite sum over `Fin n → CauchyReal`. -/
def cmoFinSum : (n : Nat) → (Fin n → CauchyReal) → CauchyReal
  | 0, _ => realZero
  | n + 1, f =>
      realAdd (cmoFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩)

def cmoDot (n : Nat) (u v : Fin n → CauchyReal) : CauchyReal :=
  cmoFinSum n (fun i => realMul (u i) (v i))

def cmoWeightedEnergy (n : Nat) (c u : Fin n → CauchyReal) : CauchyReal :=
  cmoFinSum n (fun i => realMul (c i) (realMul (u i) (u i)))

theorem cmoFinSum_congr :
    ∀ (n : Nat) {f g : Fin n → CauchyReal},
      (∀ i : Fin n, f i ≈ᵣ g i) →
      cmoFinSum n f ≈ᵣ cmoFinSum n g
  | 0, _, _, _ => realEquiv_refl realZero
  | n + 1, _, _, hfg =>
      realAdd_congr
        (cmoFinSum_congr n (fun i => hfg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (hfg ⟨n, Nat.lt_succ_self n⟩)

theorem cmoFinSum_zero :
    ∀ (n : Nat), cmoFinSum n (fun _ => realZero) ≈ᵣ realZero
  | 0 => realEquiv_refl realZero
  | n + 1 =>
      realEquiv_trans (realAdd_congr (cmoFinSum_zero n) (realEquiv_refl realZero))
        (realAdd_zero realZero)

theorem cmoFinSum_add :
    ∀ (n : Nat) (f g : Fin n → CauchyReal),
      cmoFinSum n (fun i => realAdd (f i) (g i)) ≈ᵣ
        realAdd (cmoFinSum n f) (cmoFinSum n g)
  | 0, _, _ => realEquiv_symm (realAdd_zero realZero)
  | n + 1, f, g => by
      let f' : Fin n → CauchyReal := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let g' : Fin n → CauchyReal := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hIH := cmoFinSum_add n f' g'
      have hRearr :
          realAdd (realAdd (cmoFinSum n f') (cmoFinSum n g'))
              (realAdd (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩)) ≈ᵣ
            realAdd (realAdd (cmoFinSum n f') (f ⟨n, Nat.lt_succ_self n⟩))
              (realAdd (cmoFinSum n g') (g ⟨n, Nat.lt_succ_self n⟩)) :=
        realEquiv_trans (realAdd_assoc (cmoFinSum n f') (cmoFinSum n g') _)
          (realEquiv_trans
            (realAdd_congr (realEquiv_refl _)
              (realEquiv_trans (realEquiv_symm (realAdd_assoc (cmoFinSum n g') _ _))
                (realEquiv_trans (realAdd_congr (realAdd_comm (cmoFinSum n g') _) (realEquiv_refl _))
                  (realAdd_assoc _ (cmoFinSum n g') _))))
            (realEquiv_symm (realAdd_assoc (cmoFinSum n f') _ _)))
      exact realEquiv_trans (realAdd_congr hIH (realEquiv_refl _)) hRearr

theorem cmoFinSum_scale :
    ∀ (n : Nat) (c : CauchyReal) (f : Fin n → CauchyReal),
      cmoFinSum n (fun i => realMul c (f i)) ≈ᵣ realMul c (cmoFinSum n f)
  | 0, c, _ => realEquiv_symm (realMul_zero_right c)
  | n + 1, c, f =>
      realEquiv_trans
        (realAdd_congr
          (cmoFinSum_scale n c (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (realEquiv_refl _))
        (realEquiv_symm (realLeft_distrib c _ _))

theorem cmoFinSum_neg :
    ∀ (n : Nat) (f : Fin n → CauchyReal),
      cmoFinSum n (fun i => realNeg (f i)) ≈ᵣ realNeg (cmoFinSum n f)
  | 0, _ => realEquiv_symm realNeg_zero
  | n + 1, f =>
      realEquiv_trans
        (realAdd_congr
          (cmoFinSum_neg n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (realEquiv_refl _))
        (realEquiv_symm (realNeg_add _ _))

theorem cmoFinSum_sub (n : Nat) (f g : Fin n → CauchyReal) :
    cmoFinSum n (fun i => realSub (f i) (g i)) ≈ᵣ
      realSub (cmoFinSum n f) (cmoFinSum n g) :=
  realEquiv_trans (cmoFinSum_congr n (fun i => realSub_eq_add_neg (f i) (g i)))
    (realEquiv_trans (cmoFinSum_add n f (fun i => realNeg (g i)))
      (realEquiv_trans (realAdd_congr (realEquiv_refl _) (cmoFinSum_neg n g))
        (realEquiv_symm (realSub_eq_add_neg (cmoFinSum n f) (cmoFinSum n g)))))

theorem cmoFinSum_const :
    ∀ (n : Nat) (c : CauchyReal),
      cmoFinSum n (fun _ => c) ≈ᵣ realMul (realOfNat n) c
  | 0, c => realEquiv_symm (realMul_zero_left c)
  | n + 1, c => by
      have hNat : realOfNat (n + 1) ≈ᵣ realAdd (realOfNat n) realOne :=
        realEquiv_trans
          (realEquiv_symm (cmo_realOfNat_add n 1))
          (realAdd_congr (realEquiv_refl _) (realEquiv_symm cmo_one_eq_realOfNat_one))
      have hR : realAdd (realMul (realOfNat n) c) c ≈ᵣ realMul (realOfNat (n + 1)) c :=
        realEquiv_trans
          (realAdd_congr (realEquiv_refl _) (realEquiv_symm (realOne_mul c)))
          (realEquiv_trans
            (realEquiv_symm (realRight_distrib (realOfNat n) realOne c))
            (realMul_congr (realEquiv_symm hNat) (realEquiv_refl c)))
      exact realEquiv_trans (realAdd_congr (cmoFinSum_const n c) (realEquiv_refl c)) hR

theorem cmoFinSum_nonneg :
    ∀ (n : Nat) {f : Fin n → CauchyReal},
      (∀ i : Fin n, realZero ≤ᵣ f i) →
      realZero ≤ᵣ cmoFinSum n f
  | 0, _, _ => realLe_refl realZero
  | n + 1, _, hf =>
      realLe_congr (realZero_add realZero) (realEquiv_refl _)
        (realAdd_le_add
          (cmoFinSum_nonneg n (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (hf ⟨n, Nat.lt_succ_self n⟩))

theorem cmoFinSum_le :
    ∀ (n : Nat) {f g : Fin n → CauchyReal},
      (∀ i : Fin n, f i ≤ᵣ g i) →
      cmoFinSum n f ≤ᵣ cmoFinSum n g
  | 0, _, _, _ => realLe_refl realZero
  | n + 1, _, _, hfg =>
      realAdd_le_add
        (cmoFinSum_le n (fun i => hfg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (hfg ⟨n, Nat.lt_succ_self n⟩)

theorem cmoFinSum_swap :
    ∀ (m n : Nat) (A : Fin m → Fin n → CauchyReal),
      cmoFinSum m (fun i => cmoFinSum n (fun j => A i j)) ≈ᵣ
        cmoFinSum n (fun j => cmoFinSum m (fun i => A i j))
  | 0, n, _ => realEquiv_symm (cmoFinSum_zero n)
  | m + 1, n, A =>
      realEquiv_trans
        (realAdd_congr
          (cmoFinSum_swap m n (fun i j => A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
          (realEquiv_refl _))
        (realEquiv_symm (cmoFinSum_add n
          (fun j => cmoFinSum m (fun i => A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
          (fun j => A ⟨m, Nat.lt_succ_self m⟩ j)))

theorem cmoFinSum_single_le :
    ∀ (n : Nat) {f : Fin n → CauchyReal} (k : Fin n),
      (∀ i : Fin n, realZero ≤ᵣ f i) →
      f k ≤ᵣ cmoFinSum n f
  | 0, _, k, _ => nomatch k
  | n + 1, f, k, hf => by
      by_cases hk : k.val = n
      · have hEq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
        rw [hEq]
        have hRest : realZero ≤ᵣ
            cmoFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
          cmoFinSum_nonneg n (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        exact realLe_congr (realZero_add _) (realEquiv_refl _)
          (realAdd_le_add hRest (realLe_refl _))
      · have hkLt : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hk
        have hIH : f ⟨k.val, Nat.lt_succ_of_lt hkLt⟩ ≤ᵣ
            cmoFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
          cmoFinSum_single_le n ⟨k.val, hkLt⟩ (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        have hkEq : (⟨k.val, Nat.lt_succ_of_lt hkLt⟩ : Fin (n + 1)) = k := Fin.ext rfl
        have hLast : realZero ≤ᵣ f ⟨n, Nat.lt_succ_self n⟩ :=
          hf ⟨n, Nat.lt_succ_self n⟩
        have hStep := realAdd_le_add hIH hLast
        rw [hkEq] at hStep
        exact realLe_congr (realAdd_zero (f k)) (realEquiv_refl _) hStep

/-- Directed multi-node MNA circuit graph (`V` non-ground nodes, `E` directed branches). -/
structure MnaRealGraph (V E : Nat) where
  src : Fin E → Fin V
  dst : Fin E → Fin V

def mnaNodeIndicator {V : Nat} (u i : Fin V) : CauchyReal :=
  if u.val = i.val then realOne else realZero

def mnaIncEntry {V E : Nat} (G : MnaRealGraph V E) (i : Fin V) (e : Fin E) : CauchyReal :=
  realSub (mnaNodeIndicator (G.src e) i) (mnaNodeIndicator (G.dst e) i)

def mnaBranchDrop {V E : Nat} (G : MnaRealGraph V E)
    (v : Fin V → CauchyReal) (e : Fin E) : CauchyReal :=
  realSub (v (G.src e)) (v (G.dst e))

def mnaKclDiv {V E : Nat} (G : MnaRealGraph V E)
    (j : Fin E → CauchyReal) (i : Fin V) : CauchyReal :=
  cmoFinSum E (fun e => realMul (mnaIncEntry G i e) (j e))

private theorem mnaNodeIndicator_sum :
    ∀ (V : Nat) (u : Fin V) (v : Fin V → CauchyReal),
      cmoFinSum V (fun i => realMul (mnaNodeIndicator u i) (v i)) ≈ᵣ v u
  | 0, u, _ => nomatch u
  | V + 1, u, v => by
      by_cases hu : u.val = V
      · have hZero : ∀ i : Fin V,
            realMul (mnaNodeIndicator u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
              (v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≈ᵣ realZero := by
          intro i
          have hne : u.val ≠ i.val := by
            intro hEq
            exact Nat.ne_of_lt i.isLt (Eq.trans (Eq.symm hEq) hu)
          unfold mnaNodeIndicator
          rw [if_neg hne]
          exact realMul_zero_left _
        have hSum0 :
            cmoFinSum V (fun i =>
              realMul (mnaNodeIndicator u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                (v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) ≈ᵣ realZero :=
          realEquiv_trans (cmoFinSum_congr V hZero) (cmoFinSum_zero V)
        have hLast :
            realMul (mnaNodeIndicator u ⟨V, Nat.lt_succ_self V⟩)
              (v ⟨V, Nat.lt_succ_self V⟩) ≈ᵣ v u := by
          unfold mnaNodeIndicator
          rw [if_pos hu]
          have huEq : (⟨V, Nat.lt_succ_self V⟩ : Fin (V + 1)) = u := Fin.ext (Eq.symm hu)
          rw [huEq]
          exact realOne_mul (v u)
        exact realEquiv_trans (realAdd_congr hSum0 hLast) (realZero_add (v u))
      · have huLt : u.val < V := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u.isLt) hu
        let u' : Fin V := ⟨u.val, huLt⟩
        have hPrefix : ∀ i : Fin V,
            realMul (mnaNodeIndicator u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
              (v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≈ᵣ
            realMul (mnaNodeIndicator u' i)
              (v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
          fun _ => realEquiv_refl _
        have hIH := mnaNodeIndicator_sum V u' (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        have huEq : (⟨u.val, Nat.lt_succ_of_lt huLt⟩ : Fin (V + 1)) = u := Fin.ext rfl
        have hLast0 :
            realMul (mnaNodeIndicator u ⟨V, Nat.lt_succ_self V⟩)
              (v ⟨V, Nat.lt_succ_self V⟩) ≈ᵣ realZero := by
          unfold mnaNodeIndicator
          rw [if_neg hu]
          exact realMul_zero_left _
        have hComb :=
          realEquiv_trans
            (realAdd_congr (realEquiv_trans (cmoFinSum_congr V hPrefix) hIH) hLast0)
            (realAdd_zero _)
        rw [huEq] at hComb
        exact hComb

/-- Exact `CauchyReal` coboundary-divergence adjointness `<B^T v, j>_E ≈ᵣ <v, B j>_V`. -/
theorem mnaReal_tellegen_adjoint {V E : Nat} (G : MnaRealGraph V E)
    (v : Fin V → CauchyReal) (j : Fin E → CauchyReal) :
    cmoDot E (mnaBranchDrop G v) j ≈ᵣ cmoDot V v (mnaKclDiv G j) := by
  have hRhsSwap :
      cmoDot V v (mnaKclDiv G j) ≈ᵣ
        cmoFinSum E (fun e =>
          cmoFinSum V (fun i => realMul (v i) (realMul (mnaIncEntry G i e) (j e)))) := by
    unfold cmoDot mnaKclDiv
    exact realEquiv_trans
      (cmoFinSum_congr V (fun i => realEquiv_symm (cmoFinSum_scale E (v i) (fun e => realMul (mnaIncEntry G i e) (j e)))))
      (cmoFinSum_swap V E (fun i e => realMul (v i) (realMul (mnaIncEntry G i e) (j e))))
  have hInner : ∀ e : Fin E,
      cmoFinSum V (fun i => realMul (v i) (realMul (mnaIncEntry G i e) (j e))) ≈ᵣ
        realMul (mnaBranchDrop G v e) (j e) := by
    intro e
    have hFactor :
        cmoFinSum V (fun i => realMul (v i) (realMul (mnaIncEntry G i e) (j e))) ≈ᵣ
          realMul (j e) (cmoFinSum V (fun i => realMul (mnaIncEntry G i e) (v i))) := by
      have hTerm : ∀ i : Fin V,
          realMul (v i) (realMul (mnaIncEntry G i e) (j e)) ≈ᵣ
            realMul (j e) (realMul (mnaIncEntry G i e) (v i)) := by
        intro i
        exact realEquiv_trans (realEquiv_symm (realMul_assoc (v i) (mnaIncEntry G i e) (j e)))
          (realEquiv_trans (realMul_comm (realMul (v i) (mnaIncEntry G i e)) (j e))
            (realMul_congr (realEquiv_refl (j e)) (realMul_comm (v i) (mnaIncEntry G i e))))
      exact realEquiv_trans (cmoFinSum_congr V hTerm)
        (cmoFinSum_scale V (j e) (fun i => realMul (mnaIncEntry G i e) (v i)))
    have hDiff :
        cmoFinSum V (fun i => realMul (mnaIncEntry G i e) (v i)) ≈ᵣ mnaBranchDrop G v e := by
      unfold mnaIncEntry mnaBranchDrop
      exact realEquiv_trans
        (cmoFinSum_congr V (fun i =>
          cmo_mul_sub_r (mnaNodeIndicator (G.src e) i) (mnaNodeIndicator (G.dst e) i) (v i)))
        (realEquiv_trans
          (cmoFinSum_sub V
            (fun i => realMul (mnaNodeIndicator (G.src e) i) (v i))
            (fun i => realMul (mnaNodeIndicator (G.dst e) i) (v i)))
          (realSub_congr (mnaNodeIndicator_sum V (G.src e) v)
            (mnaNodeIndicator_sum V (G.dst e) v)))
    exact realEquiv_trans hFactor
      (realEquiv_trans (realMul_congr (realEquiv_refl (j e)) hDiff)
        (realMul_comm (j e) (mnaBranchDrop G v e)))
  exact realEquiv_symm (realEquiv_trans hRhsSwap (cmoFinSum_congr E hInner))

/-- Multi-node `CauchyReal` Tellegen power orthogonality under KCL (`B j ≈ᵣ 0 ⟹ <B^T v, j>_E ≈ᵣ 0`). -/
theorem mnaReal_tellegen_orthog {V E : Nat} (G : MnaRealGraph V E)
    (v : Fin V → CauchyReal) (j : Fin E → CauchyReal)
    (hKcl : ∀ i : Fin V, mnaKclDiv G j i ≈ᵣ realZero) :
    cmoDot E (mnaBranchDrop G v) j ≈ᵣ realZero :=
  realEquiv_trans (mnaReal_tellegen_adjoint G v j)
    (realEquiv_trans
      (cmoFinSum_congr V (fun i =>
        realEquiv_trans (realMul_congr (realEquiv_refl (v i)) (hKcl i))
          (realMul_zero_right (v i))))
      (cmoFinSum_zero V))

/-- Skew-symmetry predicate for multi-port gyrator / magnetic coupling matrices over `CauchyReal`. -/
def IsSkewSymRealMat (V : Nat) (J : Fin V → Fin V → CauchyReal) : Prop :=
  ∀ i k : Fin V, J i k ≈ᵣ realNeg (J k i)

def mnaMatVec (V : Nat) (A : Fin V → Fin V → CauchyReal)
    (x : Fin V → CauchyReal) (i : Fin V) : CauchyReal :=
  cmoFinSum V (fun k => realMul (A i k) (x k))

/-- Multi-port skew-symmetric gyrator quadratic power neutrality (`<x, J x>_V ≈ᵣ 0`). -/
theorem mnaReal_skew_gyrator_quadForm_zero {V : Nat}
    {J : Fin V → Fin V → CauchyReal}
    (hSkew : IsSkewSymRealMat V J) (x : Fin V → CauchyReal) :
    cmoDot V x (mnaMatVec V J x) ≈ᵣ realZero := by
  let S : CauchyReal := cmoDot V x (mnaMatVec V J x)
  have hExpand :
      S ≈ᵣ cmoFinSum V (fun i => cmoFinSum V (fun k => realMul (x i) (realMul (J i k) (x k)))) :=
    cmoFinSum_congr V (fun i => realEquiv_symm (cmoFinSum_scale V (x i) (fun k => realMul (J i k) (x k))))
  have hNegSwap :
      cmoFinSum V (fun i => cmoFinSum V (fun k => realMul (x i) (realMul (J i k) (x k)))) ≈ᵣ
        realNeg S := by
    have hCell : ∀ (i k : Fin V),
        realMul (x i) (realMul (J i k) (x k)) ≈ᵣ
          realNeg (realMul (x k) (realMul (J k i) (x i))) := by
      intro i k
      have h1 : realMul (x i) (realMul (J i k) (x k)) ≈ᵣ
          realNeg (realMul (x i) (realMul (J k i) (x k))) :=
        realEquiv_trans
          (realMul_congr (realEquiv_refl (x i))
            (realEquiv_trans (realMul_congr (hSkew i k) (realEquiv_refl (x k)))
              (realMul_neg_left (J k i) (x k))))
          (realMul_neg_right (x i) (realMul (J k i) (x k)))
      have hComm : realMul (x i) (realMul (J k i) (x k)) ≈ᵣ
          realMul (x k) (realMul (J k i) (x i)) :=
        realEquiv_trans (realEquiv_symm (realMul_assoc (x i) (J k i) (x k)))
          (realEquiv_trans (realMul_comm (realMul (x i) (J k i)) (x k))
            (realMul_congr (realEquiv_refl (x k)) (realMul_comm (x i) (J k i))))
      exact realEquiv_trans h1 (realNeg_congr hComm)
    have hStep1 :
        cmoFinSum V (fun i => cmoFinSum V (fun k => realMul (x i) (realMul (J i k) (x k)))) ≈ᵣ
          cmoFinSum V (fun i => cmoFinSum V (fun k => realNeg (realMul (x k) (realMul (J k i) (x i))))) :=
      cmoFinSum_congr V (fun i => cmoFinSum_congr V (fun k => hCell i k))
    have hStep2 :
        cmoFinSum V (fun i => cmoFinSum V (fun k => realNeg (realMul (x k) (realMul (J k i) (x i))))) ≈ᵣ
          cmoFinSum V (fun k => cmoFinSum V (fun i => realNeg (realMul (x k) (realMul (J k i) (x i))))) :=
      cmoFinSum_swap V V (fun i k => realNeg (realMul (x k) (realMul (J k i) (x i))))
    have hStep3 :
        cmoFinSum V (fun k => cmoFinSum V (fun i => realNeg (realMul (x k) (realMul (J k i) (x i))))) ≈ᵣ
          realNeg (cmoFinSum V (fun k => cmoFinSum V (fun i => realMul (x k) (realMul (J k i) (x i))))) :=
      realEquiv_trans
        (cmoFinSum_congr V (fun k =>
          cmoFinSum_neg V (fun i => realMul (x k) (realMul (J k i) (x i)))))
        (cmoFinSum_neg V (fun k => cmoFinSum V (fun i => realMul (x k) (realMul (J k i) (x i)))))
    exact realEquiv_trans hStep1
      (realEquiv_trans hStep2
        (realEquiv_trans hStep3 (realNeg_congr (realEquiv_symm hExpand))))
  have hSelfNeg : S ≈ᵣ realNeg S := realEquiv_trans hExpand hNegSwap
  have hDouble0 : realAdd S S ≈ᵣ realZero :=
    realEquiv_trans (realAdd_congr (realEquiv_refl S) hSelfNeg) (realAdd_neg_cancel S)
  exact cmo_zero_of_double_zero hDouble0

/-! ## Section 2: General Constructive Nonpositive-Derivative Antitonicity & Continuum MNA ODE -/

/-- General constructive antitone theorem: any function `G` on `[a, b]` with nonpositive
    uniform derivative `G'(t) ≤ᵣ 0` satisfies `G(b) ≤ᵣ G(a)` without requiring uniform
    continuity of `G'`. -/
theorem hasUniformDeriv_nonpos_antitone
    {G G' : CauchyReal → CauchyReal} {a b : CauchyReal} {ω : Nat → Nat}
    (hab : a ≤ᵣ b)
    (hd : HasUniformDeriv G G' a b ω)
    (hNonpos : ∀ t : CauchyReal, a ≤ᵣ t → t ≤ᵣ b → G' t ≤ᵣ realZero) :
    G b ≤ᵣ G a := by
  have hDiffLe : ∀ k : Nat,
      realSub (G b) (G a) ≤ᵣ realMul (realOfRat (invSucc k)) (realSub b a) := by
    intro k
    let N : Nat := integralModulus a b ω k
    let Δ : CauchyReal := stepSize a b N
    have hΔ_nn : realZero ≤ᵣ Δ := stepSize_nonneg hab N
    have hΔ_mod : Δ ≤ᵣ realOfRat (invSucc (ω k)) :=
      stepSize_le_of_ge_integralModulus (Nat.le_refl N)
    have hStepBound : ∀ i : Nat, i < N + 1 →
        realSub (G (gridPoint a b N (i + 1))) (G (gridPoint a b N i)) ≤ᵣ
          realMul (realOfRat (invSucc k)) Δ := by
      intro i hi
      let xi := gridPoint a b N i
      let xnext := gridPoint a b N (i + 1)
      have hi1 : i + 1 ≤ N + 1 := hi
      have hi0 : i ≤ N + 1 := Nat.le_of_lt hi
      have hIn0 := gridPoint_in_interval hab N i hi0
      have hIn1 := gridPoint_in_interval hab N (i + 1) hi1
      have hDiffEq : realSub xnext xi ≈ᵣ Δ := gridPoint_diff a b N i
      have hAbsDiffEq : realAbs (realSub xnext xi) ≈ᵣ Δ :=
        realEquiv_trans (realAbs_congr hDiffEq) (realAbs_of_nonneg hΔ_nn)
      have hAbsMod : realAbs (realSub xnext xi) ≤ᵣ realOfRat (invSucc (ω k)) :=
        realLe_congr (realEquiv_symm hAbsDiffEq) (realEquiv_refl _) hΔ_mod
      have hDerivEst :=
        hd k xi xnext hIn0.1 hIn0.2 hIn1.1 hIn1.2 hAbsMod
      have hRemLe :
          realSub (realSub (G xnext) (G xi)) (realMul (G' xi) (realSub xnext xi)) ≤ᵣ
            realMul (realOfRat (invSucc k)) Δ :=
        realLe_trans
          (cmo_self_le_abs _)
          (realLe_congr (realEquiv_refl _)
            (realMul_congr (realEquiv_refl _) hAbsDiffEq)
            hDerivEst)
      have hSlopeNonpos : realMul (G' xi) (realSub xnext xi) ≤ᵣ realZero :=
        realLe_congr
          (realMul_congr (realEquiv_refl _) (realEquiv_symm hDiffEq))
          (realMul_zero_left Δ)
          (realMul_le_mul_of_nonneg_right hΔ_nn (hNonpos xi hIn0.1 hIn0.2))
      have hCancel :
          realAdd (realSub (realSub (G xnext) (G xi)) (realMul (G' xi) (realSub xnext xi)))
            (realMul (G' xi) (realSub xnext xi)) ≈ᵣ
          realSub (G xnext) (G xi) :=
        realEquiv_trans
          (realAdd_congr (realSub_eq_add_neg _ _) (realEquiv_refl _))
          (realEquiv_trans
            (realAdd_assoc (realSub (G xnext) (G xi)) _ _)
            (realEquiv_trans
              (realAdd_congr (realEquiv_refl _) (realNeg_add_cancel _))
              (realAdd_zero _)))
      exact realLe_congr hCancel (realAdd_zero _)
        (realAdd_le_add hRemLe hSlopeNonpos)
    have hSumLe := realSum_le_sum_lt (N + 1) hStepBound
    have hEndIn := gridPoint_in_interval hab N (N + 1) (Nat.le_refl (N + 1))
    have hZeroIn := gridPoint_in_interval hab N 0 (Nat.zero_le (N + 1))
    have hGbEq : G (gridPoint a b N (N + 1)) ≈ᵣ G b :=
      hasUniformDeriv_eval_congr hd hEndIn.1 hEndIn.2 hab (realLe_refl b) (gridPoint_end a b N)
    have hGaEq : G (gridPoint a b N 0) ≈ᵣ G a :=
      hasUniformDeriv_eval_congr hd hZeroIn.1 hZeroIn.2 (realLe_refl a) hab (gridPoint_zero a b N)
    have hLhsEq :
        realSum (fun i => realSub (G (gridPoint a b N (i + 1))) (G (gridPoint a b N i))) (N + 1) ≈ᵣ
          realSub (G b) (G a) :=
      realEquiv_trans
        (realSum_telescope (fun i => G (gridPoint a b N i)) (N + 1))
        (realSub_congr hGbEq hGaEq)
    have hNDelta : realMul (realOfNat (N + 1)) Δ ≈ᵣ realSub b a :=
      realEquiv_trans
        (realEquiv_symm (realSum_const Δ (N + 1)))
        (realEquiv_trans
          (realSum_congr (fun i => realEquiv_symm (gridPoint_diff a b N i)) (N + 1))
          (realEquiv_trans
            (realSum_telescope (fun i => gridPoint a b N i) (N + 1))
            (realSub_congr (gridPoint_end a b N) (gridPoint_zero a b N))))
    have hRhsEq :
        realSum (fun _ => realMul (realOfRat (invSucc k)) Δ) (N + 1) ≈ᵣ
          realMul (realOfRat (invSucc k)) (realSub b a) :=
      realEquiv_trans
        (realSum_const (realMul (realOfRat (invSucc k)) Δ) (N + 1))
        (realEquiv_trans
          (realEquiv_symm (realMul_assoc (realOfNat (N + 1)) (realOfRat (invSucc k)) Δ))
          (realEquiv_trans
            (realMul_congr (realMul_comm (realOfNat (N + 1)) (realOfRat (invSucc k))) (realEquiv_refl Δ))
            (realEquiv_trans
              (realMul_assoc (realOfRat (invSucc k)) (realOfNat (N + 1)) Δ)
              (realMul_congr (realEquiv_refl _) hNDelta))))
    exact realLe_congr hLhsEq hRhsEq hSumLe
  have hSubNonpos : realSub (G b) (G a) ≤ᵣ realZero := by
    apply cmo_le_zero_of_forall_invSucc
    intro m
    let b0 : Nat := realBound (realSub b a)
    let B : Nat := b0 + 1
    let k : Nat := B * (m + 1) - 1
    have hbaLeB : realSub b a ≤ᵣ realOfNat B := by
      have h1 : realSub b a ≤ᵣ realOfNat (realBound (realSub b a)) :=
        realLe_trans (cmo_self_le_abs (realSub b a)) (realAbs_le_realBound (realSub b a))
      have h2 : realOfNat (realBound (realSub b a)) ≤ᵣ
          realAdd (realOfNat (realBound (realSub b a))) (realOfNat 1) :=
        realLe_congr (realAdd_zero _) (realEquiv_refl _)
          (realAdd_le_add (realLe_refl _) (cmo_realOfNat_nonneg 1))
      exact realLe_trans h1
        (realLe_congr (realEquiv_refl _) (cmo_realOfNat_add _ 1) h2)
    have hStep1 := hDiffLe k
    have hStep2 :
        realMul (realOfRat (invSucc k)) (realSub b a) ≤ᵣ
          realMul (realOfRat (invSucc k)) (realOfNat B) :=
      realMul_le_mul_of_nonneg_left (realOfRat_invSucc_nonneg k) hbaLeB
    have hCancel :
        realMul (realOfRat (invSucc k)) (realOfNat B) ≈ᵣ realOfRat (invSucc m) :=
      realEquiv_trans
        (realMul_comm (realOfRat (invSucc k)) (realOfNat B))
        (cmo_realOfNat_succ_mul_invSucc_cancel b0 m)
    exact realLe_trans hStep1 (realLe_congr (realEquiv_refl _) hCancel hStep2)
  exact cmo_le_of_sub_nonpos hSubNonpos

/-- Multi-node nonlinear passive continuum MNA network over `CauchyReal`. -/
structure ContinuumMnaNetwork (V E : Nat) where
  graph : MnaRealGraph V E
  cap : Fin V → CauchyReal
  capLower : CauchyReal
  gyrator : Fin V → Fin V → CauchyReal
  branchLaw : Fin E → CauchyReal → CauchyReal
  nodalLeak : Fin V → CauchyReal
  capLowerNonneg : realZero ≤ᵣ capLower
  capBoundedBelow : ∀ i : Fin V, capLower ≤ᵣ cap i
  gyratorSkew : IsSkewSymRealMat V gyrator
  branchCongr : ∀ (e : Fin E) {u w : CauchyReal}, u ≈ᵣ w → branchLaw e u ≈ᵣ branchLaw e w
  branchMonotone : ∀ (e : Fin E) (u w : CauchyReal),
    realZero ≤ᵣ realMul (realSub u w) (realSub (branchLaw e u) (branchLaw e w))
  nodalLeakNonneg : ∀ i : Fin V, realZero ≤ᵣ nodalLeak i

def mnaPassiveCurrent {V E : Nat} (net : ContinuumMnaNetwork V E)
    (v : Fin V → CauchyReal) (i : Fin V) : CauchyReal :=
  realAdd (mnaMatVec V net.gyrator v i)
    (realAdd (realMul (net.nodalLeak i) (v i))
      (mnaKclDiv net.graph (fun e => net.branchLaw e (mnaBranchDrop net.graph v e)) i))

private theorem mnaMatVec_sub {V : Nat} (A : Fin V → Fin V → CauchyReal)
    (u w : Fin V → CauchyReal) (i : Fin V) :
    realSub (mnaMatVec V A u i) (mnaMatVec V A w i) ≈ᵣ
      mnaMatVec V A (fun k => realSub (u k) (w k)) i := by
  unfold mnaMatVec
  exact realEquiv_trans
    (realEquiv_symm (cmoFinSum_sub V
      (fun k => realMul (A i k) (u k))
      (fun k => realMul (A i k) (w k))))
    (cmoFinSum_congr V (fun k => realEquiv_symm (cmo_mul_sub_l (A i k) (u k) (w k))))

private theorem mnaBranchDrop_sub {V E : Nat} (G : MnaRealGraph V E)
    (u w : Fin V → CauchyReal) (e : Fin E) :
    realSub (mnaBranchDrop G u e) (mnaBranchDrop G w e) ≈ᵣ
      mnaBranchDrop G (fun i => realSub (u i) (w i)) e := by
  unfold mnaBranchDrop
  have h1 : realSub (realSub (u (G.src e)) (u (G.dst e)))
      (realSub (w (G.src e)) (w (G.dst e))) ≈ᵣ
      realAdd (realAdd (u (G.src e)) (realNeg (u (G.dst e))))
        (realAdd (realNeg (w (G.src e))) (w (G.dst e))) :=
    realEquiv_trans (realSub_eq_add_neg _ _)
      (realAdd_congr (realSub_eq_add_neg _ _)
        (realEquiv_trans (realNeg_congr (realSub_eq_add_neg _ _))
          (realEquiv_trans (realNeg_add _ _)
            (realAdd_congr (realEquiv_refl _) (realNeg_neg _)))))
  have h2 : realAdd (realAdd (u (G.src e)) (realNeg (u (G.dst e))))
      (realAdd (realNeg (w (G.src e))) (w (G.dst e))) ≈ᵣ
      realAdd (realAdd (u (G.src e)) (realNeg (w (G.src e))))
        (realAdd (realNeg (u (G.dst e))) (w (G.dst e))) :=
    realEquiv_trans (realAdd_assoc (u (G.src e)) (realNeg (u (G.dst e))) _)
      (realEquiv_trans
        (realAdd_congr (realEquiv_refl _)
          (realEquiv_trans (realEquiv_symm (realAdd_assoc (realNeg (u (G.dst e))) _ _))
            (realEquiv_trans
              (realAdd_congr (realAdd_comm (realNeg (u (G.dst e))) (realNeg (w (G.src e))))
                (realEquiv_refl _))
              (realAdd_assoc (realNeg (w (G.src e))) (realNeg (u (G.dst e))) _))))
        (realEquiv_symm (realAdd_assoc (u (G.src e)) (realNeg (w (G.src e))) _)))
  have h3 : realAdd (realAdd (u (G.src e)) (realNeg (w (G.src e))))
      (realAdd (realNeg (u (G.dst e))) (w (G.dst e))) ≈ᵣ
      realSub (realSub (u (G.src e)) (w (G.src e)))
        (realSub (u (G.dst e)) (w (G.dst e))) :=
    realEquiv_trans
      (realAdd_congr
        (realEquiv_symm (realSub_eq_add_neg (u (G.src e)) (w (G.src e))))
        (realEquiv_trans
          (realAdd_congr (realEquiv_refl _) (realEquiv_symm (realNeg_neg (w (G.dst e)))))
          (realEquiv_trans
            (realEquiv_symm (realNeg_add (u (G.dst e)) (realNeg (w (G.dst e)))))
            (realNeg_congr (realEquiv_symm (realSub_eq_add_neg (u (G.dst e)) (w (G.dst e))))))))
      (realEquiv_symm (realSub_eq_add_neg _ _))
  exact realEquiv_trans h1 (realEquiv_trans h2 h3)

private theorem mnaKclDiv_sub {V E : Nat} (G : MnaRealGraph V E)
    (j1 j2 : Fin E → CauchyReal) (i : Fin V) :
    realSub (mnaKclDiv G j1 i) (mnaKclDiv G j2 i) ≈ᵣ
      mnaKclDiv G (fun e => realSub (j1 e) (j2 e)) i := by
  unfold mnaKclDiv
  exact realEquiv_trans
    (realEquiv_symm (cmoFinSum_sub E
      (fun e => realMul (mnaIncEntry G i e) (j1 e))
      (fun e => realMul (mnaIncEntry G i e) (j2 e))))
    (cmoFinSum_congr E (fun e => realEquiv_symm (cmo_mul_sub_l (mnaIncEntry G i e) (j1 e) (j2 e))))

private theorem cmo_sub_add_distrib (a1 b1 a2 b2 : CauchyReal) :
    realSub (realAdd a1 b1) (realAdd a2 b2) ≈ᵣ realAdd (realSub a1 a2) (realSub b1 b2) :=
  realEquiv_trans (realSub_eq_add_neg (realAdd a1 b1) (realAdd a2 b2))
    (realEquiv_trans (realAdd_congr (realEquiv_refl _) (realNeg_add a2 b2))
      (realEquiv_trans (realAdd_assoc a1 b1 (realAdd (realNeg a2) (realNeg b2)))
        (realEquiv_trans
          (realAdd_congr (realEquiv_refl a1)
            (realEquiv_trans (realEquiv_symm (realAdd_assoc b1 (realNeg a2) (realNeg b2)))
              (realEquiv_trans (realAdd_congr (realAdd_comm b1 (realNeg a2)) (realEquiv_refl _))
                (realAdd_assoc (realNeg a2) b1 (realNeg b2)))))
          (realEquiv_trans
            (realEquiv_symm (realAdd_assoc a1 (realNeg a2) (realAdd b1 (realNeg b2))))
            (realAdd_congr
              (realEquiv_symm (realSub_eq_add_neg a1 a2))
              (realEquiv_symm (realSub_eq_add_neg b1 b2)))))))

/-- Monotone dissipation lower bound for `mnaPassiveCurrent`: skew-symmetric gyrator power
    cancels identically, monotone nonlinear branches dissipate via Tellegen duality, and
    nodal shunt conductances remain as coercive energy dissipation. -/
theorem mnaPassiveCurrent_monotone_dissipation {V E : Nat}
    (net : ContinuumMnaNetwork V E) (u w : Fin V → CauchyReal) :
    cmoWeightedEnergy V net.nodalLeak (fun i => realSub (u i) (w i)) ≤ᵣ
      cmoDot V (fun i => realSub (u i) (w i))
        (fun i => realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)) := by
  let d : Fin V → CauchyReal := fun i => realSub (u i) (w i)
  let dj : Fin E → CauchyReal :=
    fun e => realSub (net.branchLaw e (mnaBranchDrop net.graph u e))
      (net.branchLaw e (mnaBranchDrop net.graph w e))
  have hPointwise : ∀ i : Fin V,
      realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i) ≈ᵣ
        realAdd (mnaMatVec V net.gyrator d i)
          (realAdd (realMul (net.nodalLeak i) (d i)) (mnaKclDiv net.graph dj i)) := by
    intro i
    unfold mnaPassiveCurrent
    exact realEquiv_trans
      (cmo_sub_add_distrib _ _ _ _)
      (realAdd_congr
        (mnaMatVec_sub net.gyrator u w i)
        (realEquiv_trans
          (cmo_sub_add_distrib _ _ _ _)
          (realAdd_congr
            (realEquiv_symm (cmo_mul_sub_l (net.nodalLeak i) (u i) (w i)))
            (mnaKclDiv_sub net.graph _ _ i))))
  have hDotDecomp :
      cmoDot V d (fun i => realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)) ≈ᵣ
        realAdd (cmoDot V d (mnaMatVec V net.gyrator d))
          (realAdd (cmoWeightedEnergy V net.nodalLeak d)
            (cmoDot V d (mnaKclDiv net.graph dj))) := by
    unfold cmoDot cmoWeightedEnergy
    have h1 := cmoFinSum_congr V (fun i => realMul_congr (realEquiv_refl (d i)) (hPointwise i))
    have h2 :
        cmoFinSum V (fun i =>
          realMul (d i)
            (realAdd (mnaMatVec V net.gyrator d i)
              (realAdd (realMul (net.nodalLeak i) (d i)) (mnaKclDiv net.graph dj i)))) ≈ᵣ
        cmoFinSum V (fun i =>
          realAdd (realMul (d i) (mnaMatVec V net.gyrator d i))
            (realAdd (realMul (net.nodalLeak i) (realMul (d i) (d i)))
              (realMul (d i) (mnaKclDiv net.graph dj i)))) := by
      refine cmoFinSum_congr V (fun i => ?_)
      have hMid :
          realMul (d i) (realMul (net.nodalLeak i) (d i)) ≈ᵣ
            realMul (net.nodalLeak i) (realMul (d i) (d i)) :=
        realEquiv_trans
          (realEquiv_symm (realMul_assoc (d i) (net.nodalLeak i) (d i)))
          (realEquiv_trans
            (realMul_congr (realMul_comm (d i) (net.nodalLeak i)) (realEquiv_refl (d i)))
            (realMul_assoc (net.nodalLeak i) (d i) (d i)))
      exact realEquiv_trans
        (realLeft_distrib (d i) _ _)
        (realAdd_congr (realEquiv_refl _)
          (realEquiv_trans (realLeft_distrib (d i) _ _)
            (realAdd_congr hMid (realEquiv_refl _))))
    exact realEquiv_trans h1
      (realEquiv_trans h2
        (realEquiv_trans (cmoFinSum_add V _ _)
          (realAdd_congr (realEquiv_refl _) (cmoFinSum_add V _ _))))
  have hGyrZero : cmoDot V d (mnaMatVec V net.gyrator d) ≈ᵣ realZero :=
    mnaReal_skew_gyrator_quadForm_zero net.gyratorSkew d
  have hBranchEq :
      cmoDot V d (mnaKclDiv net.graph dj) ≈ᵣ
        cmoFinSum E (fun e =>
          realMul (realSub (mnaBranchDrop net.graph u e) (mnaBranchDrop net.graph w e)) (dj e)) :=
    realEquiv_trans
      (realEquiv_symm (mnaReal_tellegen_adjoint net.graph d dj))
      (cmoFinSum_congr E (fun e =>
        realMul_congr (realEquiv_symm (mnaBranchDrop_sub net.graph u w e)) (realEquiv_refl _)))
  have hBranchNn : realZero ≤ᵣ cmoDot V d (mnaKclDiv net.graph dj) :=
    realLe_congr (realEquiv_refl realZero) (realEquiv_symm hBranchEq)
      (cmoFinSum_nonneg E (fun e =>
        net.branchMonotone e (mnaBranchDrop net.graph u e) (mnaBranchDrop net.graph w e)))
  have hSimp :
      cmoDot V d (fun i => realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)) ≈ᵣ
        realAdd (cmoWeightedEnergy V net.nodalLeak d) (cmoDot V d (mnaKclDiv net.graph dj)) :=
    realEquiv_trans hDotDecomp
      (realEquiv_trans (realAdd_congr hGyrZero (realEquiv_refl _)) (realZero_add _))
  exact realLe_congr
    (realAdd_zero (cmoWeightedEnergy V net.nodalLeak d))
    (realEquiv_symm hSimp)
    (realAdd_le_add (realLe_refl _) hBranchNn)

/-- Constructive multi-node continuum MNA ODE trajectory predicate on `[t0, t1]`. -/
structure IsContinuumMnaSolutionOn {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (src v dv : Fin V → CauchyReal → CauchyReal)
    (t0 t1 : CauchyReal)
    (ω : Fin V → Nat → Nat)
    (Bv Bdv : Nat) : Prop where
  intervalOrd : t0 ≤ᵣ t1
  hasDeriv : ∀ i : Fin V, HasUniformDeriv (v i) (dv i) t0 t1 (ω i)
  boundState : ∀ (i : Fin V) (t : CauchyReal),
    t0 ≤ᵣ t → t ≤ᵣ t1 → realAbs (v i t) ≤ᵣ realOfNat Bv
  boundDeriv : ∀ (i : Fin V) (t : CauchyReal),
    t0 ≤ᵣ t → t ≤ᵣ t1 → realAbs (dv i t) ≤ᵣ realOfNat Bdv
  kclOde : ∀ (i : Fin V) (t : CauchyReal),
    t0 ≤ᵣ t → t ≤ᵣ t1 →
    realMul (net.cap i) (dv i t) ≈ᵣ
      realSub (src i t) (mnaPassiveCurrent net (fun k => v k t) i)

private theorem cmoWeightedEnergy_hasUniformDeriv :
    ∀ (V : Nat) (cap : Fin V → CauchyReal)
      (d dd : Fin V → CauchyReal → CauchyReal)
      (a b : CauchyReal) (ω : Fin V → Nat → Nat) (Bd Bdd : Nat),
      (∀ i : Fin V, HasUniformDeriv (d i) (dd i) a b (ω i)) →
      (∀ (i : Fin V) (t : CauchyReal), a ≤ᵣ t → t ≤ᵣ b → realAbs (d i t) ≤ᵣ realOfNat Bd) →
      (∀ (i : Fin V) (t : CauchyReal), a ≤ᵣ t → t ≤ᵣ b → realAbs (dd i t) ≤ᵣ realOfNat Bdd) →
      ∃ ωE : Nat → Nat,
        HasUniformDeriv
          (fun t => cmoWeightedEnergy V cap (fun i => d i t))
          (fun t => cmoFinSum V (fun i =>
            realMul (cap i) (realMul (realAdd (d i t) (d i t)) (dd i t))))
          a b ωE
  | 0, _, _, _, a, b, _, _, _, _, _, _ =>
      ⟨fun _ => 0, hasUniformDeriv_const realZero a b⟩
  | V + 1, cap, d, dd, a, b, ω, Bd, Bdd, hd, hBd, hBdd => by
      let cap' : Fin V → CauchyReal := fun i => cap ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let d' : Fin V → CauchyReal → CauchyReal := fun i => d ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let dd' : Fin V → CauchyReal → CauchyReal := fun i => dd ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let ω' : Fin V → Nat → Nat := fun i => ω ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      obtain ⟨_, hPref⟩ :=
        cmoWeightedEnergy_hasUniformDeriv V cap' d' dd' a b ω' Bd Bdd
          (fun i => hd ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => hBd ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => hBdd ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      let iLast : Fin (V + 1) := ⟨V, Nat.lt_succ_self V⟩
      obtain ⟨_, hSqLast⟩ :=
        hasUniformDeriv_sq_of_bounded (hd iLast) (hBd iLast) (hBdd iLast)
      have hScaledLast := hasUniformDeriv_scale (cap iLast) hSqLast
      exact ⟨_, hasUniformDeriv_add hPref hScaledLast⟩

/-- Instantaneous nonpositivity of the capacitive Lyapunov energy derivative along any pair
    of continuum MNA trajectories driven by a common source `src`. -/
theorem continuumMna_lyapunov_deriv_nonpos {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v dv w dw : Fin V → CauchyReal → CauchyReal}
    {t0 t1 : CauchyReal}
    {ωv ωw : Fin V → Nat → Nat}
    {Bv Bdv Bw Bdw : Nat}
    (hv : IsContinuumMnaSolutionOn net src v dv t0 t1 ωv Bv Bdv)
    (hw : IsContinuumMnaSolutionOn net src w dw t0 t1 ωw Bw Bdw) :
    ∀ s : CauchyReal, t0 ≤ᵣ s → s ≤ᵣ t1 →
      cmoFinSum V (fun i =>
        realMul (net.cap i)
          (realMul (realAdd (realSub (v i s) (w i s)) (realSub (v i s) (w i s)))
            (realSub (dv i s) (dw i s)))) ≤ᵣ realZero := by
  let d : Fin V → CauchyReal → CauchyReal := fun i t => realSub (v i t) (w i t)
  let dd : Fin V → CauchyReal → CauchyReal := fun i t => realSub (dv i t) (dw i t)
  intro s hs0 hs1
  let ds : Fin V → CauchyReal := fun i => d i s
  let dPassive : Fin V → CauchyReal :=
    fun i => realSub (mnaPassiveCurrent net (fun k => v k s) i)
      (mnaPassiveCurrent net (fun k => w k s) i)
  have hNodeEq : ∀ i : Fin V,
        realMul (net.cap i) (realMul (realAdd (d i s) (d i s)) (dd i s)) ≈ᵣ
        realMul cmoTwo (realMul (ds i) (realNeg (dPassive i))) := by
    intro i
    have hCapSub : realMul (net.cap i) (dd i s) ≈ᵣ realNeg (dPassive i) := by
      have hDiff : realMul (net.cap i) (dd i s) ≈ᵣ
          realSub (realSub (src i s) (mnaPassiveCurrent net (fun k => v k s) i))
            (realSub (src i s) (mnaPassiveCurrent net (fun k => w k s) i)) :=
        realEquiv_trans
          (cmo_mul_sub_l (net.cap i) (dv i s) (dw i s))
            (realSub_congr (hv.kclOde i s hs0 hs1) (hw.kclOde i s hs0 hs1))
      have hCancelSrc :
          realSub (realSub (src i s) (mnaPassiveCurrent net (fun k => v k s) i))
            (realSub (src i s) (mnaPassiveCurrent net (fun k => w k s) i)) ≈ᵣ
          realNeg (dPassive i) := by
        let a := src i s
        let pv := mnaPassiveCurrent net (fun k => v k s) i
        let pw := mnaPassiveCurrent net (fun k => w k s) i
        have h1 : realSub (realSub a pv) (realSub a pw) ≈ᵣ
            realAdd (realAdd a (realNeg pv)) (realAdd (realNeg a) pw) :=
          realEquiv_trans (realSub_eq_add_neg _ _)
            (realAdd_congr (realSub_eq_add_neg a pv)
              (realEquiv_trans (realNeg_congr (realSub_eq_add_neg a pw))
                (realEquiv_trans (realNeg_add a (realNeg pw))
                  (realAdd_congr (realEquiv_refl _) (realNeg_neg pw)))))
        have h2 : realAdd (realAdd a (realNeg pv)) (realAdd (realNeg a) pw) ≈ᵣ
            realAdd (realAdd a (realNeg a)) (realAdd (realNeg pv) pw) :=
          realEquiv_trans (realAdd_assoc a (realNeg pv) _)
            (realEquiv_trans
              (realAdd_congr (realEquiv_refl a)
                (realEquiv_trans (realEquiv_symm (realAdd_assoc (realNeg pv) (realNeg a) pw))
                  (realEquiv_trans
                    (realAdd_congr (realAdd_comm (realNeg pv) (realNeg a)) (realEquiv_refl pw))
                    (realAdd_assoc (realNeg a) (realNeg pv) pw))))
              (realEquiv_symm (realAdd_assoc a (realNeg a) _)))
        have h3 : realAdd (realNeg pv) pw ≈ᵣ realNeg (realSub pv pw) :=
          realEquiv_trans
            (realAdd_congr (realEquiv_refl _) (realEquiv_symm (realNeg_neg pw)))
            (realEquiv_trans
              (realEquiv_symm (realNeg_add pv (realNeg pw)))
              (realNeg_congr (realEquiv_symm (realSub_eq_add_neg pv pw))))
        exact realEquiv_trans h1
          (realEquiv_trans h2
            (realEquiv_trans (realAdd_congr (realAdd_neg_cancel a) h3)
              (realZero_add _)))
      exact realEquiv_trans hDiff hCancelSrc
    have hRearr :
        realMul (net.cap i) (realMul (realAdd (ds i) (ds i)) (dd i s)) ≈ᵣ
          realMul (realMul cmoTwo (ds i)) (realMul (net.cap i) (dd i s)) :=
      realEquiv_trans
        (realEquiv_symm (realMul_assoc (net.cap i) (realAdd (ds i) (ds i)) (dd i s)))
        (realEquiv_trans
          (realMul_congr (realMul_comm (net.cap i) (realAdd (ds i) (ds i))) (realEquiv_refl _))
          (realEquiv_trans
            (realMul_assoc (realAdd (ds i) (ds i)) (net.cap i) (dd i s))
            (realMul_congr (cmo_double_as_two_prod (ds i)) (realEquiv_refl _))))
    exact realEquiv_trans hRearr
      (realEquiv_trans
          (realMul_congr (realEquiv_refl _) hCapSub)
          (realMul_assoc cmoTwo (ds i) (realNeg (dPassive i))))
  have hSumEq :
      cmoFinSum V (fun i =>
        realMul (net.cap i) (realMul (realAdd (d i s) (d i s)) (dd i s))) ≈ᵣ
        realNeg (realMul cmoTwo (cmoDot V ds dPassive)) := by
    have h1 := cmoFinSum_congr V hNodeEq
    have h2 := cmoFinSum_scale V cmoTwo (fun i => realMul (ds i) (realNeg (dPassive i)))
    have h3 :
        cmoFinSum V (fun i => realMul (ds i) (realNeg (dPassive i))) ≈ᵣ
          realNeg (cmoDot V ds dPassive) :=
      realEquiv_trans
        (cmoFinSum_congr V (fun i => realMul_neg_right (ds i) (dPassive i)))
        (cmoFinSum_neg V (fun i => realMul (ds i) (dPassive i)))
    exact realEquiv_trans h1
      (realEquiv_trans h2
        (realEquiv_trans (realMul_congr (realEquiv_refl cmoTwo) h3)
          (realMul_neg_right cmoTwo (cmoDot V ds dPassive))))
  have hLeakNn : realZero ≤ᵣ cmoWeightedEnergy V net.nodalLeak ds :=
      cmoFinSum_nonneg V (fun i =>
        realMul_nonneg (net.nodalLeakNonneg i) (realSq_nonneg (ds i)))
  have hDotNn : realZero ≤ᵣ cmoDot V ds dPassive :=
    realLe_trans hLeakNn
      (mnaPassiveCurrent_monotone_dissipation net (fun k => v k s) (fun k => w k s))
  have hTwoDotNn : realZero ≤ᵣ realMul cmoTwo (cmoDot V ds dPassive) :=
    realMul_nonneg cmoTwo_nonneg hDotNn
  have hNegLe0 : realNeg (realMul cmoTwo (cmoDot V ds dPassive)) ≤ᵣ realZero :=
    realLe_congr
      (realZero_add _)
      (realAdd_neg_cancel _)
      (realAdd_le_add hTwoDotNn (realLe_refl _))
  exact realLe_congr (realEquiv_symm hSumEq) (realEquiv_refl realZero) hNegLe0

/-- **Flagship Gap 3A (Continuum MNA Lyapunov Contraction & Constructive IVP Uniqueness)**:
    For any two solutions `v, w` of `IsContinuumMnaSolutionOn` driven by the same source `src`
    on `[t0, t1]`, the capacitive Lyapunov energy `V_C(v(t) - w(t))` is non-increasing
    (`V_C(t) ≤ᵣ V_C(t0)`) for every `t ∈ [t0, t1]` (including `V_C(t1) ≤ᵣ V_C(t0)`), and if
    `v(t0) ≈ᵣ w(t0)` with strictly positive capacitance floor `RealPos net.capLower`, then
    `v_i(t) ≈ᵣ w_i(t)` for every node `i : Fin V` and every `t ∈ [t0, t1]`. -/
theorem continuumMna_contraction_and_ivp_unique {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v dv w dw : Fin V → CauchyReal → CauchyReal}
    {t0 t1 : CauchyReal}
    {ωv ωw : Fin V → Nat → Nat}
    {Bv Bdv Bw Bdw : Nat}
    (hv : IsContinuumMnaSolutionOn net src v dv t0 t1 ωv Bv Bdv)
    (hw : IsContinuumMnaSolutionOn net src w dw t0 t1 ωw Bw Bdw) :
    (cmoWeightedEnergy V net.cap (fun i => realSub (v i t1) (w i t1)) ≤ᵣ
      cmoWeightedEnergy V net.cap (fun i => realSub (v i t0) (w i t0))) ∧
    (∀ t : CauchyReal, t0 ≤ᵣ t → t ≤ᵣ t1 →
      cmoWeightedEnergy V net.cap (fun i => realSub (v i t) (w i t)) ≤ᵣ
        cmoWeightedEnergy V net.cap (fun i => realSub (v i t0) (w i t0))) ∧
    (RealPos net.capLower →
      (∀ i : Fin V, v i t0 ≈ᵣ w i t0) →
      ∀ (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 → ∀ i : Fin V, v i t ≈ᵣ w i t) := by
  let d : Fin V → CauchyReal → CauchyReal := fun i t => realSub (v i t) (w i t)
  let dd : Fin V → CauchyReal → CauchyReal := fun i t => realSub (dv i t) (dw i t)
  let ωSub : Fin V → Nat → Nat :=
    fun i k => natMax (ωv i (2 * k + 1)) (ωw i (2 * k + 1))
  have hSubDeriv : ∀ i : Fin V, HasUniformDeriv (d i) (dd i) t0 t1 (ωSub i) :=
    fun i => hasUniformDeriv_sub (hv.hasDeriv i) (hw.hasDeriv i)
  have hSubBd : ∀ (i : Fin V) (t : CauchyReal),
      t0 ≤ᵣ t → t ≤ᵣ t1 → realAbs (d i t) ≤ᵣ realOfNat (Bv + Bw) :=
    fun i t ht0 ht1 => cmo_abs_sub_bound (hv.boundState i t ht0 ht1) (hw.boundState i t ht0 ht1)
  have hSubBdd : ∀ (i : Fin V) (t : CauchyReal),
      t0 ≤ᵣ t → t ≤ᵣ t1 → realAbs (dd i t) ≤ᵣ realOfNat (Bdv + Bdw) :=
    fun i t ht0 ht1 => cmo_abs_sub_bound (hv.boundDeriv i t ht0 ht1) (hw.boundDeriv i t ht0 ht1)
  obtain ⟨_, hEDeriv⟩ :=
    cmoWeightedEnergy_hasUniformDeriv V net.cap d dd t0 t1 ωSub (Bv + Bw) (Bdv + Bdw)
      hSubDeriv hSubBd hSubBdd
  have hDerivNonpos := continuumMna_lyapunov_deriv_nonpos net hv hw
  have hGeneral : ∀ t : CauchyReal, t0 ≤ᵣ t → t ≤ᵣ t1 →
      cmoWeightedEnergy V net.cap (fun i => realSub (v i t) (w i t)) ≤ᵣ
        cmoWeightedEnergy V net.cap (fun i => realSub (v i t0) (w i t0)) := by
    intro t ht0 ht1
    have hSubInt := hasUniformDeriv_subinterval (realLe_refl t0) ht1 hEDeriv
    have hAnti :=
      @hasUniformDeriv_nonpos_antitone
        (fun s => cmoWeightedEnergy V net.cap (fun i => d i s))
        (fun s => cmoFinSum V (fun i =>
          realMul (net.cap i) (realMul (realAdd (d i s) (d i s)) (dd i s))))
        t0 t _ ht0 hSubInt
        (fun s hs0 hst => hDerivNonpos s hs0 (realLe_trans hst ht1))
    exact hAnti
  refine ⟨hGeneral t1 hv.intervalOrd (realLe_refl t1), hGeneral, ?_⟩
  intro hCapPos hInit t ht0 ht1 i
  have hEtLeE0 := hGeneral t ht0 ht1
  have hE0Zero : cmoWeightedEnergy V net.cap (fun k => d k t0) ≈ᵣ realZero := by
    refine realEquiv_trans (cmoFinSum_congr V (fun k => ?_)) (cmoFinSum_zero V)
    have hd0 : d k t0 ≈ᵣ realZero := cmo_equiv_imp_sub_zero (hInit k)
    exact realEquiv_trans
      (realMul_congr (realEquiv_refl _)
        (realEquiv_trans (realMul_congr hd0 hd0) (realMul_zero_right realZero)))
      (realMul_zero_right _)
  have hTermNn : ∀ k : Fin V,
      realZero ≤ᵣ realMul (net.cap k) (realMul (d k t) (d k t)) :=
    fun k =>
      realMul_nonneg
        (realLe_trans net.capLowerNonneg (net.capBoundedBelow k))
        (realSq_nonneg (d k t))
  have hSingleLe :
      realMul net.capLower (realMul (d i t) (d i t)) ≤ᵣ
        cmoWeightedEnergy V net.cap (fun k => d k t) :=
    realLe_trans
      (realMul_le_mul_of_nonneg_right (realSq_nonneg (d i t)) (net.capBoundedBelow i))
      (cmoFinSum_single_le V i hTermNn)
  have hLowerSqLe0 : realMul net.capLower (realMul (d i t) (d i t)) ≤ᵣ realZero :=
    realLe_congr (realEquiv_refl _) hE0Zero (realLe_trans hSingleLe hEtLeE0)
  have hInvNn : realZero ≤ᵣ realInvPos net.capLower hCapPos :=
    (cmo_pos_and_invPos_nonneg hCapPos).2
  have hSqLe0 : realMul (d i t) (d i t) ≤ᵣ realZero := by
    have hCancel :
        realMul (realInvPos net.capLower hCapPos)
          (realMul net.capLower (realMul (d i t) (d i t))) ≈ᵣ
        realMul (d i t) (d i t) :=
      realEquiv_trans
        (realEquiv_symm (realMul_assoc _ net.capLower _))
        (realEquiv_trans
          (realMul_congr
            (realEquiv_trans (realMul_comm _ net.capLower)
              (realMul_invPos_cancel net.capLower hCapPos))
            (realEquiv_refl _))
          (realOne_mul _))
    exact realLe_congr hCancel (realMul_zero_right _)
      (realMul_le_mul_of_nonneg_left hInvNn hLowerSqLe0)
  have hSqEq0 : realMul (d i t) (d i t) ≈ᵣ realZero :=
    realLe_antisymm hSqLe0 (realSq_nonneg (d i t))
  exact cmo_sub_zero_imp_equiv (cmo_sq_eq_zero_imp_zero hSqEq0)

/-! ## Section 3: Unconditional Itoh-Abe / Implicit-Midpoint Step Energy Dissipation -/

/-- One implicit-midpoint / Itoh-Abe discrete-gradient step advancing `uPrev` to `uNext`
    across arbitrary non-negative time step `h`. -/
structure IsItohAbeMidpointStep {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (h : CauchyReal)
    (srcMid uPrev uNext uMid : Fin V → CauchyReal) : Prop where
  stepNonneg : realZero ≤ᵣ h
  midpointRel : ∀ i : Fin V, realAdd (uMid i) (uMid i) ≈ᵣ realAdd (uNext i) (uPrev i)
  stepKcl : ∀ i : Fin V,
    realMul (net.cap i) (realSub (uNext i) (uPrev i)) ≈ᵣ
      realMul h (realSub (srcMid i) (mnaPassiveCurrent net uMid i))

private theorem mnaPassiveCurrent_zero {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hZeroBranch : ∀ e : Fin E, net.branchLaw e realZero ≈ᵣ realZero) :
    ∀ i : Fin V, mnaPassiveCurrent net (fun _ => realZero) i ≈ᵣ realZero := by
  intro i
  unfold mnaPassiveCurrent
  have hGyr0 : mnaMatVec V net.gyrator (fun _ => realZero) i ≈ᵣ realZero :=
    realEquiv_trans
      (cmoFinSum_congr V (fun k => realMul_zero_right (net.gyrator i k)))
      (cmoFinSum_zero V)
  have hLeak0 : realMul (net.nodalLeak i) realZero ≈ᵣ realZero :=
    realMul_zero_right (net.nodalLeak i)
  have hKcl0 :
      mnaKclDiv net.graph
        (fun e => net.branchLaw e (mnaBranchDrop net.graph (fun _ => realZero) e)) i ≈ᵣ
      realZero := by
    refine realEquiv_trans (cmoFinSum_congr E (fun e => ?_)) (cmoFinSum_zero E)
    have hDrop0 : mnaBranchDrop net.graph (fun _ => realZero) e ≈ᵣ realZero :=
      realSub_self realZero
    have hBr0 : net.branchLaw e (mnaBranchDrop net.graph (fun _ => realZero) e) ≈ᵣ realZero :=
      realEquiv_trans (net.branchCongr e hDrop0) (hZeroBranch e)
    exact realEquiv_trans (realMul_congr (realEquiv_refl _) hBr0) (realMul_zero_right _)
  exact realEquiv_trans
    (realAdd_congr hGyr0 (realEquiv_trans (realAdd_congr hLeak0 hKcl0) (realAdd_zero realZero)))
    (realAdd_zero realZero)

/-- **Flagship Gap 3B (Unconditional Itoh-Abe / Implicit-Midpoint Step Energy Balance)**:
    Every implicit-midpoint step `IsItohAbeMidpointStep` satisfies the exact discrete
    capacitive energy balance `V_C(uNext) - V_C(uPrev) ≈ᵣ 2 h <uMid, srcMid - F(uMid)>_V`,
    and for zero-bias passive networks (`g_e(0) ≈ᵣ 0`) with zero external source (`srcMid ≈ᵣ 0`),
    dissipates energy `V_C(uNext) ≤ᵣ V_C(uPrev)` unconditionally for every `h ≥ᵣ 0`. -/
theorem itohAbe_midpoint_step_energy_balance {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {h : CauchyReal}
    {srcMid uPrev uNext uMid : Fin V → CauchyReal}
    (hStep : IsItohAbeMidpointStep net h srcMid uPrev uNext uMid) :
    (realSub (cmoWeightedEnergy V net.cap uNext) (cmoWeightedEnergy V net.cap uPrev) ≈ᵣ
      realMul (realMul cmoTwo h)
        (realSub (cmoDot V uMid srcMid) (cmoDot V uMid (mnaPassiveCurrent net uMid)))) ∧
    ((∀ e : Fin E, net.branchLaw e realZero ≈ᵣ realZero) →
      (∀ i : Fin V, srcMid i ≈ᵣ realZero) →
      cmoWeightedEnergy V net.cap uNext ≤ᵣ cmoWeightedEnergy V net.cap uPrev) := by
  have hNodeEnergy : ∀ i : Fin V,
      realSub (realMul (net.cap i) (realMul (uNext i) (uNext i)))
        (realMul (net.cap i) (realMul (uPrev i) (uPrev i))) ≈ᵣ
      realMul (realMul cmoTwo h)
        (realSub (realMul (uMid i) (srcMid i))
          (realMul (uMid i) (mnaPassiveCurrent net uMid i))) := by
    intro i
    have h1 :
        realSub (realMul (net.cap i) (realMul (uNext i) (uNext i)))
          (realMul (net.cap i) (realMul (uPrev i) (uPrev i))) ≈ᵣ
        realMul (realAdd (uNext i) (uPrev i))
          (realMul (net.cap i) (realSub (uNext i) (uPrev i))) :=
      realEquiv_trans
        (realEquiv_symm (cmo_mul_sub_l (net.cap i) _ _))
        (realEquiv_trans
          (realMul_congr (realEquiv_refl _) (cmo_diff_sq_factor (uNext i) (uPrev i)))
          (realEquiv_trans
            (realEquiv_symm (realMul_assoc (net.cap i) (realAdd (uNext i) (uPrev i)) _))
            (realEquiv_trans
              (realMul_congr (realMul_comm (net.cap i) (realAdd (uNext i) (uPrev i))) (realEquiv_refl _))
              (realMul_assoc (realAdd (uNext i) (uPrev i)) (net.cap i) _))))
    have h2 :
        realMul (realAdd (uNext i) (uPrev i))
          (realMul (net.cap i) (realSub (uNext i) (uPrev i))) ≈ᵣ
        realMul (realMul cmoTwo (uMid i))
          (realMul h (realSub (srcMid i) (mnaPassiveCurrent net uMid i))) :=
      realMul_congr
        (realEquiv_trans (realEquiv_symm (hStep.midpointRel i)) (cmo_double_as_two_prod (uMid i)))
        (hStep.stepKcl i)
    have h3 :
        realMul (realMul cmoTwo (uMid i))
          (realMul h (realSub (srcMid i) (mnaPassiveCurrent net uMid i))) ≈ᵣ
        realMul (realMul cmoTwo h)
          (realMul (uMid i) (realSub (srcMid i) (mnaPassiveCurrent net uMid i))) :=
      realEquiv_trans
        (realMul_assoc cmoTwo (uMid i) _)
        (realEquiv_trans
          (realMul_congr (realEquiv_refl cmoTwo)
            (realEquiv_trans
              (realEquiv_symm (realMul_assoc (uMid i) h _))
              (realEquiv_trans
                (realMul_congr (realMul_comm (uMid i) h) (realEquiv_refl _))
                (realMul_assoc h (uMid i) _))))
          (realEquiv_symm (realMul_assoc cmoTwo h _)))
    exact realEquiv_trans h1
      (realEquiv_trans h2
        (realEquiv_trans h3
          (realMul_congr (realEquiv_refl _)
            (cmo_mul_sub_l (uMid i) (srcMid i) (mnaPassiveCurrent net uMid i)))))
  have hBalance :
      realSub (cmoWeightedEnergy V net.cap uNext) (cmoWeightedEnergy V net.cap uPrev) ≈ᵣ
        realMul (realMul cmoTwo h)
          (realSub (cmoDot V uMid srcMid) (cmoDot V uMid (mnaPassiveCurrent net uMid))) :=
    realEquiv_trans
      (realEquiv_symm (cmoFinSum_sub V _ _))
      (realEquiv_trans
        (cmoFinSum_congr V hNodeEnergy)
        (realEquiv_trans
          (cmoFinSum_scale V (realMul cmoTwo h) _)
          (realMul_congr (realEquiv_refl _) (cmoFinSum_sub V _ _))))
  refine ⟨hBalance, ?_⟩
  intro hZeroBranch hZeroSrc
  have hSrcDot0 : cmoDot V uMid srcMid ≈ᵣ realZero :=
    realEquiv_trans
      (cmoFinSum_congr V (fun i =>
        realEquiv_trans (realMul_congr (realEquiv_refl _) (hZeroSrc i)) (realMul_zero_right _)))
      (cmoFinSum_zero V)
  have hPass0 := mnaPassiveCurrent_zero net hZeroBranch
  have hMono0 := mnaPassiveCurrent_monotone_dissipation net uMid (fun _ => realZero)
  have hPassDotEq :
      cmoDot V (fun i => realSub (uMid i) realZero)
        (fun i => realSub (mnaPassiveCurrent net uMid i) (mnaPassiveCurrent net (fun _ => realZero) i)) ≈ᵣ
      cmoDot V uMid (mnaPassiveCurrent net uMid) :=
    cmoFinSum_congr V (fun i =>
      realMul_congr
        (realSub_zero (uMid i))
        (realEquiv_trans
          (realSub_congr (realEquiv_refl _) (hPass0 i))
          (realSub_zero _)))
  have hLeakNn : realZero ≤ᵣ cmoWeightedEnergy V net.nodalLeak (fun i => realSub (uMid i) realZero) :=
    cmoFinSum_nonneg V (fun i =>
      realMul_nonneg (net.nodalLeakNonneg i) (realSq_nonneg _))
  have hPassNn : realZero ≤ᵣ cmoDot V uMid (mnaPassiveCurrent net uMid) :=
    realLe_congr (realEquiv_refl realZero) hPassDotEq (realLe_trans hLeakNn hMono0)
  have hTwoHNn : realZero ≤ᵣ realMul cmoTwo h :=
    realMul_nonneg cmoTwo_nonneg hStep.stepNonneg
  have hProdNn : realZero ≤ᵣ realMul (realMul cmoTwo h) (cmoDot V uMid (mnaPassiveCurrent net uMid)) :=
    realMul_nonneg hTwoHNn hPassNn
  have hDiffEqNeg :
      realSub (cmoWeightedEnergy V net.cap uNext) (cmoWeightedEnergy V net.cap uPrev) ≈ᵣ
        realNeg (realMul (realMul cmoTwo h) (cmoDot V uMid (mnaPassiveCurrent net uMid))) :=
    realEquiv_trans hBalance
      (realEquiv_trans
        (realMul_congr (realEquiv_refl _)
          (realEquiv_trans
            (realSub_congr hSrcDot0 (realEquiv_refl _))
            (realZero_sub _)))
        (realMul_neg_right (realMul cmoTwo h) _))
  have hSubNonpos :
      realSub (cmoWeightedEnergy V net.cap uNext) (cmoWeightedEnergy V net.cap uPrev) ≤ᵣ realZero :=
    realLe_congr
      (realEquiv_trans (realZero_add _) (realEquiv_symm hDiffEqNeg))
      (realAdd_neg_cancel _)
      (realAdd_le_add hProdNn (realLe_refl _))
  exact cmo_le_of_sub_nonpos hSubNonpos

/-! ## Section 4: Global `O(h^2)` Midpoint-to-Continuum MNA Trajectory Convergence -/

/-- Multi-step implicit-midpoint vs. continuum MNA consistency and coercivity specification. -/
structure IsItohAbeConvergenceRun {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (N : Nat)
    (h T gMin mTruncSq : CauchyReal)
    (srcMid : Nat → Fin V → CauchyReal)
    (uGrid uMid vGrid vMid tau : Nat → Fin V → CauchyReal) : Prop where
  stepNonneg : realZero ≤ᵣ h
  truncNonneg : realZero ≤ᵣ mTruncSq
  horizonBound : realMul (realOfNat N) h ≤ᵣ T
  leakCoercive : ∀ i : Fin V, gMin ≤ᵣ net.nodalLeak i
  initMatch : ∀ i : Fin V, uGrid 0 i ≈ᵣ vGrid 0 i
  discreteSteps : ∀ n : Nat, n < N →
    IsItohAbeMidpointStep net h (srcMid n) (uGrid n) (uGrid (n + 1)) (uMid n)
  exactMidpoint : ∀ n : Nat, n < N → ∀ i : Fin V,
    realAdd (vMid n i) (vMid n i) ≈ᵣ realAdd (vGrid (n + 1) i) (vGrid n i)
  exactConsistency : ∀ n : Nat, n < N → ∀ i : Fin V,
    realMul (net.cap i) (realSub (vGrid (n + 1) i) (vGrid n i)) ≈ᵣ
      realMul h (realAdd (realSub (srcMid n i) (mnaPassiveCurrent net (vMid n) i)) (tau n i))
  localTruncOrder2 : ∀ n : Nat, n < N → ∀ i : Fin V,
    realMul (tau n i) (tau n i) ≤ᵣ
      realMul mTruncSq (realMul (realMul h h) (realMul h h))

private theorem cmo_young_square_absorb
    (x tau g : CauchyReal) (hg : RealPos g) :
    realAdd (realNeg (realMul (realMul cmoFour g) (realMul x x)))
      (realNeg (realMul cmoFour (realMul x tau))) ≤ᵣ
      realMul (realInvPos g hg) (realMul tau tau) := by
  let gInv := realInvPos g hg
  let u := realMul (realMul cmoTwo g) x
  have hgInvNn : realZero ≤ᵣ gInv := (cmo_pos_and_invPos_nonneg hg).2
  have hSqNn : realZero ≤ᵣ realMul gInv (realMul (realAdd u tau) (realAdd u tau)) :=
    realMul_nonneg hgInvNn (realSq_nonneg (realAdd u tau))
  have huSq :
      realMul gInv (realMul u u) ≈ᵣ realMul (realMul cmoFour g) (realMul x x) := by
    have h1 : realMul u u ≈ᵣ realMul g (realMul (realMul cmoFour g) (realMul x x)) := by
      have h2g : realMul (realMul cmoTwo g) (realMul cmoTwo g) ≈ᵣ
          realMul g (realMul cmoFour g) :=
        realEquiv_trans
          (realMul_assoc cmoTwo g (realMul cmoTwo g))
          (realEquiv_trans
            (realMul_congr (realEquiv_refl cmoTwo)
              (realEquiv_trans
                (realEquiv_symm (realMul_assoc g cmoTwo g))
                (realEquiv_trans
                  (realMul_congr (realMul_comm g cmoTwo) (realEquiv_refl g))
                  (realMul_assoc cmoTwo g g))))
            (realEquiv_trans
              (realEquiv_symm (realMul_assoc cmoTwo cmoTwo (realMul g g)))
              (realEquiv_trans
                (realMul_congr cmoTwo_mul_two (realEquiv_refl _))
                (realEquiv_trans
                  (realEquiv_symm (realMul_assoc cmoFour g g))
                  (realEquiv_trans
                    (realMul_congr (realMul_comm cmoFour g) (realEquiv_refl g))
                    (realMul_assoc g cmoFour g))))))
      have hRearr : realMul u u ≈ᵣ
          realMul (realMul (realMul cmoTwo g) (realMul cmoTwo g)) (realMul x x) :=
        realEquiv_trans
          (realMul_assoc (realMul cmoTwo g) x u)
          (realEquiv_trans
            (realMul_congr (realEquiv_refl _)
              (realEquiv_trans
                (realEquiv_symm (realMul_assoc x (realMul cmoTwo g) x))
                (realEquiv_trans
                  (realMul_congr (realMul_comm x (realMul cmoTwo g)) (realEquiv_refl x))
                  (realMul_assoc (realMul cmoTwo g) x x))))
            (realEquiv_symm (realMul_assoc (realMul cmoTwo g) (realMul cmoTwo g) (realMul x x))))
      exact realEquiv_trans hRearr
        (realEquiv_trans (realMul_congr h2g (realEquiv_refl _))
          (realMul_assoc g (realMul cmoFour g) (realMul x x)))
    exact realEquiv_trans
      (realMul_congr (realEquiv_refl gInv) h1)
      (realEquiv_trans
        (realEquiv_symm (realMul_assoc gInv g _))
        (realEquiv_trans
          (realMul_congr
            (realEquiv_trans (realMul_comm gInv g) (realMul_invPos_cancel g hg))
            (realEquiv_refl _))
          (realOne_mul _)))
  have huCross :
      realMul gInv (realAdd (realMul u tau) (realMul tau u)) ≈ᵣ
        realMul cmoFour (realMul x tau) := by
    have hDouble : realAdd (realMul u tau) (realMul tau u) ≈ᵣ
        realMul g (realMul cmoFour (realMul x tau)) := by
      have h1 : realAdd (realMul u tau) (realMul tau u) ≈ᵣ
          realMul cmoTwo (realMul u tau) :=
        realEquiv_trans
          (realAdd_congr (realEquiv_refl _) (realMul_comm tau u))
          (cmo_double_as_two_prod (realMul u tau))
      have h2 : realMul cmoTwo (realMul u tau) ≈ᵣ
          realMul (realMul cmoFour g) (realMul x tau) :=
        realEquiv_trans
          (realEquiv_symm (realMul_assoc cmoTwo u tau))
          (realEquiv_trans
            (realMul_congr
              (realEquiv_trans
                (realEquiv_symm (realMul_assoc cmoTwo (realMul cmoTwo g) x))
                (realMul_congr
                  (realEquiv_trans
                    (realEquiv_symm (realMul_assoc cmoTwo cmoTwo g))
                    (realMul_congr cmoTwo_mul_two (realEquiv_refl g)))
                  (realEquiv_refl x)))
              (realEquiv_refl tau))
            (realMul_assoc (realMul cmoFour g) x tau))
      exact realEquiv_trans h1
        (realEquiv_trans h2
          (realEquiv_trans
            (realMul_congr (realMul_comm cmoFour g) (realEquiv_refl _))
            (realMul_assoc g cmoFour (realMul x tau))))
    exact realEquiv_trans
      (realMul_congr (realEquiv_refl gInv) hDouble)
      (realEquiv_trans
        (realEquiv_symm (realMul_assoc gInv g _))
        (realEquiv_trans
          (realMul_congr
            (realEquiv_trans (realMul_comm gInv g) (realMul_invPos_cancel g hg))
            (realEquiv_refl _))
          (realOne_mul _)))
  have hQuadExpand :
      realMul gInv (realMul (realAdd u tau) (realAdd u tau)) ≈ᵣ
        realSub (realMul gInv (realMul tau tau))
          (realAdd (realNeg (realMul (realMul cmoFour g) (realMul x x)))
            (realNeg (realMul cmoFour (realMul x tau)))) := by
    let A := realMul (realMul cmoFour g) (realMul x x)
    let B := realMul cmoFour (realMul x tau)
    let C := realMul gInv (realMul tau tau)
    have hSq : realMul (realAdd u tau) (realAdd u tau) ≈ᵣ
        realAdd (realMul u u)
          (realAdd (realAdd (realMul u tau) (realMul tau u)) (realMul tau tau)) :=
      realEquiv_trans
        (realLeft_distrib (realAdd u tau) u tau)
        (realEquiv_trans
          (realAdd_congr (realRight_distrib u tau u) (realRight_distrib u tau tau))
          (realEquiv_trans
            (realAdd_assoc (realMul u u) (realMul tau u) _)
            (realAdd_congr (realEquiv_refl _)
              (realEquiv_trans
                (realEquiv_symm (realAdd_assoc (realMul tau u) (realMul u tau) (realMul tau tau)))
                (realAdd_congr (realAdd_comm (realMul tau u) (realMul u tau))
                  (realEquiv_refl _))))))
    have hDist :
        realMul gInv (realMul (realAdd u tau) (realAdd u tau)) ≈ᵣ
          realAdd A (realAdd B C) :=
      realEquiv_trans
        (realMul_congr (realEquiv_refl gInv) hSq)
        (realEquiv_trans
          (realLeft_distrib gInv _ _)
          (realAdd_congr huSq
            (realEquiv_trans
              (realLeft_distrib gInv _ _)
              (realAdd_congr huCross (realEquiv_refl C)))))
    have hTarget :
        realAdd A (realAdd B C) ≈ᵣ
          realSub C (realAdd (realNeg A) (realNeg B)) :=
      realEquiv_trans
        (realEquiv_symm (realAdd_assoc A B C))
        (realEquiv_trans
          (realAdd_comm (realAdd A B) C)
          (realEquiv_trans
            (realAdd_congr (realEquiv_refl C)
              (realEquiv_trans
                (realAdd_congr (realEquiv_symm (realNeg_neg A)) (realEquiv_symm (realNeg_neg B)))
                (realEquiv_symm (realNeg_add (realNeg A) (realNeg B)))))
            (realEquiv_symm (realSub_eq_add_neg C _))))
    exact realEquiv_trans hDist hTarget
  exact realLe_of_realSub_nonneg
    (realLe_congr (realEquiv_refl realZero) hQuadExpand hSqNn)

/-- **Flagship Gap 3C (Global `O(h^2)` Midpoint Convergence without Gronwall Blowup)**:
    Under `IsItohAbeConvergenceRun` with coercive nodal shunt floor `RealPos gMin`,
    both the doubled capacitive error energy `2 V_C(U^N - v^N)` and the unweighted
    lumped `l^2` nodal error `2 C_lower ||U^N - v^N||_2^2` are bounded globally at step `N`
    by `(T * gMin⁻¹ * V * mTruncSq) * h^4`, with zero exponential factor in branch Lipschitz
    slope and zero upper restriction on step size `h`. -/
theorem itohAbe_midpoint_converges_to_continuumMna {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {N : Nat}
    {h T gMin mTruncSq : CauchyReal}
    {srcMid uGrid uMid vGrid vMid tau : Nat → Fin V → CauchyReal}
    (hgPos : RealPos gMin)
    (hRun : IsItohAbeConvergenceRun net N h T gMin mTruncSq srcMid uGrid uMid vGrid vMid tau) :
    let errN : Fin V → CauchyReal := fun i => realSub (uGrid N i) (vGrid N i)
    let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
    let errConst : CauchyReal :=
      realMul T (realMul (realInvPos gMin hgPos) (realMul (realOfNat V) mTruncSq))
    (realMul cmoTwo (cmoWeightedEnergy V net.cap errN) ≤ᵣ realMul errConst hPow4) ∧
    (realMul (realMul cmoTwo net.capLower) (cmoDot V errN errN) ≤ᵣ realMul errConst hPow4) := by
  let err : Nat → Fin V → CauchyReal := fun n i => realSub (uGrid n i) (vGrid n i)
  let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
  let gInv : CauchyReal := realInvPos gMin hgPos
  let stepFactor : CauchyReal :=
    realMul gInv (realMul (realOfNat V) (realMul mTruncSq hPow4))
  let scaledE : Nat → CauchyReal :=
    fun n => realMul cmoTwo (cmoWeightedEnergy V net.cap (err n))
  have hStepBound : ∀ n : Nat, n < N →
      realSub (scaledE (n + 1)) (scaledE n) ≤ᵣ realMul h stepFactor := by
    intro n hn
    let ePrev : Fin V → CauchyReal := err n
    let eNext : Fin V → CauchyReal := err (n + 1)
    let eMid : Fin V → CauchyReal := fun i => realSub (uMid n i) (vMid n i)
    let dPassive : Fin V → CauchyReal :=
      fun i => realSub (mnaPassiveCurrent net (uMid n) i) (mnaPassiveCurrent net (vMid n) i)
    have hDStep := hRun.discreteSteps n hn
    have hMidErr : ∀ i : Fin V,
        realAdd (eMid i) (eMid i) ≈ᵣ realAdd (eNext i) (ePrev i) := by
      intro i
      exact realEquiv_trans
        (realEquiv_symm (cmo_sub_add_distrib (uMid n i) (uMid n i) (vMid n i) (vMid n i)))
        (realEquiv_trans
          (realSub_congr (hDStep.midpointRel i) (hRun.exactMidpoint n hn i))
          (cmo_sub_add_distrib (uGrid (n + 1) i) (uGrid n i) (vGrid (n + 1) i) (vGrid n i)))
    have hKclErr : ∀ i : Fin V,
        realMul (net.cap i) (realSub (eNext i) (ePrev i)) ≈ᵣ
          realMul h (realAdd (realNeg (dPassive i)) (realNeg (tau n i))) := by
      intro i
      have hDiffSwap :
          realSub (eNext i) (ePrev i) ≈ᵣ
            realSub (realSub (uGrid (n + 1) i) (uGrid n i))
              (realSub (vGrid (n + 1) i) (vGrid n i)) := by
        let a1 := uGrid (n + 1) i
        let b1 := vGrid (n + 1) i
        let a0 := uGrid n i
        let b0 := vGrid n i
        have hL : realSub (realSub a1 b1) (realSub a0 b0) ≈ᵣ
            realAdd (realAdd a1 (realNeg b1)) (realAdd (realNeg a0) b0) :=
          realEquiv_trans (realSub_eq_add_neg _ _)
            (realAdd_congr (realSub_eq_add_neg a1 b1)
              (realEquiv_trans (realNeg_congr (realSub_eq_add_neg a0 b0))
                (realEquiv_trans (realNeg_add a0 (realNeg b0))
                  (realAdd_congr (realEquiv_refl _) (realNeg_neg b0)))))
        have hR : realSub (realSub a1 a0) (realSub b1 b0) ≈ᵣ
            realAdd (realAdd a1 (realNeg a0)) (realAdd (realNeg b1) b0) :=
          realEquiv_trans (realSub_eq_add_neg _ _)
            (realAdd_congr (realSub_eq_add_neg a1 a0)
              (realEquiv_trans (realNeg_congr (realSub_eq_add_neg b1 b0))
                (realEquiv_trans (realNeg_add b1 (realNeg b0))
                  (realAdd_congr (realEquiv_refl _) (realNeg_neg b0)))))
        have hMid :
            realAdd (realAdd a1 (realNeg b1)) (realAdd (realNeg a0) b0) ≈ᵣ
              realAdd (realAdd a1 (realNeg a0)) (realAdd (realNeg b1) b0) :=
          realEquiv_trans (realAdd_assoc a1 (realNeg b1) _)
            (realEquiv_trans
              (realAdd_congr (realEquiv_refl a1)
                (realEquiv_trans (realEquiv_symm (realAdd_assoc (realNeg b1) (realNeg a0) b0))
                  (realEquiv_trans
                    (realAdd_congr (realAdd_comm (realNeg b1) (realNeg a0)) (realEquiv_refl b0))
                    (realAdd_assoc (realNeg a0) (realNeg b1) b0))))
              (realEquiv_symm (realAdd_assoc a1 (realNeg a0) _)))
        exact realEquiv_trans hL (realEquiv_trans hMid (realEquiv_symm hR))
      have hSubRhs :
          realSub (realSub (srcMid n i) (mnaPassiveCurrent net (uMid n) i))
            (realAdd (realSub (srcMid n i) (mnaPassiveCurrent net (vMid n) i)) (tau n i)) ≈ᵣ
          realAdd (realNeg (dPassive i)) (realNeg (tau n i)) := by
        let s := srcMid n i
        let fu := mnaPassiveCurrent net (uMid n) i
        let fv := mnaPassiveCurrent net (vMid n) i
        let tr := tau n i
        have h1 :
            realSub (realSub s fu) (realAdd (realSub s fv) tr) ≈ᵣ
              realAdd (realSub (realSub s fu) (realSub s fv)) (realNeg tr) :=
          realEquiv_trans
            (realSub_eq_add_neg _ _)
            (realEquiv_trans
              (realAdd_congr (realEquiv_refl _) (realNeg_add (realSub s fv) tr))
              (realEquiv_trans
                (realEquiv_symm (realAdd_assoc (realSub s fu) (realNeg (realSub s fv)) (realNeg tr)))
                (realAdd_congr
                  (realEquiv_symm (realSub_eq_add_neg (realSub s fu) (realSub s fv)))
                  (realEquiv_refl _))))
        have h2 : realSub (realSub s fu) (realSub s fv) ≈ᵣ realNeg (realSub fu fv) := by
          have ha : realSub (realSub s fu) (realSub s fv) ≈ᵣ
              realAdd (realAdd s (realNeg fu)) (realAdd (realNeg s) fv) :=
            realEquiv_trans (realSub_eq_add_neg _ _)
              (realAdd_congr (realSub_eq_add_neg s fu)
                (realEquiv_trans (realNeg_congr (realSub_eq_add_neg s fv))
                  (realEquiv_trans (realNeg_add s (realNeg fv))
                    (realAdd_congr (realEquiv_refl _) (realNeg_neg fv)))))
          have hb : realAdd (realAdd s (realNeg fu)) (realAdd (realNeg s) fv) ≈ᵣ
              realAdd (realAdd s (realNeg s)) (realAdd (realNeg fu) fv) :=
            realEquiv_trans (realAdd_assoc s (realNeg fu) _)
              (realEquiv_trans
                (realAdd_congr (realEquiv_refl s)
                  (realEquiv_trans (realEquiv_symm (realAdd_assoc (realNeg fu) (realNeg s) fv))
                    (realEquiv_trans
                      (realAdd_congr (realAdd_comm (realNeg fu) (realNeg s)) (realEquiv_refl fv))
                      (realAdd_assoc (realNeg s) (realNeg fu) fv))))
                (realEquiv_symm (realAdd_assoc s (realNeg s) _)))
          have hc : realAdd (realNeg fu) fv ≈ᵣ realNeg (realSub fu fv) :=
            realEquiv_trans
              (realAdd_congr (realEquiv_refl _) (realEquiv_symm (realNeg_neg fv)))
              (realEquiv_trans
                (realEquiv_symm (realNeg_add fu (realNeg fv)))
                (realNeg_congr (realEquiv_symm (realSub_eq_add_neg fu fv))))
          exact realEquiv_trans ha
            (realEquiv_trans hb
              (realEquiv_trans (realAdd_congr (realAdd_neg_cancel s) hc) (realZero_add _)))
        exact realEquiv_trans h1 (realAdd_congr h2 (realEquiv_refl _))
      exact realEquiv_trans
        (realMul_congr (realEquiv_refl _) hDiffSwap)
        (realEquiv_trans
          (cmo_mul_sub_l (net.cap i) _ _)
          (realEquiv_trans
            (realSub_congr (hDStep.stepKcl i) (hRun.exactConsistency n hn i))
            (realEquiv_trans
              (realEquiv_symm (cmo_mul_sub_l h _ _))
              (realMul_congr (realEquiv_refl h) hSubRhs))))
    have hEnergyIdentity :
        realSub (scaledE (n + 1)) (scaledE n) ≈ᵣ
          realMul h
            (realAdd (realNeg (realMul cmoFour (cmoDot V eMid dPassive)))
              (cmoFinSum V (fun i => realNeg (realMul cmoFour (realMul (eMid i) (tau n i)))))) := by
      have hNode : ∀ i : Fin V,
          realMul cmoTwo
            (realSub (realMul (net.cap i) (realMul (eNext i) (eNext i)))
              (realMul (net.cap i) (realMul (ePrev i) (ePrev i)))) ≈ᵣ
          realMul h
            (realAdd (realNeg (realMul cmoFour (realMul (eMid i) (dPassive i))))
              (realNeg (realMul cmoFour (realMul (eMid i) (tau n i))))) := by
        intro i
        have h1 :
            realSub (realMul (net.cap i) (realMul (eNext i) (eNext i)))
              (realMul (net.cap i) (realMul (ePrev i) (ePrev i))) ≈ᵣ
            realMul (realMul cmoTwo (eMid i))
              (realMul h (realAdd (realNeg (dPassive i)) (realNeg (tau n i)))) :=
          realEquiv_trans
            (realEquiv_symm (cmo_mul_sub_l (net.cap i) _ _))
            (realEquiv_trans
              (realMul_congr (realEquiv_refl _) (cmo_diff_sq_factor (eNext i) (ePrev i)))
              (realEquiv_trans
                (realEquiv_symm (realMul_assoc (net.cap i) (realAdd (eNext i) (ePrev i)) _))
                (realEquiv_trans
                  (realMul_congr (realMul_comm (net.cap i) (realAdd (eNext i) (ePrev i))) (realEquiv_refl _))
                  (realEquiv_trans
                    (realMul_assoc (realAdd (eNext i) (ePrev i)) (net.cap i) _)
                    (realMul_congr
                      (realEquiv_trans (realEquiv_symm (hMidErr i)) (cmo_double_as_two_prod (eMid i)))
                      (hKclErr i))))))
        have h2 :
            realMul cmoTwo
              (realMul (realMul cmoTwo (eMid i))
                (realMul h (realAdd (realNeg (dPassive i)) (realNeg (tau n i))))) ≈ᵣ
            realMul h
              (realMul (realMul cmoFour (eMid i))
                (realAdd (realNeg (dPassive i)) (realNeg (tau n i)))) := by
          have hFour : realMul cmoTwo (realMul cmoTwo (eMid i)) ≈ᵣ realMul cmoFour (eMid i) :=
            realEquiv_trans
              (realEquiv_symm (realMul_assoc cmoTwo cmoTwo (eMid i)))
              (realMul_congr cmoTwo_mul_two (realEquiv_refl _))
          exact realEquiv_trans
            (realEquiv_symm (realMul_assoc cmoTwo (realMul cmoTwo (eMid i)) _))
            (realEquiv_trans
              (realMul_congr hFour (realEquiv_refl _))
              (realEquiv_trans
                (realEquiv_symm (realMul_assoc (realMul cmoFour (eMid i)) h _))
                (realEquiv_trans
                  (realMul_congr (realMul_comm (realMul cmoFour (eMid i)) h) (realEquiv_refl _))
                  (realMul_assoc h (realMul cmoFour (eMid i)) _))))
        have h3 :
            realMul (realMul cmoFour (eMid i))
              (realAdd (realNeg (dPassive i)) (realNeg (tau n i))) ≈ᵣ
            realAdd (realNeg (realMul cmoFour (realMul (eMid i) (dPassive i))))
              (realNeg (realMul cmoFour (realMul (eMid i) (tau n i)))) := by
          have hTermNeg : ∀ z : CauchyReal,
              realMul (realMul cmoFour (eMid i)) (realNeg z) ≈ᵣ
                realNeg (realMul cmoFour (realMul (eMid i) z)) :=
            fun z =>
              realEquiv_trans
                (realMul_neg_right (realMul cmoFour (eMid i)) z)
                (realNeg_congr (realMul_assoc cmoFour (eMid i) z))
          exact realEquiv_trans
            (realLeft_distrib (realMul cmoFour (eMid i)) _ _)
            (realAdd_congr (hTermNeg (dPassive i)) (hTermNeg (tau n i)))
        exact realEquiv_trans
          (realMul_congr (realEquiv_refl cmoTwo) h1)
          (realEquiv_trans h2 (realMul_congr (realEquiv_refl h) h3))
      have hLhs :
          realSub (scaledE (n + 1)) (scaledE n) ≈ᵣ
            cmoFinSum V (fun i =>
              realMul cmoTwo
                (realSub (realMul (net.cap i) (realMul (eNext i) (eNext i)))
                  (realMul (net.cap i) (realMul (ePrev i) (ePrev i))))) :=
        realEquiv_trans
          (realEquiv_symm (cmo_mul_sub_l cmoTwo _ _))
          (realEquiv_trans
            (realMul_congr (realEquiv_refl cmoTwo) (realEquiv_symm (cmoFinSum_sub V _ _)))
            (realEquiv_symm (cmoFinSum_scale V cmoTwo _)))
      have hNegFourDot :
          cmoFinSum V (fun i => realNeg (realMul cmoFour (realMul (eMid i) (dPassive i)))) ≈ᵣ
            realNeg (realMul cmoFour (cmoDot V eMid dPassive)) :=
        realEquiv_trans
          (cmoFinSum_neg V (fun i => realMul cmoFour (realMul (eMid i) (dPassive i))))
          (realNeg_congr (cmoFinSum_scale V cmoFour _))
      exact realEquiv_trans hLhs
        (realEquiv_trans
          (cmoFinSum_congr V hNode)
          (realEquiv_trans
            (cmoFinSum_scale V h _)
            (realMul_congr (realEquiv_refl h)
              (realEquiv_trans
                (cmoFinSum_add V _ _)
                (realAdd_congr hNegFourDot (realEquiv_refl _))))))
    have hDissLower :
        cmoFinSum V (fun i => realMul (realMul cmoFour gMin) (realMul (eMid i) (eMid i))) ≤ᵣ
          realMul cmoFour (cmoDot V eMid dPassive) := by
      have h1 :
          cmoFinSum V (fun i => realMul gMin (realMul (eMid i) (eMid i))) ≤ᵣ
            cmoWeightedEnergy V net.nodalLeak eMid :=
        cmoFinSum_le V (fun i =>
          realMul_le_mul_of_nonneg_right (realSq_nonneg (eMid i)) (hRun.leakCoercive i))
      have h2 := realLe_trans h1 (mnaPassiveCurrent_monotone_dissipation net (uMid n) (vMid n))
      have hScale :
          cmoFinSum V (fun i => realMul (realMul cmoFour gMin) (realMul (eMid i) (eMid i))) ≈ᵣ
            realMul cmoFour (cmoFinSum V (fun i => realMul gMin (realMul (eMid i) (eMid i)))) :=
        realEquiv_trans
          (cmoFinSum_congr V (fun i => realMul_assoc cmoFour gMin _))
          (cmoFinSum_scale V cmoFour _)
      exact realLe_congr (realEquiv_symm hScale) (realEquiv_refl _)
        (realMul_le_mul_of_nonneg_left cmoFour_nonneg h2)
    have hNegDissLe :
        realNeg (realMul cmoFour (cmoDot V eMid dPassive)) ≤ᵣ
          cmoFinSum V (fun i => realNeg (realMul (realMul cmoFour gMin) (realMul (eMid i) (eMid i)))) := by
      have hNeg1 :
          realNeg (realMul cmoFour (cmoDot V eMid dPassive)) ≤ᵣ
            realNeg (cmoFinSum V (fun i => realMul (realMul cmoFour gMin) (realMul (eMid i) (eMid i)))) := by
        let A := cmoFinSum V (fun i => realMul (realMul cmoFour gMin) (realMul (eMid i) (eMid i)))
        let B := realMul cmoFour (cmoDot V eMid dPassive)
        have hSub : realZero ≤ᵣ realSub B A := realSub_nonneg_of_realLe hDissLower
        have hEq : realSub B A ≈ᵣ realSub (realNeg A) (realNeg B) :=
          realEquiv_trans (realSub_eq_add_neg B A)
            (realEquiv_trans (realAdd_comm B (realNeg A))
              (realEquiv_trans
                (realAdd_congr (realEquiv_refl _) (realEquiv_symm (realNeg_neg B)))
                (realEquiv_symm (realSub_eq_add_neg (realNeg A) (realNeg B)))))
        exact realLe_of_realSub_nonneg (realLe_congr (realEquiv_refl realZero) hEq hSub)
      exact realLe_congr (realEquiv_refl _) (realEquiv_symm (cmoFinSum_neg V _)) hNeg1
    have hInnerLe :
        realAdd (realNeg (realMul cmoFour (cmoDot V eMid dPassive)))
          (cmoFinSum V (fun i => realNeg (realMul cmoFour (realMul (eMid i) (tau n i))))) ≤ᵣ
        stepFactor := by
      have hComb1 :=
        realAdd_le_add hNegDissLe
          (realLe_refl (cmoFinSum V (fun i => realNeg (realMul cmoFour (realMul (eMid i) (tau n i))))))
      have hSumYoung :
          cmoFinSum V (fun i =>
            realAdd (realNeg (realMul (realMul cmoFour gMin) (realMul (eMid i) (eMid i))))
              (realNeg (realMul cmoFour (realMul (eMid i) (tau n i))))) ≤ᵣ
          cmoFinSum V (fun i => realMul gInv (realMul (tau n i) (tau n i))) :=
        cmoFinSum_le V (fun i => cmo_young_square_absorb (eMid i) (tau n i) gMin hgPos)
      have hTauLe :
          cmoFinSum V (fun i => realMul gInv (realMul (tau n i) (tau n i))) ≤ᵣ stepFactor := by
        have hInvNn : realZero ≤ᵣ gInv := (cmo_pos_and_invPos_nonneg hgPos).2
        have hEach : ∀ i : Fin V,
            realMul gInv (realMul (tau n i) (tau n i)) ≤ᵣ
              realMul gInv (realMul mTruncSq hPow4) :=
          fun i => realMul_le_mul_of_nonneg_left hInvNn (hRun.localTruncOrder2 n hn i)
        have hConstEq :
            cmoFinSum V (fun _ => realMul gInv (realMul mTruncSq hPow4)) ≈ᵣ stepFactor :=
          realEquiv_trans
            (cmoFinSum_const V (realMul gInv (realMul mTruncSq hPow4)))
            (realEquiv_trans
              (realEquiv_symm (realMul_assoc (realOfNat V) gInv (realMul mTruncSq hPow4)))
              (realEquiv_trans
                (realMul_congr (realMul_comm (realOfNat V) gInv) (realEquiv_refl _))
                (realMul_assoc gInv (realOfNat V) (realMul mTruncSq hPow4))))
        exact realLe_congr (realEquiv_refl _) hConstEq (cmoFinSum_le V hEach)
      exact realLe_trans
        (realLe_congr (realEquiv_refl _) (realEquiv_symm (cmoFinSum_add V _ _)) hComb1)
        (realLe_trans hSumYoung hTauLe)
    exact realLe_congr
      (realEquiv_symm hEnergyIdentity)
      (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_left hRun.stepNonneg hInnerLe)
  have hTelescopeLe := realSum_le_sum_lt N hStepBound
  have hInitZero : scaledE 0 ≈ᵣ realZero := by
    have hE0 : cmoWeightedEnergy V net.cap (err 0) ≈ᵣ realZero := by
      refine realEquiv_trans (cmoFinSum_congr V (fun i => ?_)) (cmoFinSum_zero V)
      have hi0 : err 0 i ≈ᵣ realZero := cmo_equiv_imp_sub_zero (hRun.initMatch i)
      exact realEquiv_trans
        (realMul_congr (realEquiv_refl _)
          (realEquiv_trans (realMul_congr hi0 hi0) (realMul_zero_right realZero)))
        (realMul_zero_right _)
    exact realEquiv_trans (realMul_congr (realEquiv_refl cmoTwo) hE0) (realMul_zero_right cmoTwo)
  have hLhsEq :
      realSum (fun n => realSub (scaledE (n + 1)) (scaledE n)) N ≈ᵣ scaledE N :=
    realEquiv_trans
      (realSum_telescope scaledE N)
      (realEquiv_trans
        (realSub_congr (realEquiv_refl _) hInitZero)
        (realSub_zero (scaledE N)))
  have hStepFactorNn : realZero ≤ᵣ stepFactor :=
    realMul_nonneg ((cmo_pos_and_invPos_nonneg hgPos).2)
      (realMul_nonneg (cmo_realOfNat_nonneg V)
        (realMul_nonneg hRun.truncNonneg
          (realMul_nonneg (realSq_nonneg h) (realSq_nonneg h))))
  have hRhsLe :
      realSum (fun _ => realMul h stepFactor) N ≤ᵣ
        realMul (realMul T (realMul gInv (realMul (realOfNat V) mTruncSq))) hPow4 := by
    have h1 :
        realSum (fun _ => realMul h stepFactor) N ≈ᵣ
          realMul (realMul (realOfNat N) h) stepFactor :=
      realEquiv_trans
        (realSum_const (realMul h stepFactor) N)
        (realEquiv_symm (realMul_assoc (realOfNat N) h stepFactor))
    have h2 :
        realMul (realMul (realOfNat N) h) stepFactor ≤ᵣ realMul T stepFactor :=
      realMul_le_mul_of_nonneg_right hStepFactorNn hRun.horizonBound
    have h3 :
        realMul T stepFactor ≈ᵣ
          realMul (realMul T (realMul gInv (realMul (realOfNat V) mTruncSq))) hPow4 :=
      realEquiv_trans
        (realMul_congr (realEquiv_refl T)
          (realEquiv_trans
            (realMul_congr (realEquiv_refl gInv)
              (realEquiv_symm (realMul_assoc (realOfNat V) mTruncSq hPow4)))
            (realEquiv_symm (realMul_assoc gInv (realMul (realOfNat V) mTruncSq) hPow4))))
        (realEquiv_symm (realMul_assoc T _ hPow4))
    exact realLe_congr (realEquiv_symm h1) h3 h2
  have hMainBound :
      scaledE N ≤ᵣ
        realMul (realMul T (realMul gInv (realMul (realOfNat V) mTruncSq))) hPow4 :=
    realLe_trans (realLe_congr hLhsEq (realEquiv_refl _) hTelescopeLe) hRhsLe
  have hLowerBound :
      realMul (realMul cmoTwo net.capLower) (cmoDot V (err N) (err N)) ≤ᵣ scaledE N := by
    have hDotLe :
        realMul net.capLower (cmoDot V (err N) (err N)) ≤ᵣ
          cmoWeightedEnergy V net.cap (err N) :=
      realLe_congr
        (cmoFinSum_scale V net.capLower (fun i => realMul (err N i) (err N i)))
        (realEquiv_refl _)
        (cmoFinSum_le V (fun i =>
          realMul_le_mul_of_nonneg_right (realSq_nonneg (err N i)) (net.capBoundedBelow i)))
    exact realLe_congr
      (realEquiv_symm (realMul_assoc cmoTwo net.capLower _))
      (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_left cmoTwo_nonneg hDotLe)
  exact ⟨hMainBound, realLe_trans hLowerBound hMainBound⟩

/-! ## Section 5: Concrete 2-Node Gyrator-Coupled `realExp` & Discrete Witnesses -/

def cmoFin2Zero : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
def cmoFin2One : Fin 2 := ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩

private theorem cmo_fin2_cases (i : Fin 2) : i = cmoFin2Zero ∨ i = cmoFin2One := by
  cases i with
  | mk v hv =>
    cases v with
    | zero => exact Or.inl rfl
    | succ v1 =>
      cases v1 with
      | zero => exact Or.inr rfl
      | succ v2 =>
        exact False.elim
          (Nat.not_lt_zero v2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))

def twoNodeGyratorGraph : MnaRealGraph 2 1 where
  src := fun _ => cmoFin2Zero
  dst := fun _ => cmoFin2One

def twoNodeSkewMat (i k : Fin 2) : CauchyReal :=
  if i.val = 0 ∧ k.val = 1 then realOne
  else if i.val = 1 ∧ k.val = 0 then realNeg realOne
  else realZero

theorem twoNodeSkewMat_isSkew : IsSkewSymRealMat 2 twoNodeSkewMat := by
  intro i k
  cases cmo_fin2_cases i with
  | inl hi0 =>
    rw [hi0]
    cases cmo_fin2_cases k with
    | inl hk0 =>
      rw [hk0]
      show realZero ≈ᵣ realNeg realZero
      exact realEquiv_symm realNeg_zero
    | inr hk1 =>
      rw [hk1]
      show realOne ≈ᵣ realNeg (realNeg realOne)
      exact realEquiv_symm (realNeg_neg realOne)
  | inr hi1 =>
    rw [hi1]
    cases cmo_fin2_cases k with
    | inl hk0 =>
      rw [hk0]
      show realNeg realOne ≈ᵣ realNeg realOne
      exact realEquiv_refl _
    | inr hk1 =>
      rw [hk1]
      show realZero ≈ᵣ realNeg realZero
      exact realEquiv_symm realNeg_zero

def twoNodeExpGyratorNet : ContinuumMnaNetwork 2 1 where
  graph := twoNodeGyratorGraph
  cap := fun _ => realOne
  capLower := realOne
  gyrator := twoNodeSkewMat
  branchLaw := fun _ u => u
  nodalLeak := fun _ => realOne
  capLowerNonneg := cmo_zero_le_one
  capBoundedBelow := fun _ => realLe_refl realOne
  gyratorSkew := twoNodeSkewMat_isSkew
  branchCongr := fun _ _ _ h => h
  branchMonotone := fun _ u w => realSq_nonneg (realSub u w)
  nodalLeakNonneg := fun _ => cmo_zero_le_one

def twoNodeExpSource (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  if i.val = 0 then realAdd (realExp t) (realAdd (realExp t) (realExp t))
  else realExp t

/-- Concrete witness theorem: transcendental `realExp` state trajectory solves the 2-node
    gyrator-coupled continuum MNA ODE on `[realZero, realOne]`. -/
theorem twoNodeExpGyrator_isContinuumMnaSolution :
    IsContinuumMnaSolutionOn
      twoNodeExpGyratorNet
      twoNodeExpSource
      (fun _ t => realExp t)
      (fun _ t => realExp t)
      realZero realOne
      (fun _ k => realBound (realExp realOne) * (k + 1) - 1)
      (realBound (realExp realOne))
      (realBound (realExp realOne)) := by
  have hExpBd : ∀ t : CauchyReal, realZero ≤ᵣ t → t ≤ᵣ realOne →
      realAbs (realExp t) ≤ᵣ realOfNat (realBound (realExp realOne)) := by
    intro t _ ht1
    have hExpNn : realZero ≤ᵣ realExp t := (cmo_pos_and_invPos_nonneg (realExp_pos t)).1
    have h1 : realAbs (realExp t) ≤ᵣ realExp realOne :=
      realLe_congr (realEquiv_symm (realAbs_of_nonneg hExpNn)) (realEquiv_refl _)
        (realExp_le_of_le ht1)
    exact realLe_trans h1
      (realLe_trans (cmo_self_le_abs (realExp realOne)) (realAbs_le_realBound (realExp realOne)))
  refine
    { intervalOrd := cmo_zero_le_one
      hasDeriv := fun _ => hasUniformDeriv_exp realZero realOne
      boundState := fun _ t ht0 ht1 => hExpBd t ht0 ht1
      boundDeriv := fun _ t ht0 ht1 => hExpBd t ht0 ht1
      kclOde := ?_ }
  intro i t _ _
  let et := realExp t
  have hKclZero : ∀ node : Fin 2,
      mnaKclDiv twoNodeGyratorGraph
        (fun e => mnaBranchDrop twoNodeGyratorGraph (fun _ => et) e) node ≈ᵣ
      realZero := by
    intro node
    unfold mnaKclDiv cmoFinSum mnaBranchDrop
    exact realEquiv_trans
      (realAdd_congr (realEquiv_refl realZero)
        (realEquiv_trans
          (realMul_congr (realEquiv_refl _) (realSub_self et))
          (realMul_zero_right _)))
      (realAdd_zero realZero)
  cases cmo_fin2_cases i with
  | inl hi0 =>
      rw [hi0]
      have hGyr0 : mnaMatVec 2 twoNodeSkewMat (fun _ => et) cmoFin2Zero ≈ᵣ et := by
        unfold mnaMatVec cmoFinSum
        have hFirst : realAdd realZero (realMul realZero et) ≈ᵣ realZero :=
          realEquiv_trans
            (realAdd_congr (realEquiv_refl realZero) (realMul_zero_left et))
            (realAdd_zero realZero)
        exact realEquiv_trans
          (realAdd_congr hFirst (realOne_mul et))
          (realZero_add et)
      have hPass0 : mnaPassiveCurrent twoNodeExpGyratorNet (fun _ => et) cmoFin2Zero ≈ᵣ
          realAdd et et := by
        unfold mnaPassiveCurrent
        exact realEquiv_trans
          (realAdd_congr hGyr0
            (realEquiv_trans
              (realAdd_congr (realOne_mul et) (hKclZero cmoFin2Zero))
              (realAdd_zero et)))
          (realEquiv_refl _)
      have hRhs0 :
          realSub (twoNodeExpSource cmoFin2Zero t)
            (mnaPassiveCurrent twoNodeExpGyratorNet (fun _ => et) cmoFin2Zero) ≈ᵣ et := by
        show realSub (realAdd et (realAdd et et)) _ ≈ᵣ et
        exact realEquiv_trans
          (realSub_congr (realEquiv_refl _) hPass0)
          (realEquiv_trans
            (realSub_eq_add_neg (realAdd et (realAdd et et)) (realAdd et et))
            (realEquiv_trans
              (realAdd_assoc et (realAdd et et) (realNeg (realAdd et et)))
              (realEquiv_trans
                (realAdd_congr (realEquiv_refl et) (realAdd_neg_cancel (realAdd et et)))
                (realAdd_zero et))))
      exact realEquiv_trans (realOne_mul et) (realEquiv_symm hRhs0)
  | inr hi1 =>
      rw [hi1]
      have hGyr1 : mnaMatVec 2 twoNodeSkewMat (fun _ => et) cmoFin2One ≈ᵣ realNeg et := by
        unfold mnaMatVec cmoFinSum
        have hFirst : realAdd realZero (realMul (realNeg realOne) et) ≈ᵣ realNeg et :=
          realEquiv_trans
            (realAdd_congr (realEquiv_refl realZero)
              (realEquiv_trans (realMul_neg_left realOne et) (realNeg_congr (realOne_mul et))))
            (realZero_add (realNeg et))
        exact realEquiv_trans
          (realAdd_congr hFirst (realMul_zero_left et))
          (realAdd_zero (realNeg et))
      have hPass1 : mnaPassiveCurrent twoNodeExpGyratorNet (fun _ => et) cmoFin2One ≈ᵣ
          realZero := by
        unfold mnaPassiveCurrent
        exact realEquiv_trans
          (realAdd_congr hGyr1
            (realEquiv_trans
              (realAdd_congr (realOne_mul et) (hKclZero cmoFin2One))
              (realAdd_zero et)))
          (realNeg_add_cancel et)
      have hRhs1 :
          realSub (twoNodeExpSource cmoFin2One t)
            (mnaPassiveCurrent twoNodeExpGyratorNet (fun _ => et) cmoFin2One) ≈ᵣ et := by
        show realSub et _ ≈ᵣ et
        exact realEquiv_trans
          (realSub_congr (realEquiv_refl et) hPass1)
          (realSub_zero et)
      exact realEquiv_trans (realOne_mul et) (realEquiv_symm hRhs1)

/-- Concrete witness theorem for `IsItohAbeMidpointStep` on `twoNodeExpGyratorNet`. -/
theorem twoNodeEquilibrium_isItohAbeMidpointStep :
    IsItohAbeMidpointStep
      twoNodeExpGyratorNet
      realOne
      (fun _ => realZero)
      (fun _ => realZero)
      (fun _ => realZero)
      (fun _ => realZero) := by
  have hPass0 := mnaPassiveCurrent_zero twoNodeExpGyratorNet (fun _ => realEquiv_refl realZero)
  refine
    { stepNonneg := cmo_zero_le_one
      midpointRel := fun _ => realEquiv_refl _
      stepKcl := fun i => ?_ }
  have hL : realMul realOne (realSub realZero realZero) ≈ᵣ realZero :=
    realEquiv_trans (realOne_mul _) (realSub_self realZero)
  have hR : realMul realOne
      (realSub realZero (mnaPassiveCurrent twoNodeExpGyratorNet (fun _ => realZero) i)) ≈ᵣ
      realZero :=
    realEquiv_trans
      (realOne_mul _)
      (realEquiv_trans
        (realSub_congr (realEquiv_refl realZero) (hPass0 i))
        (realSub_self realZero))
  exact realEquiv_trans hL (realEquiv_symm hR)

/-- Concrete multi-step witness theorem for `IsItohAbeConvergenceRun` on `twoNodeExpGyratorNet`. -/
theorem twoNodeZero_isItohAbeConvergenceRun :
    IsItohAbeConvergenceRun
      twoNodeExpGyratorNet
      1
      realOne
      realOne
      realOne
      realZero
      (fun _ _ => realZero)
      (fun _ _ => realZero)
      (fun _ _ => realZero)
      (fun _ _ => realZero)
      (fun _ _ => realZero)
      (fun _ _ => realZero) := by
  have hPass0 := mnaPassiveCurrent_zero twoNodeExpGyratorNet (fun _ => realEquiv_refl realZero)
  refine
    { stepNonneg := cmo_zero_le_one
      truncNonneg := realLe_refl realZero
      horizonBound :=
        realLe_of_equiv
          (realEquiv_trans
            (realMul_congr (realEquiv_symm cmo_one_eq_realOfNat_one) (realEquiv_refl realOne))
            (realOne_mul realOne))
      leakCoercive := fun _ => realLe_refl realOne
      initMatch := fun _ => realEquiv_refl realZero
      discreteSteps := fun _ _ => twoNodeEquilibrium_isItohAbeMidpointStep
      exactMidpoint := fun _ _ _ => realEquiv_refl _
      exactConsistency := fun _ _ i => ?_
      localTruncOrder2 := fun _ _ _ =>
        realLe_of_equiv
          (realEquiv_trans
            (realMul_zero_left realZero)
            (realEquiv_symm (realMul_zero_left _))) }
  have hL : realMul realOne (realSub realZero realZero) ≈ᵣ realZero :=
    realEquiv_trans (realOne_mul _) (realSub_self realZero)
  have hR :
      realMul realOne
        (realAdd
          (realSub realZero (mnaPassiveCurrent twoNodeExpGyratorNet (fun _ => realZero) i))
          realZero) ≈ᵣ realZero :=
    realEquiv_trans
      (realOne_mul _)
      (realEquiv_trans
        (realAdd_zero _)
        (realEquiv_trans
          (realSub_congr (realEquiv_refl realZero) (hPass0 i))
          (realSub_self realZero)))
  exact realEquiv_trans hL (realEquiv_symm hR)

end AxiomaticCircuits
