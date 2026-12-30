import FieldLean.Algebra.MultivariatePolynomial
import FieldLean.Analysis.CauchyReal
import FieldLean.Analysis.RiemannIntegralFTC
import FieldLean.Analysis.ExponentialHyperbolic

set_option autoImplicit false

namespace AxiomaticCircuits

/-!
# Constructive Multi-Node MNA Continuum ODE & Itoh-Abe Discrete-Gradient Convergence

Closes Frontier Gap 3 in zero-axiom stock Lean 4.15.0 (`Init`-only, `0` `simp`, `0` `funext`):
1. Multi-node `CauchyReal` incidence calculus, exact Tellegen coboundary-divergence duality
   (`mnaReal_tellegen_adjoint`, `mnaReal_tellegen_orthog`), and skew-symmetric multi-port
   gyrator quadratic-form neutrality (`mnaReal_skew_gyrator_quadForm_zero`).
2. General constructive uniform-derivative antitone theorem (`hasUniformDeriv_nonpos_antitone`)
   without requiring uniform continuity of the derivative, nonlinear passive
   `ContinuumMnaNetwork V E` ODE formulation (`IsContinuumMnaSolutionOn` and bound-free
   `IsContinuumMnaSolutionAutoOn`), constructive Lyapunov contraction, and continuum IVP
   uniqueness (`continuumMna_contraction_and_ivp_unique`,
   `continuumMna_contraction_and_ivp_unique_auto`).
3. Constant-capacitance implicit-midpoint energy dissipation balance
   (`itohAbe_midpoint_step_energy_balance`), unconditional step uniqueness for arbitrary
   `h ≥ᵣ 0` (`itohAbe_midpoint_step_unique`), constructive Banach-Picard `realLim` implicit
   step solver (`solveItohAbeMidpointStep_picard`, `solveItohAbeMidpointStep_picard_spec`),
   and general non-quadratic charge-controlled Itoh-Abe secant discrete-gradient networks
   (`NonlinearCapMnaNetwork`, `trueItohAbe_nonlinearCap_step_energy_balance`, quartic varactor
   secant witness `quarticVaractorNet` and midpoint energy-violation witness
   `quarticVaractor_midpoint_violates_secant_energy`).
4. Global `O(h^2)` (`h^4` squared capacitive energy and unweighted nodal `l^2` error)
   convergence across three dissipation regimes—per-node shunt-coercive
   (`itohAbe_midpoint_converges_to_continuumMna`), unconditional zero-leakage `g_min = 0`
   via finite Cauchy-Schwarz and root-energy telescoping
   (`itohAbe_midpoint_converges_unconditional_zero_leak`), and floating-interior
   graph-Poincaré coercivity (`itohAbe_midpoint_converges_of_graphCoercive`)—with zero
   Gronwall exponential blowup in branch Lipschitz slope.
5. End-to-end constructive `C^3 ⟹ O(h^2)` Peano-kernel / FTC Taylor consistency bridge
   (`cmo_c2_midpoint_avg_error_ftc`, `cmo_c3_midpoint_deriv_error_ftc`,
   `itohAbe_midpoint_converges_of_c3_continuumMna`,
   `itohAbe_midpoint_converges_unconditional_of_c3`), constructive multi-step Banach-Picard
   grid integrator and `C^3 ⟹ O(h^2)` convergence (`solveItohAbeMidpointGrid_picard`,
   `picardMidpointGrid_converges_unconditional_of_c3`,
   `picardMidpointGrid_converges_of_c3_continuumMna`), nonlinear cubic-branch `realExp`
   witness (`twoNodeCubicExpGyrator_isContinuumMnaSolutionAuto`), autonomous damped-spiral
   witness (`twoNodeAutonomousSpiral_converges_order2`), and nonlinear Josephson-shunted
   transcendental Kepler-midpoint Picard `O(h^2)` witness
   (`realSin_abs_sub_le`, `twoNodeJosephsonPicard_converges_order2`).
-/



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
      _root_.AxiomaticCircuits.cdi_rat_le_trans (invSucc_nonneg hx.idx) (hx.bound n hn)
    have h1 := ord_add_le_add_right (invSucc_nonneg k) (x.seq n)
    rw [zero_add, add_comm] at h1
    exact _root_.AxiomaticCircuits.cdi_rat_le_trans h0 h1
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
    (realAdd_le_add _root_.AxiomaticCircuits.shared_754_realZero_le_one _root_.AxiomaticCircuits.shared_754_realZero_le_one)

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
      realEquiv_trans (_root_.AxiomaticCircuits.shared_909_bud_realRight_distrib_sub y realOne (realSub y realOne))
        (realSub_congr (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub y y realOne) (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub realOne y realOne))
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


private theorem cmo_self_le_abs (x : CauchyReal) : x ≤ᵣ realAbs x := by
  intro k
  refine ⟨0, fun n _ => ?_⟩
  have h0 : x.seq n ≤ (realAbs x).seq n := le_ratAbs_self (x.seq n)
  have h1 : (realAbs x).seq n ≤ (realAbs x).seq n + invSucc k := by
    have hAdd := ord_add_le_add_right (invSucc_nonneg k) ((realAbs x).seq n)
    rw [zero_add, add_comm] at hAdd
    exact hAdd
  exact _root_.AxiomaticCircuits.cdi_rat_le_trans h0 h1


private theorem cmo_diff_sq_factor (a b : CauchyReal) :
    realSub (realMul a a) (realMul b b) ≈ᵣ
      realMul (realAdd a b) (realSub a b) := by
  have hR : realMul (realAdd a b) (realSub a b) ≈ᵣ
      realSub (realAdd (realMul a a) (realMul b a))
        (realAdd (realMul a b) (realMul b b)) :=
    realEquiv_trans (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (realAdd a b) a b)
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
    _root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv (realMul_comm b a)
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
          (realEquiv_symm (_root_.AxiomaticCircuits.shared_500_cc_realOfNat_add n 1))
          (realAdd_congr (realEquiv_refl _) (realEquiv_symm _root_.AxiomaticCircuits.shared_18_cc_one_eq_realOfNat_one))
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
          _root_.AxiomaticCircuits.shared_909_bud_realRight_distrib_sub (mnaNodeIndicator (G.src e) i) (mnaNodeIndicator (G.dst e) i) (v i)))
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
          (realAdd_le_add (realLe_refl _) (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg 1))
      exact realLe_trans h1
        (realLe_congr (realEquiv_refl _) (_root_.AxiomaticCircuits.shared_500_cc_realOfNat_add _ 1) h2)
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
    (cmoFinSum_congr V (fun k => realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (A i k) (u k) (w k))))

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
    (cmoFinSum_congr E (fun e => realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (mnaIncEntry G i e) (j1 e) (j2 e))))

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
            (realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (net.nodalLeak i) (u i) (w i)))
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
          (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (net.cap i) (dv i s) (dw i s))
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
    fun i t ht0 ht1 => _root_.AxiomaticCircuits.shared_947_cc_abs_sub_bound (hv.boundState i t ht0 ht1) (hw.boundState i t ht0 ht1)
  have hSubBdd : ∀ (i : Fin V) (t : CauchyReal),
      t0 ≤ᵣ t → t ≤ᵣ t1 → realAbs (dd i t) ≤ᵣ realOfNat (Bdv + Bdw) :=
    fun i t ht0 ht1 => _root_.AxiomaticCircuits.shared_947_cc_abs_sub_bound (hv.boundDeriv i t ht0 ht1) (hw.boundDeriv i t ht0 ht1)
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
    have hd0 : d k t0 ≈ᵣ realZero := _root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv (hInit k)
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
  exact _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv (_root_.AxiomaticCircuits.realSq_eq_zero_imp hSqEq0)

/-! ## Section 3: Unconditional Itoh-Abe / Implicit-Midpoint Step Energy Dissipation -/

/-- One constant-capacitance implicit-midpoint step advancing `uPrev` to `uNext`
    across arbitrary non-negative time step `h` (the quadratic capacitive energy
    specialization `E_i(v_i) = (1/2) C_i v_i^2` where the Itoh-Abe secant discrete
    gradient coincides with the arithmetic midpoint `(uNext + uPrev) / 2`; general
    non-quadratic charge-controlled Itoh-Abe discrete-gradient steps are formalized
    in `NonlinearCapMnaNetwork` and `IsTrueItohAbeDiscreteGradStep` in Section 7). -/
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
        (realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (net.cap i) _ _))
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
            (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (uMid i) (srcMid i) (mnaPassiveCurrent net uMid i)))))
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
          (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (net.cap i) _ _)
          (realEquiv_trans
            (realSub_congr (hDStep.stepKcl i) (hRun.exactConsistency n hn i))
            (realEquiv_trans
              (realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub h _ _))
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
            (realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (net.cap i) _ _))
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
          (realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub cmoTwo _ _))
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
      have hi0 : err 0 i ≈ᵣ realZero := _root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv (hRun.initMatch i)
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
      (realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg V)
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
  capLowerNonneg := _root_.AxiomaticCircuits.shared_754_realZero_le_one
  capBoundedBelow := fun _ => realLe_refl realOne
  gyratorSkew := twoNodeSkewMat_isSkew
  branchCongr := fun _ _ _ h => h
  branchMonotone := fun _ u w => realSq_nonneg (realSub u w)
  nodalLeakNonneg := fun _ => _root_.AxiomaticCircuits.shared_754_realZero_le_one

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
    { intervalOrd := _root_.AxiomaticCircuits.shared_754_realZero_le_one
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
    { stepNonneg := _root_.AxiomaticCircuits.shared_754_realZero_le_one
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
    { stepNonneg := _root_.AxiomaticCircuits.shared_754_realZero_le_one
      truncNonneg := realLe_refl realZero
      horizonBound :=
        realLe_of_equiv
          (realEquiv_trans
            (realMul_congr (realEquiv_symm _root_.AxiomaticCircuits.shared_18_cc_one_eq_realOfNat_one) (realEquiv_refl realOne))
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


/-! ## Section 6: Bound-Free Continuum Uniqueness, Unconditional Step Uniqueness & Picard `realLim` Solver -/

/-- Sequence-level `smc_CommRingCore FieldLeanRat` whose `sub a b := a + -b` matches
    `(realSub x y).seq n` definitionally for reflective polynomial proofs via `AlgebraStd`. -/
private def cmoRatSeqRing : smc_CommRingCore FieldLeanRat :=
  { OrderedField.toCommRingCore FieldLeanRat with
    sub := fun a b => a + -b
    sub_def := fun _ _ => rfl }

private def cmoPZero : AlgebraStd.PolyExpr := .constZ .zero
private def cmoPOne : AlgebraStd.PolyExpr := .pow (.var 0) 0
private def cmoPTwo : AlgebraStd.PolyExpr := .add cmoPOne cmoPOne
private def cmoPFour : AlgebraStd.PolyExpr := .add cmoPTwo cmoPTwo
private def cmoPVar (k : Nat) : AlgebraStd.PolyExpr := .var k

private theorem cmo_poly_seq_eq (env : Nat → FieldLeanRat)
    (p q : AlgebraStd.PolyExpr)
    (h : AlgebraStd.normalizePoly p = AlgebraStd.normalizePoly q) :
    AlgebraStd.evalPolyExpr cmoRatSeqRing env p =
      AlgebraStd.evalPolyExpr cmoRatSeqRing env q :=
  AlgebraStd.poly_eq_of_norm_eq cmoRatSeqRing env p q h


private theorem cmo_realLe_of_seq_le {x y : CauchyReal}
    (h : ∀ n : Nat, x.seq n ≤ y.seq n) : x ≤ᵣ y := fun k =>
  ⟨0, fun n _ => by
    have h1 := ord_add_le_add_right (invSucc_nonneg k) (y.seq n)
    rw [zero_add, add_comm] at h1
    exact _root_.AxiomaticCircuits.cdi_rat_le_trans (h n) h1⟩





private theorem cmo_bounds_of_abs_le {x M : CauchyReal}
    (h : realAbs x ≤ᵣ M) : x ≤ᵣ M ∧ realNeg x ≤ᵣ M :=
  ⟨realLe_trans (cmo_self_le_abs x) h,
   realLe_trans (cmo_self_le_abs (realNeg x))
     (realLe_congr (realEquiv_symm (realAbs_neg x)) (realEquiv_refl M) h)⟩


private theorem cmo_neg_sub (x y : CauchyReal) :
    realNeg (realSub x y) ≈ᵣ realSub y x :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
    cmo_poly_seq_eq (fun k => match k with | 0 => x.seq n | _ => y.seq n)
      (.neg (.sub (cmoPVar 0) (cmoPVar 1)))
      (.sub (cmoPVar 1) (cmoPVar 0)) rfl)




private theorem cmo_nat_le_total_add :
    ∀ (p q : Nat), (∃ s : Nat, q = p + s) ∨ (∃ s : Nat, p = q + s)
  | 0, q => Or.inl ⟨q, Eq.symm (Nat.zero_add q)⟩
  | p + 1, 0 => Or.inr ⟨p + 1, Eq.symm (Nat.zero_add (p + 1))⟩
  | p + 1, q + 1 =>
      match cmo_nat_le_total_add p q with
      | Or.inl ⟨s, hs⟩ => Or.inl ⟨s, by rw [hs, Nat.succ_add]⟩
      | Or.inr ⟨s, hs⟩ => Or.inr ⟨s, by rw [hs, Nat.succ_add]⟩

private theorem cmo_realOfNat_le_mono {a b : Nat} (h : a ≤ b) :
    realOfNat a ≤ᵣ realOfNat b :=
  (realOfRat_le_iff (ratNatCast a) (ratNatCast b)).mpr (ratNatCast_le_mono h)

private def cmoFinNatMax : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
      natMax (cmoFinNatMax n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩)

private theorem cmo_le_finNatMax :
    ∀ (n : Nat) (f : Fin n → Nat) (k : Fin n), f k ≤ cmoFinNatMax n f
  | 0, _, k => nomatch k
  | n + 1, f, k => by
      by_cases hk : k.val = n
      · have hEq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
        rw [hEq]
        exact le_natMax_right _ _
      · have hkLt : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hk
        have hIH := cmo_le_finNatMax n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hkLt⟩
        have hkEq : (⟨k.val, Nat.lt_succ_of_lt hkLt⟩ : Fin (n + 1)) = k := Fin.ext rfl
        rw [hkEq] at hIH
        exact Nat.le_trans hIH (le_natMax_left _ _)

/-- Bound-free multi-node continuum MNA ODE trajectory predicate on `[t0, t1]`:
    omits manual integer upper bounds `Bv, Bdv` on state and derivative amplitudes. -/
structure IsContinuumMnaSolutionAutoOn {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (src v dv : Fin V → CauchyReal → CauchyReal)
    (t0 t1 : CauchyReal)
    (ω : Fin V → Nat → Nat) : Prop where
  intervalOrd : t0 ≤ᵣ t1
  hasDeriv : ∀ i : Fin V, HasUniformDeriv (v i) (dv i) t0 t1 (ω i)
  kclOde : ∀ (i : Fin V) (t : CauchyReal),
    t0 ≤ᵣ t → t ≤ᵣ t1 →
    realMul (net.cap i) (dv i t) ≈ᵣ
      realSub (src i t) (mnaPassiveCurrent net (fun k => v k t) i)

/-- Automatic compact-interval lifting from `IsContinuumMnaSolutionAutoOn` to
    `IsContinuumMnaSolutionOn` via Bishop–Bridges Proposition 5.4 (`hasUniformDeriv_bounded`). -/
theorem isContinuumMnaSolutionAutoOn_to_bounded {V E : Nat}
    {net : ContinuumMnaNetwork V E}
    {src v dv : Fin V → CauchyReal → CauchyReal}
    {t0 t1 : CauchyReal}
    {ω : Fin V → Nat → Nat}
    (ht_pos : RealPos (realSub t1 t0))
    (hv : IsContinuumMnaSolutionAutoOn net src v dv t0 t1 ω) :
    let bdvFn : Fin V → Nat := fun i => ucBound (dv i) t0 t1 (derivUniformModulus ht_pos (ω i))
    let bvFn : Fin V → Nat := fun i =>
      ucBound (v i) t0 t1 (fun k => natMax (ω i 0) ((bdvFn i + 1) * (k + 1) - 1))
    IsContinuumMnaSolutionOn net src v dv t0 t1 ω
      (cmoFinNatMax V bvFn) (cmoFinNatMax V bdvFn) := by
  intro bdvFn bvFn
  refine
    { intervalOrd := hv.intervalOrd
      hasDeriv := hv.hasDeriv
      boundState := fun i t ht0 ht1 =>
        realLe_trans (hasUniformDeriv_bounded ht_pos (hv.hasDeriv i) ht0 ht1).1
          (cmo_realOfNat_le_mono (cmo_le_finNatMax V bvFn i))
      boundDeriv := fun i t ht0 ht1 =>
        realLe_trans (hasUniformDeriv_bounded ht_pos (hv.hasDeriv i) ht0 ht1).2
          (cmo_realOfNat_le_mono (cmo_le_finNatMax V bdvFn i))
      kclOde := hv.kclOde }

/-- **Bound-Free Continuum MNA Contraction & IVP Uniqueness (`continuumMna_contraction_and_ivp_unique_auto`)**:
    Eliminates manual state and derivative `Nat` bounds `Bv, Bdv, Bw, Bdw` on any non-degenerate
    time horizon `[t0, t1]` (`RealPos (realSub t1 t0)`). -/
theorem continuumMna_contraction_and_ivp_unique_auto {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v dv w dw : Fin V → CauchyReal → CauchyReal}
    {t0 t1 : CauchyReal}
    {ωv ωw : Fin V → Nat → Nat}
    (ht_pos : RealPos (realSub t1 t0))
    (hv : IsContinuumMnaSolutionAutoOn net src v dv t0 t1 ωv)
    (hw : IsContinuumMnaSolutionAutoOn net src w dw t0 t1 ωw) :
    (cmoWeightedEnergy V net.cap (fun i => realSub (v i t1) (w i t1)) ≤ᵣ
      cmoWeightedEnergy V net.cap (fun i => realSub (v i t0) (w i t0))) ∧
    (∀ t : CauchyReal, t0 ≤ᵣ t → t ≤ᵣ t1 →
      cmoWeightedEnergy V net.cap (fun i => realSub (v i t) (w i t)) ≤ᵣ
        cmoWeightedEnergy V net.cap (fun i => realSub (v i t0) (w i t0))) ∧
    (RealPos net.capLower →
      (∀ i : Fin V, v i t0 ≈ᵣ w i t0) →
      ∀ (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 → ∀ i : Fin V, v i t ≈ᵣ w i t) :=
  continuumMna_contraction_and_ivp_unique net
    (isContinuumMnaSolutionAutoOn_to_bounded ht_pos hv)
    (isContinuumMnaSolutionAutoOn_to_bounded ht_pos hw)

/-- **Unconditional Implicit-Midpoint Step Uniqueness (`itohAbe_midpoint_step_unique`)**:
    For ANY non-negative step size `h ≥ᵣ 0` (with zero small-`h` or Lipschitz restriction)
    and strictly positive capacitance floor `RealPos net.capLower`, the nonlinear implicit-midpoint
    stage `(uNext, uMid)` advancing from `uPrev` is constructively unique up to `≈ᵣ`. -/
theorem itohAbe_midpoint_step_unique {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {h : CauchyReal}
    {srcMid uPrev uNext1 uMid1 uNext2 uMid2 : Fin V → CauchyReal}
    (hCapPos : RealPos net.capLower)
    (hStep1 : IsItohAbeMidpointStep net h srcMid uPrev uNext1 uMid1)
    (hStep2 : IsItohAbeMidpointStep net h srcMid uPrev uNext2 uMid2) :
    (∀ i : Fin V, uNext1 i ≈ᵣ uNext2 i) ∧ (∀ i : Fin V, uMid1 i ≈ᵣ uMid2 i) := by
  let dNext : Fin V → CauchyReal := fun i => realSub (uNext1 i) (uNext2 i)
  let dMid : Fin V → CauchyReal := fun i => realSub (uMid1 i) (uMid2 i)
  let dPass : Fin V → CauchyReal :=
    fun i => realSub (mnaPassiveCurrent net uMid1 i) (mnaPassiveCurrent net uMid2 i)
  have hRel : ∀ i : Fin V, dNext i ≈ᵣ realMul cmoTwo (dMid i) := by
    intro i
    have hSubMid : realSub (realAdd (uMid1 i) (uMid1 i)) (realAdd (uMid2 i) (uMid2 i)) ≈ᵣ
        realMul cmoTwo (dMid i) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun k => match k with | 0 => (uMid1 i).seq n | _ => (uMid2 i).seq n)
          (.sub (.add (cmoPVar 0) (cmoPVar 0)) (.add (cmoPVar 1) (cmoPVar 1)))
          (.mul cmoPTwo (.sub (cmoPVar 0) (cmoPVar 1))) rfl)
    have hSubRhs : realSub (realAdd (uNext1 i) (uPrev i)) (realAdd (uNext2 i) (uPrev i)) ≈ᵣ
        dNext i :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with | 0 => (uNext1 i).seq n | 1 => (uNext2 i).seq n | _ => (uPrev i).seq n)
          (.sub (.add (cmoPVar 0) (cmoPVar 2)) (.add (cmoPVar 1) (cmoPVar 2)))
          (.sub (cmoPVar 0) (cmoPVar 1)) rfl)
    exact realEquiv_trans (realEquiv_symm hSubRhs)
      (realEquiv_trans (realSub_congr (realEquiv_symm (hStep1.midpointRel i))
        (realEquiv_symm (hStep2.midpointRel i))) hSubMid)
  have hNodeId : ∀ i : Fin V,
      realMul cmoTwo (realMul (net.cap i) (realMul (dMid i) (dMid i))) ≈ᵣ
        realNeg (realMul h (realMul (dMid i) (dPass i))) := by
    intro i
    have hKclDiff : realMul (net.cap i) (dNext i) ≈ᵣ realNeg (realMul h (dPass i)) := by
      have hL : realSub (realMul (net.cap i) (realSub (uNext1 i) (uPrev i)))
          (realMul (net.cap i) (realSub (uNext2 i) (uPrev i))) ≈ᵣ
          realMul (net.cap i) (dNext i) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => (net.cap i).seq n | 1 => (uNext1 i).seq n
              | 2 => (uNext2 i).seq n | _ => (uPrev i).seq n)
            (.sub (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 3)))
                  (.mul (cmoPVar 0) (.sub (cmoPVar 2) (cmoPVar 3))))
            (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 2))) rfl)
      have hR : realSub (realMul h (realSub (srcMid i) (mnaPassiveCurrent net uMid1 i)))
          (realMul h (realSub (srcMid i) (mnaPassiveCurrent net uMid2 i))) ≈ᵣ
          realNeg (realMul h (dPass i)) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => h.seq n | 1 => (srcMid i).seq n
              | 2 => (mnaPassiveCurrent net uMid1 i).seq n
              | _ => (mnaPassiveCurrent net uMid2 i).seq n)
            (.sub (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 2)))
                  (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 3))))
            (.neg (.mul (cmoPVar 0) (.sub (cmoPVar 2) (cmoPVar 3)))) rfl)
      exact realEquiv_trans (realEquiv_symm hL)
        (realEquiv_trans (realSub_congr (hStep1.stepKcl i) (hStep2.stepKcl i)) hR)
    have h1 : realMul (dMid i) (realMul (net.cap i) (dNext i)) ≈ᵣ
        realMul cmoTwo (realMul (net.cap i) (realMul (dMid i) (dMid i))) :=
      realEquiv_trans
        (realMul_congr (realEquiv_refl (dMid i))
          (realMul_congr (realEquiv_refl (net.cap i)) (hRel i)))
        (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun k => match k with | 0 => (dMid i).seq n | _ => (net.cap i).seq n)
            (.mul (cmoPVar 0) (.mul (cmoPVar 1) (.mul cmoPTwo (cmoPVar 0))))
            (.mul cmoPTwo (.mul (cmoPVar 1) (.mul (cmoPVar 0) (cmoPVar 0)))) rfl))
    have h2 : realMul (dMid i) (realNeg (realMul h (dPass i))) ≈ᵣ
        realNeg (realMul h (realMul (dMid i) (dPass i))) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with | 0 => (dMid i).seq n | 1 => h.seq n | _ => (dPass i).seq n)
          (.mul (cmoPVar 0) (.neg (.mul (cmoPVar 1) (cmoPVar 2))))
          (.neg (.mul (cmoPVar 1) (.mul (cmoPVar 0) (cmoPVar 2)))) rfl)
    exact realEquiv_trans (realEquiv_symm h1)
      (realEquiv_trans (realMul_congr (realEquiv_refl (dMid i)) hKclDiff) h2)
  have hSumId :
      realMul cmoTwo (cmoWeightedEnergy V net.cap dMid) ≈ᵣ
        realNeg (realMul h (cmoDot V dMid dPass)) :=
    realEquiv_trans
      (realEquiv_symm (cmoFinSum_scale V cmoTwo _))
      (realEquiv_trans (cmoFinSum_congr V hNodeId)
        (realEquiv_trans (cmoFinSum_neg V _)
          (realNeg_congr (cmoFinSum_scale V h _))))
  have hLeakNn : realZero ≤ᵣ cmoWeightedEnergy V net.nodalLeak dMid :=
    cmoFinSum_nonneg V (fun i => realMul_nonneg (net.nodalLeakNonneg i) (realSq_nonneg (dMid i)))
  have hDotNn : realZero ≤ᵣ cmoDot V dMid dPass :=
    realLe_trans hLeakNn (mnaPassiveCurrent_monotone_dissipation net uMid1 uMid2)
  have hHDotNn : realZero ≤ᵣ realMul h (cmoDot V dMid dPass) :=
    realMul_nonneg hStep1.stepNonneg hDotNn
  have hEnergyLe0 : realMul cmoTwo (cmoWeightedEnergy V net.cap dMid) ≤ᵣ realZero :=
    realLe_congr
      (realEquiv_trans (realZero_add _) (realEquiv_symm hSumId))
      (realAdd_neg_cancel _)
      (realAdd_le_add hHDotNn (realLe_refl _))
  have hHalfE : cmoWeightedEnergy V net.cap dMid ≤ᵣ realZero :=
    realLe_congr
      (realEquiv_trans
        (realEquiv_symm (realMul_assoc cmoHalf cmoTwo _))
        (realEquiv_trans
          (realMul_congr (realEquiv_trans (realMul_comm cmoHalf cmoTwo) cmoTwo_mul_half) (realEquiv_refl _))
          (realOne_mul _)))
      (realMul_zero_right cmoHalf)
      (realMul_le_mul_of_nonneg_left cmoHalf_nonneg hEnergyLe0)
  have hMidEq : ∀ i : Fin V, uMid1 i ≈ᵣ uMid2 i := by
    intro i
    have hTermNn : ∀ k : Fin V,
        realZero ≤ᵣ realMul (net.cap k) (realMul (dMid k) (dMid k)) :=
      fun k => realMul_nonneg (realLe_trans net.capLowerNonneg (net.capBoundedBelow k))
        (realSq_nonneg (dMid k))
    have hSingle : realMul net.capLower (realMul (dMid i) (dMid i)) ≤ᵣ realZero :=
      realLe_trans
        (realLe_trans
          (realMul_le_mul_of_nonneg_right (realSq_nonneg (dMid i)) (net.capBoundedBelow i))
          (cmoFinSum_single_le V i hTermNn))
        hHalfE
    have hInvNn : realZero ≤ᵣ realInvPos net.capLower hCapPos :=
      (cmo_pos_and_invPos_nonneg hCapPos).2
    have hSqLe0 : realMul (dMid i) (dMid i) ≤ᵣ realZero :=
      realLe_congr
        (realEquiv_trans
          (realEquiv_symm (realMul_assoc _ net.capLower _))
          (realEquiv_trans
            (realMul_congr
              (realEquiv_trans (realMul_comm _ net.capLower) (realMul_invPos_cancel net.capLower hCapPos))
              (realEquiv_refl _))
            (realOne_mul _)))
        (realMul_zero_right _)
        (realMul_le_mul_of_nonneg_left hInvNn hSingle)
    have hSqEq0 : realMul (dMid i) (dMid i) ≈ᵣ realZero :=
      realLe_antisymm hSqLe0 (realSq_nonneg (dMid i))
    exact _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv (_root_.AxiomaticCircuits.realSq_eq_zero_imp hSqEq0)
  have hNextEq : ∀ i : Fin V, uNext1 i ≈ᵣ uNext2 i := by
    intro i
    have hd0 : dMid i ≈ᵣ realZero := _root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv (hMidEq i)
    have hdn0 : dNext i ≈ᵣ realZero :=
      realEquiv_trans (hRel i)
        (realEquiv_trans (realMul_congr (realEquiv_refl cmoTwo) hd0) (realMul_zero_right cmoTwo))
    exact _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv hdn0
  exact ⟨hNextEq, hMidEq⟩

/-- `l^∞`-Lipschitz continuity specification for `mnaPassiveCurrent net` with constant `lipF ≥ᵣ 0`. -/
structure IsPassiveCurrentLInfLipschitz {V E : Nat}
    (net : ContinuumMnaNetwork V E) (lipF : CauchyReal) : Prop where
  lipNonneg : realZero ≤ᵣ lipF
  lipBound : ∀ (u w : Fin V → CauchyReal) (d : CauchyReal),
    realZero ≤ᵣ d →
    (∀ j : Fin V, realAbs (realSub (u j) (w j)) ≤ᵣ d) →
    ∀ i : Fin V,
      realAbs (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)) ≤ᵣ
        realMul lipF d

def cmoSafeCap {V E : Nat} (net : ContinuumMnaNetwork V E) (i : Fin V) : CauchyReal :=
  ccRealMax net.capLower (net.cap i)

def cmoSafeCapPos {V E : Nat} (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower) (i : Fin V) : RealPos (cmoSafeCap net i) :=
  ⟨hCapPos.idx, hCapPos.start, fun n hn =>
    _root_.AxiomaticCircuits.cdi_rat_le_trans (hCapPos.bound n hn) (le_ratMax_left _ _)⟩

private theorem cmoSafeCap_eq_cap {V E : Nat} (net : ContinuumMnaNetwork V E) (i : Fin V) :
    cmoSafeCap net i ≈ᵣ net.cap i :=
  _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right (net.capBoundedBelow i)

/-- Implicit-midpoint Picard fixed-point operator `T(u)_i = uPrev_i + (h / (2 C_i)) (srcMid_i - F_i(u))`. -/
def picardStepMap {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    (h : CauchyReal)
    (srcMid uPrev u : Fin V → CauchyReal)
    (i : Fin V) : CauchyReal :=
  realAdd (uPrev i)
    (realMul cmoHalf
      (realMul (realInvPos (cmoSafeCap net i) (cmoSafeCapPos net hCapPos i))
        (realMul h (realSub (srcMid i) (mnaPassiveCurrent net u i)))))

private theorem picardStepMap_contraction {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal}
    (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hStepCond : realMul h lipF ≤ᵣ net.capLower)
    (srcMid uPrev u w : Fin V → CauchyReal)
    {d : CauchyReal} (hd : realZero ≤ᵣ d)
    (huw : ∀ j : Fin V, realAbs (realSub (u j) (w j)) ≤ᵣ d) :
    ∀ i : Fin V,
      realAbs (realSub (picardStepMap net hCapPos h srcMid uPrev u i)
        (picardStepMap net hCapPos h srcMid uPrev w i)) ≤ᵣ
      realMul cmoHalf d := by
  intro i
  let ci := cmoSafeCap net i
  let ciPos := cmoSafeCapPos net hCapPos i
  let ciInv := realInvPos ci ciPos
  have hciInvNn : realZero ≤ᵣ ciInv := (cmo_pos_and_invPos_nonneg ciPos).2
  have hCoeffNn : realZero ≤ᵣ realMul cmoHalf ciInv := realMul_nonneg cmoHalf_nonneg hciInvNn
  have hDiffId :
      realSub (picardStepMap net hCapPos h srcMid uPrev u i)
        (picardStepMap net hCapPos h srcMid uPrev w i) ≈ᵣ
      realMul (realMul cmoHalf ciInv)
        (realMul h (realSub (mnaPassiveCurrent net w i) (mnaPassiveCurrent net u i))) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq
        (fun k => match k with
          | 0 => (uPrev i).seq n | 1 => cmoHalf.seq n | 2 => ciInv.seq n
          | 3 => h.seq n | 4 => (srcMid i).seq n
          | 5 => (mnaPassiveCurrent net u i).seq n
          | _ => (mnaPassiveCurrent net w i).seq n)
        (.sub
          (.add (cmoPVar 0) (.mul (cmoPVar 1) (.mul (cmoPVar 2) (.mul (cmoPVar 3) (.sub (cmoPVar 4) (cmoPVar 5))))))
          (.add (cmoPVar 0) (.mul (cmoPVar 1) (.mul (cmoPVar 2) (.mul (cmoPVar 3) (.sub (cmoPVar 4) (cmoPVar 6)))))))
        (.mul (.mul (cmoPVar 1) (cmoPVar 2)) (.mul (cmoPVar 3) (.sub (cmoPVar 6) (cmoPVar 5)))) rfl)
  have hAbsCoeff : realAbs (realMul (realMul cmoHalf ciInv) h) ≈ᵣ
      realMul (realMul cmoHalf ciInv) h :=
    realAbs_of_nonneg (realMul_nonneg hCoeffNn hh)
  have hAbsId :
      realAbs (realSub (picardStepMap net hCapPos h srcMid uPrev u i)
        (picardStepMap net hCapPos h srcMid uPrev w i)) ≈ᵣ
      realMul (realMul (realMul cmoHalf ciInv) h)
        (realAbs (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))) :=
    realEquiv_trans (realAbs_congr hDiffId)
      (realEquiv_trans
        (realAbs_congr (realEquiv_symm (realMul_assoc (realMul cmoHalf ciInv) h _)))
        (realEquiv_trans (_root_.AxiomaticCircuits.realAbs_mul _ _)
          (realMul_congr hAbsCoeff (_root_.AxiomaticCircuits.realAbs_sub_comm _ _))))
  have hFLe : realAbs (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)) ≤ᵣ
      realMul lipF d := hLip.lipBound u w d hd huw i
  have h1 :
      realMul (realMul (realMul cmoHalf ciInv) h)
        (realAbs (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))) ≤ᵣ
      realMul (realMul (realMul cmoHalf ciInv) h) (realMul lipF d) :=
    realMul_le_mul_of_nonneg_left (realMul_nonneg hCoeffNn hh) hFLe
  have hhl_ci : realMul h lipF ≤ᵣ ci :=
    realLe_trans hStepCond (cc_le_realMax_left net.capLower (net.cap i))
  have h2 :
      realMul (realMul cmoHalf ciInv) (realMul (realMul h lipF) d) ≤ᵣ
      realMul (realMul cmoHalf ciInv) (realMul ci d) :=
    realMul_le_mul_of_nonneg_left hCoeffNn
      (realMul_le_mul_of_nonneg_right hd hhl_ci)
  have hAssocL :
      realMul (realMul (realMul cmoHalf ciInv) h) (realMul lipF d) ≈ᵣ
      realMul (realMul cmoHalf ciInv) (realMul (realMul h lipF) d) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq
        (fun k => match k with
          | 0 => cmoHalf.seq n | 1 => ciInv.seq n | 2 => h.seq n
          | 3 => lipF.seq n | _ => d.seq n)
        (.mul (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (cmoPVar 2)) (.mul (cmoPVar 3) (cmoPVar 4)))
        (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (.mul (cmoPVar 2) (cmoPVar 3)) (cmoPVar 4))) rfl)
  have hCancelCi :
      realMul (realMul cmoHalf ciInv) (realMul ci d) ≈ᵣ realMul cmoHalf d :=
    realEquiv_trans
      (@_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq
        (realMul (realMul cmoHalf ciInv) (realMul ci d))
        (realMul cmoHalf (realMul (realMul ci ciInv) d)) (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => cmoHalf.seq n | 1 => ciInv.seq n | 2 => ci.seq n | _ => d.seq n)
          (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 2) (cmoPVar 3)))
          (.mul (cmoPVar 0) (.mul (.mul (cmoPVar 2) (cmoPVar 1)) (cmoPVar 3))) rfl))
      (realMul_congr (realEquiv_refl cmoHalf)
        (realEquiv_trans
          (realMul_congr (realMul_invPos_cancel ci ciPos) (realEquiv_refl d))
          (realOne_mul d)))
  exact realLe_trans (realLe_of_equiv hAbsId)
    (realLe_trans h1
      (realLe_congr (realEquiv_symm hAssocL) hCancelCi h2))

private def cmoHalfPow : Nat → CauchyReal
  | 0 => realOne
  | m + 1 => realMul cmoHalf (cmoHalfPow m)

private theorem cmoHalfPow_nonneg : ∀ m : Nat, realZero ≤ᵣ cmoHalfPow m
  | 0 => _root_.AxiomaticCircuits.shared_754_realZero_le_one
  | m + 1 => realMul_nonneg cmoHalf_nonneg (cmoHalfPow_nonneg m)

private theorem cmoHalfPow_le_invSucc : ∀ m : Nat, cmoHalfPow m ≤ᵣ realOfRat (invSucc m)
  | 0 =>
      realLe_of_equiv (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by change (1 : FieldLeanRat) = invSucc 0; decide))
  | m + 1 => by
      have hIH := realMul_le_mul_of_nonneg_left cmoHalf_nonneg (cmoHalfPow_le_invSucc m)
      have hDouble :
          realAdd (realOfRat (invSucc (2 * m + 1))) (realOfRat (invSucc (2 * m + 1))) ≈ᵣ
            realOfRat (invSucc m) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => invSucc_add_invSucc_eq m)
      have hHalfInv :
          realMul cmoHalf (realOfRat (invSucc m)) ≈ᵣ realOfRat (invSucc (2 * m + 1)) :=
        realEquiv_trans
          (realMul_congr (realEquiv_refl cmoHalf) (realEquiv_symm hDouble))
          (cmo_half_mul_double (realOfRat (invSucc (2 * m + 1))))
      have hmLe : m + 1 ≤ 2 * m + 1 := by
        rw [Nat.two_mul]
        have h1 : m + 1 ≤ (m + 1) + m := Nat.le_add_right (m + 1) m
        rw [Nat.add_assoc m 1 m, Nat.add_comm 1 m, ← Nat.add_assoc m m 1] at h1
        exact h1
      have hInvLe : realOfRat (invSucc (2 * m + 1)) ≤ᵣ realOfRat (invSucc (m + 1)) :=
        (realOfRat_le_iff _ _).mpr (invSucc_le_invSucc hmLe)
      exact realLe_trans (realLe_congr (realEquiv_refl _) hHalfInv hIH) hInvLe

/-- Picard fixed-point iteration `u^{(0)} = uPrev`, `u^{(m+1)} = T(u^{(m)})`. -/
def picardIter {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    (h : CauchyReal)
    (srcMid uPrev : Fin V → CauchyReal) : Nat → Fin V → CauchyReal
  | 0 => uPrev
  | m + 1 => picardStepMap net hCapPos h srcMid uPrev (picardIter net hCapPos h srcMid uPrev m)

private def picardInitDispBound {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    (h : CauchyReal)
    (srcMid uPrev : Fin V → CauchyReal) : Nat :=
  cmoFinNatMax V (fun i =>
    realBound (realSub (picardStepMap net hCapPos h srcMid uPrev uPrev i) (uPrev i)))

private theorem picardIter_step_diff {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal}
    (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hStepCond : realMul h lipF ≤ᵣ net.capLower)
    (srcMid uPrev : Fin V → CauchyReal) :
    ∀ (m : Nat) (i : Fin V),
      realAbs (realSub (picardIter net hCapPos h srcMid uPrev (m + 1) i)
        (picardIter net hCapPos h srcMid uPrev m i)) ≤ᵣ
      realMul (cmoHalfPow m) (realOfNat (picardInitDispBound net hCapPos h srcMid uPrev))
  | 0, i => by
      let D0 := picardInitDispBound net hCapPos h srcMid uPrev
      have h1 : realAbs (realSub (picardStepMap net hCapPos h srcMid uPrev uPrev i) (uPrev i)) ≤ᵣ
          realOfNat D0 :=
        realLe_trans
          (realAbs_le_realBound _)
          (cmo_realOfNat_le_mono
            (cmo_le_finNatMax V
              (fun j => realBound (realSub (picardStepMap net hCapPos h srcMid uPrev uPrev j) (uPrev j)))
              i))
      exact realLe_congr (realEquiv_refl _) (realEquiv_symm (realOne_mul (realOfNat D0))) h1
  | m + 1, i => by
      let D0 := picardInitDispBound net hCapPos h srcMid uPrev
      have hIH := fun j => picardIter_step_diff net hCapPos hh hLip hStepCond srcMid uPrev m j
      have hdNn : realZero ≤ᵣ realMul (cmoHalfPow m) (realOfNat D0) :=
        realMul_nonneg (cmoHalfPow_nonneg m) (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg D0)
      have hStep := picardStepMap_contraction net hCapPos hh hLip hStepCond srcMid uPrev
        (picardIter net hCapPos h srcMid uPrev (m + 1))
        (picardIter net hCapPos h srcMid uPrev m)
        hdNn hIH i
      exact realLe_congr (realEquiv_refl _)
        (realEquiv_symm (realMul_assoc cmoHalf (cmoHalfPow m) (realOfNat D0)))
        hStep

private theorem picardIter_telescope_diff {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal}
    (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hStepCond : realMul h lipF ≤ᵣ net.capLower)
    (srcMid uPrev : Fin V → CauchyReal)
    (p : Nat) :
    ∀ (s : Nat) (i : Fin V),
      realAbs (realSub (picardIter net hCapPos h srcMid uPrev (p + s) i)
        (picardIter net hCapPos h srcMid uPrev p i)) ≤ᵣ
      realMul
        (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s))))
        (realOfNat (picardInitDispBound net hCapPos h srcMid uPrev))
  | 0, i => by
      let D0 := picardInitDispBound net hCapPos h srcMid uPrev
      have hL : realAbs (realSub (picardIter net hCapPos h srcMid uPrev p i)
          (picardIter net hCapPos h srcMid uPrev p i)) ≈ᵣ realZero :=
        realEquiv_trans
          (realAbs_congr (realSub_self (picardIter net hCapPos h srcMid uPrev p i)))
          (realAbs_of_nonneg (realLe_refl realZero))
      have hR : realZero ≈ᵣ
          realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow p)))
            (realOfNat D0) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => (realMul cmoTwo (cmoHalfPow p)).seq n | _ => (realOfNat D0).seq n)
            cmoPZero
            (.mul (.sub (cmoPVar 0) (cmoPVar 0)) (cmoPVar 1)) rfl)
      exact realLe_of_equiv (realEquiv_trans hL hR)
  | s + 1, i => by
      let D0 := picardInitDispBound net hCapPos h srcMid uPrev
      have hTri := _root_.AxiomaticCircuits.realAbs_sub_le
        (picardIter net hCapPos h srcMid uPrev (p + (s + 1)) i)
        (picardIter net hCapPos h srcMid uPrev (p + s) i)
        (picardIter net hCapPos h srcMid uPrev p i)
      have hIH := picardIter_telescope_diff net hCapPos hh hLip hStepCond srcMid uPrev p s i
      have hNext := picardIter_step_diff net hCapPos hh hLip hStepCond srcMid uPrev (p + s) i
      let X := realMul cmoTwo (cmoHalfPow (p + (s + 1)))
      let Y := cmoHalfPow (p + s)
      let B := realMul cmoTwo (cmoHalfPow p)
      let D := realOfNat D0
      have hTwoNext : X ≈ᵣ Y := by
        show realMul cmoTwo (cmoHalfPow (p + (s + 1))) ≈ᵣ cmoHalfPow (p + s)
        rw [Nat.add_succ p s]
        exact realEquiv_trans
          (realEquiv_symm (realMul_assoc cmoTwo cmoHalf (cmoHalfPow (p + s))))
          (realEquiv_trans
            (realMul_congr cmoTwo_mul_half (realEquiv_refl _))
            (realOne_mul _))
      have hTwoY : realMul cmoTwo Y ≈ᵣ realAdd X X :=
        realEquiv_trans
          (realEquiv_symm (cmo_double_as_two_prod Y))
          (realAdd_congr (realEquiv_symm hTwoNext) (realEquiv_symm hTwoNext))
      have hAlg1 :
          realAdd (realMul Y D) (realMul (realSub B (realMul cmoTwo Y)) D) ≈ᵣ
          realAdd (realMul X D) (realMul (realSub B (realAdd X X)) D) :=
        realAdd_congr
          (realMul_congr (realEquiv_symm hTwoNext) (realEquiv_refl D))
          (realMul_congr (realSub_congr (realEquiv_refl B) hTwoY) (realEquiv_refl D))
      have hAlg2 :
          realAdd (realMul X D) (realMul (realSub B (realAdd X X)) D) ≈ᵣ
          realMul (realSub B X) D :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun k => match k with | 0 => X.seq n | 1 => B.seq n | _ => D.seq n)
            (.add (.mul (cmoPVar 0) (cmoPVar 2))
                  (.mul (.sub (cmoPVar 1) (.add (cmoPVar 0) (cmoPVar 0))) (cmoPVar 2)))
            (.mul (.sub (cmoPVar 1) (cmoPVar 0)) (cmoPVar 2)) rfl)
      exact realLe_trans hTri
        (realLe_congr (realEquiv_refl _) (realEquiv_trans hAlg1 hAlg2) (realAdd_le_add hNext hIH))

private def picardCauchyModulus {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    (h : CauchyReal)
    (srcMid uPrev : Fin V → CauchyReal) (k : Nat) : Nat :=
  let D0 := picardInitDispBound net hCapPos h srcMid uPrev
  ((D0 + D0) + 1) * (k + 1) - 1

private theorem picardIter_isCauchy {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal}
    (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hStepCond : realMul h lipF ≤ᵣ net.capLower)
    (srcMid uPrev : Fin V → CauchyReal)
    (i : Fin V) :
    RealCauchySeq
      (fun m => picardIter net hCapPos h srcMid uPrev m i)
      (picardCauchyModulus net hCapPos h srcMid uPrev) := by
  let D0 := picardInitDispBound net hCapPos h srcMid uPrev
  let M := picardCauchyModulus net hCapPos h srcMid uPrev
  have hTail : ∀ (k p s : Nat), M k ≤ p →
      realAbs (realSub (picardIter net hCapPos h srcMid uPrev (p + s) i)
        (picardIter net hCapPos h srcMid uPrev p i)) ≤ᵣ realOfRat (invSucc k) := by
    intro k p s hp
    have hTel := picardIter_telescope_diff net hCapPos hh hLip hStepCond srcMid uPrev p s i
    have hDropNn : realZero ≤ᵣ realMul (realMul cmoTwo (cmoHalfPow (p + s))) (realOfNat D0) :=
      realMul_nonneg (realMul_nonneg cmoTwo_nonneg (cmoHalfPow_nonneg (p + s)))
        (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg D0)
    have hSubLe :
        realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s))))
          (realOfNat D0) ≤ᵣ
        realMul (realMul cmoTwo (cmoHalfPow p)) (realOfNat D0) := by
      have hId :
          realAdd
            (realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s))))
              (realOfNat D0))
            (realMul (realMul cmoTwo (cmoHalfPow (p + s))) (realOfNat D0)) ≈ᵣ
          realMul (realMul cmoTwo (cmoHalfPow p)) (realOfNat D0) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun r => match r with
              | 0 => (realMul cmoTwo (cmoHalfPow p)).seq n
              | 1 => (realMul cmoTwo (cmoHalfPow (p + s))).seq n
              | _ => (realOfNat D0).seq n)
            (.add (.mul (.sub (cmoPVar 0) (cmoPVar 1)) (cmoPVar 2))
                  (.mul (cmoPVar 1) (cmoPVar 2)))
            (.mul (cmoPVar 0) (cmoPVar 2)) rfl)
      exact realLe_congr (realAdd_zero _) hId (realAdd_le_add (realLe_refl _) hDropNn)
    have hTwoD0 : realMul cmoTwo (realOfNat D0) ≤ᵣ realOfNat ((D0 + D0) + 1) := by
      have hEq : realMul cmoTwo (realOfNat D0) ≈ᵣ realOfNat (D0 + D0) :=
        realEquiv_trans
          (realEquiv_symm (cmo_double_as_two_prod (realOfNat D0)))
          (_root_.AxiomaticCircuits.shared_500_cc_realOfNat_add D0 D0)
      exact realLe_trans (realLe_of_equiv hEq)
        (cmo_realOfNat_le_mono (Nat.le_succ (D0 + D0)))
    have hRearr :
        realMul (realMul cmoTwo (cmoHalfPow p)) (realOfNat D0) ≈ᵣ
        realMul (realMul cmoTwo (realOfNat D0)) (cmoHalfPow p) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun r => match r with
            | 0 => cmoTwo.seq n | 1 => (cmoHalfPow p).seq n | _ => (realOfNat D0).seq n)
          (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (cmoPVar 2))
          (.mul (.mul (cmoPVar 0) (cmoPVar 2)) (cmoPVar 1)) rfl)
    have hPowLe : cmoHalfPow p ≤ᵣ realOfRat (invSucc (M k)) :=
      realLe_trans (cmoHalfPow_le_invSucc p) ((realOfRat_le_iff _ _).mpr (invSucc_le_invSucc hp))
    have hProdLe :
        realMul (realMul cmoTwo (realOfNat D0)) (cmoHalfPow p) ≤ᵣ
        realMul (realOfNat ((D0 + D0) + 1)) (realOfRat (invSucc (M k))) :=
      realLe_trans
        (realMul_le_mul_of_nonneg_right (cmoHalfPow_nonneg p) hTwoD0)
        (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg ((D0 + D0) + 1)) hPowLe)
    exact realLe_trans hTel
      (realLe_trans hSubLe
        (realLe_congr (realEquiv_symm hRearr)
          (cmo_realOfNat_succ_mul_invSucc_cancel (D0 + D0) k) hProdLe))
  intro k p q hp hq
  cases cmo_nat_le_total_add p q with
  | inl hps =>
      obtain ⟨s, rfl⟩ := hps
      have hb := cmo_bounds_of_abs_le (hTail k p s hp)
      exact ⟨realLe_congr (cmo_neg_sub _ _) (realEquiv_refl _) hb.2, hb.1⟩
  | inr hqs =>
      obtain ⟨s, rfl⟩ := hqs
      have hb := cmo_bounds_of_abs_le (hTail k q s hq)
      exact ⟨hb.1, realLe_congr (cmo_neg_sub _ _) (realEquiv_refl _) hb.2⟩

/-- **Constructive Banach–Picard `realLim` Implicit-Midpoint Step Solver**:
    Computes `(uNext, uMid)` directly as a `CauchyReal` limit when `h * lipF ≤ᵣ net.capLower`. -/
def solveItohAbeMidpointStep_picard {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal}
    (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hStepCond : realMul h lipF ≤ᵣ net.capLower)
    (srcMid uPrev : Fin V → CauchyReal) :
    (Fin V → CauchyReal) × (Fin V → CauchyReal) :=
  let uMid : Fin V → CauchyReal := fun i =>
    realLim
      (fun m => picardIter net hCapPos h srcMid uPrev m i)
      (picardCauchyModulus net hCapPos h srcMid uPrev)
      (picardIter_isCauchy net hCapPos hh hLip hStepCond srcMid uPrev i)
  let uNext : Fin V → CauchyReal := fun i =>
    realSub (realAdd (uMid i) (uMid i)) (uPrev i)
  (uNext, uMid)

/-- **Constructive Existence & Uniqueness Specification for `solveItohAbeMidpointStep_picard`**:
    Proves that `solveItohAbeMidpointStep_picard` produces a genuine `IsItohAbeMidpointStep`
    solution `(uNext, uMid)` via `realLim`, and that any `(uNext', uMid')` satisfying
    `IsItohAbeMidpointStep` coincides with it up to `≈ᵣ`. -/
theorem solveItohAbeMidpointStep_picard_spec {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal}
    (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hStepCond : realMul h lipF ≤ᵣ net.capLower)
    (srcMid uPrev : Fin V → CauchyReal) :
    let sol := solveItohAbeMidpointStep_picard net hCapPos hh hLip hStepCond srcMid uPrev
    IsItohAbeMidpointStep net h srcMid uPrev sol.1 sol.2 ∧
    (∀ uNext' uMid' : Fin V → CauchyReal,
      IsItohAbeMidpointStep net h srcMid uPrev uNext' uMid' →
      (∀ i : Fin V, uNext' i ≈ᵣ sol.1 i) ∧ (∀ i : Fin V, uMid' i ≈ᵣ sol.2 i)) := by
  intro sol
  let uMid := sol.2
  let uNext := sol.1
  let M := picardCauchyModulus net hCapPos h srcMid uPrev
  have hAbsFromSub : ∀ {a b eps : CauchyReal},
      realSub a b ≤ᵣ eps → realSub b a ≤ᵣ eps → realAbs (realSub a b) ≤ᵣ eps := by
    intro a b eps hab hba q
    obtain ⟨N1, hN1⟩ := hab q
    obtain ⟨N2, hN2⟩ := (realLe_congr (realEquiv_symm (cmo_neg_sub a b)) (realEquiv_refl eps) hba) q
    refine ⟨natMax N1 N2, fun n hn => ?_⟩
    cases instDecidableLtFieldLeanRat ((realSub a b).seq n) 0 with
    | isTrue hlt =>
        show ratAbs ((realSub a b).seq n) ≤ eps.seq n + invSucc q
        rw [ratAbs_of_neg hlt]
        exact hN2 n (Nat.le_trans (le_natMax_right N1 N2) hn)
    | isFalse hge =>
        show ratAbs ((realSub a b).seq n) ≤ eps.seq n + invSucc q
        unfold ratAbs
        cases instDecidableLtFieldLeanRat ((realSub a b).seq n) 0 with
        | isTrue hlt => exact False.elim (hge hlt)
        | isFalse _ => exact hN1 n (Nat.le_trans (le_natMax_left N1 N2) hn)
  have hFixed : ∀ i : Fin V, uMid i ≈ᵣ picardStepMap net hCapPos h srcMid uPrev uMid i := by
    intro i
    have hAbsZero :
        realAbs (realSub (uMid i) (picardStepMap net hCapPos h srcMid uPrev uMid i)) ≤ᵣ
        realZero := by
      apply cmo_le_zero_of_forall_invSucc
      intro m
      let k := 2 * m + 1
      let p := natMax (M (4 * k + 3)) (4 * k + 3)
      have hp : natMax (M (4 * k + 3)) (4 * k + 3) ≤ p := Nat.le_refl p
      have hp1 : natMax (M (4 * k + 3)) (4 * k + 3) ≤ p + 1 := Nat.le_succ p
      have hConvP : ∀ j : Fin V,
          realAbs (realSub (picardIter net hCapPos h srcMid uPrev p j) (uMid j)) ≤ᵣ
          realOfRat (invSucc k) := fun j =>
        let ht := realLim_tendsto
          (fun r => picardIter net hCapPos h srcMid uPrev r j) M
          (picardIter_isCauchy net hCapPos hh hLip hStepCond srcMid uPrev j) k p hp
        hAbsFromSub ht.1 ht.2
      have hConvP1 :
          realAbs (realSub (uMid i) (picardIter net hCapPos h srcMid uPrev (p + 1) i)) ≤ᵣ
          realOfRat (invSucc k) :=
        let ht := realLim_tendsto
          (fun r => picardIter net hCapPos h srcMid uPrev r i) M
          (picardIter_isCauchy net hCapPos hh hLip hStepCond srcMid uPrev i) k (p + 1) hp1
        hAbsFromSub ht.2 ht.1
      have hMapDiff := picardStepMap_contraction net hCapPos hh hLip hStepCond srcMid uPrev
        (picardIter net hCapPos h srcMid uPrev p) uMid
        (realOfRat_invSucc_nonneg k) hConvP i
      have hMapLe :
          realAbs (realSub (picardIter net hCapPos h srcMid uPrev (p + 1) i)
            (picardStepMap net hCapPos h srcMid uPrev uMid i)) ≤ᵣ
          realOfRat (invSucc k) :=
        realLe_trans hMapDiff
          (realLe_congr (realEquiv_refl _) (realOne_mul _)
            (realMul_le_mul_of_nonneg_right (realOfRat_invSucc_nonneg k) cmo_half_le_one))
      have hTri := _root_.AxiomaticCircuits.realAbs_sub_le
        (uMid i)
        (picardIter net hCapPos h srcMid uPrev (p + 1) i)
        (picardStepMap net hCapPos h srcMid uPrev uMid i)
      have hSumInv :
          realAdd (realOfRat (invSucc k)) (realOfRat (invSucc k)) ≈ᵣ
            realOfRat (invSucc m) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => invSucc_add_invSucc_eq m)
      exact realLe_trans hTri
        (realLe_congr (realEquiv_refl _) hSumInv (realAdd_le_add hConvP1 hMapLe))
    exact _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv (_root_.AxiomaticCircuits.realEquiv_of_realAbs_le_zero hAbsZero)
  have hIsStep : IsItohAbeMidpointStep net h srcMid uPrev uNext uMid := by
    refine
      { stepNonneg := hh
        midpointRel := fun i =>
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq
              (fun k => match k with | 0 => (uMid i).seq n | _ => (uPrev i).seq n)
              (.add (cmoPVar 0) (cmoPVar 0))
              (.add (.sub (.add (cmoPVar 0) (cmoPVar 0)) (cmoPVar 1)) (cmoPVar 1)) rfl)
        stepKcl := fun i => ?_ }
    let ci := cmoSafeCap net i
    let ciPos := cmoSafeCapPos net hCapPos i
    let ciInv := realInvPos ci ciPos
    let rhs := realMul h (realSub (srcMid i) (mnaPassiveCurrent net uMid i))
    have hSubNext :
        realSub (uNext i) (uPrev i) ≈ᵣ realMul cmoTwo (realSub (uMid i) (uPrev i)) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with | 0 => (uMid i).seq n | _ => (uPrev i).seq n)
          (.sub (.sub (.add (cmoPVar 0) (cmoPVar 0)) (cmoPVar 1)) (cmoPVar 1))
          (.mul cmoPTwo (.sub (cmoPVar 0) (cmoPVar 1))) rfl)
    have hSubMid :
        realSub (uMid i) (uPrev i) ≈ᵣ realMul cmoHalf (realMul ciInv rhs) :=
      realEquiv_trans
        (realSub_congr (hFixed i) (realEquiv_refl (uPrev i)))
        (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => (uPrev i).seq n | _ => (realMul cmoHalf (realMul ciInv rhs)).seq n)
            (.sub (.add (cmoPVar 0) (cmoPVar 1)) (cmoPVar 0))
            (cmoPVar 1) rfl))
    have hTwoHalf :
        realMul cmoTwo (realMul cmoHalf (realMul ciInv rhs)) ≈ᵣ realMul ciInv rhs :=
      realEquiv_trans
        (realEquiv_symm (realMul_assoc cmoTwo cmoHalf _))
        (realEquiv_trans (realMul_congr cmoTwo_mul_half (realEquiv_refl _)) (realOne_mul _))
    have hCapCancel :
        realMul (net.cap i) (realMul ciInv rhs) ≈ᵣ rhs :=
      realEquiv_trans
        (realMul_congr (realEquiv_symm (cmoSafeCap_eq_cap net i)) (realEquiv_refl _))
        (realEquiv_trans
          (realEquiv_symm (realMul_assoc ci ciInv rhs))
          (realEquiv_trans
            (realMul_congr (realMul_invPos_cancel ci ciPos) (realEquiv_refl rhs))
            (realOne_mul rhs)))
    exact realEquiv_trans
      (realMul_congr (realEquiv_refl (net.cap i))
        (realEquiv_trans hSubNext
          (realEquiv_trans (realMul_congr (realEquiv_refl cmoTwo) hSubMid) hTwoHalf)))
      hCapCancel
  exact ⟨hIsStep, fun uNext' uMid' hOther =>
    itohAbe_midpoint_step_unique net hCapPos hOther hIsStep⟩

/-- Concrete witness: `twoNodeExpGyratorNet` satisfies `IsPassiveCurrentLInfLipschitz`
    with Lipschitz constant `cmoFour` (`4`). -/
theorem twoNodeExpGyratorNet_isPassiveCurrentLInfLipschitz :
    IsPassiveCurrentLInfLipschitz twoNodeExpGyratorNet cmoFour where
  lipNonneg := cmoFour_nonneg
  lipBound := by
    intro u w d hd huw i
    let d0 := realSub (u cmoFin2Zero) (w cmoFin2Zero)
    let d1 := realSub (u cmoFin2One) (w cmoFin2One)
    cases cmo_fin2_cases i with
    | inl hi0 =>
        rw [hi0]
        have hEq0 :
            realSub (mnaPassiveCurrent twoNodeExpGyratorNet u cmoFin2Zero)
              (mnaPassiveCurrent twoNodeExpGyratorNet w cmoFin2Zero) ≈ᵣ
            realAdd d0 d0 :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq
              (fun k => match k with
                | 0 => (u cmoFin2Zero).seq n | 1 => (u cmoFin2One).seq n
                | 2 => (w cmoFin2Zero).seq n | _ => (w cmoFin2One).seq n)
              (.sub
                (.add (.add (.add cmoPZero (.mul cmoPZero (cmoPVar 0))) (.mul cmoPOne (cmoPVar 1)))
                      (.add (.mul cmoPOne (cmoPVar 0))
                            (.add cmoPZero (.mul (.sub cmoPOne cmoPZero) (.sub (cmoPVar 0) (cmoPVar 1))))))
                (.add (.add (.add cmoPZero (.mul cmoPZero (cmoPVar 2))) (.mul cmoPOne (cmoPVar 3)))
                      (.add (.mul cmoPOne (cmoPVar 2))
                            (.add cmoPZero (.mul (.sub cmoPOne cmoPZero) (.sub (cmoPVar 2) (cmoPVar 3)))))))
              (.add (.sub (cmoPVar 0) (cmoPVar 2)) (.sub (cmoPVar 0) (cmoPVar 2))) rfl)
        have hLe2 : realAbs (realAdd d0 d0) ≤ᵣ realAdd d d :=
          realLe_trans (realAbs_add_le d0 d0) (realAdd_le_add (huw cmoFin2Zero) (huw cmoFin2Zero))
        have h2le4 : realAdd d d ≤ᵣ realMul cmoFour d := by
          have hDiff : realSub (realMul cmoFour d) (realAdd d d) ≈ᵣ realMul cmoTwo d :=
            _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
              cmo_poly_seq_eq (fun _ => d.seq n)
                (.sub (.mul cmoPFour (cmoPVar 0)) (.add (cmoPVar 0) (cmoPVar 0)))
                (.mul cmoPTwo (cmoPVar 0)) rfl)
          exact realLe_of_realSub_nonneg
            (realLe_congr (realEquiv_refl realZero) (realEquiv_symm hDiff)
              (realMul_nonneg cmoTwo_nonneg hd))
        exact realLe_trans (realLe_of_equiv (realAbs_congr hEq0)) (realLe_trans hLe2 h2le4)
    | inr hi1 =>
        rw [hi1]
        have hEq1 :
            realSub (mnaPassiveCurrent twoNodeExpGyratorNet u cmoFin2One)
              (mnaPassiveCurrent twoNodeExpGyratorNet w cmoFin2One) ≈ᵣ
            realAdd (realAdd d1 d1) (realNeg (realAdd d0 d0)) :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq
              (fun k => match k with
                | 0 => (u cmoFin2Zero).seq n | 1 => (u cmoFin2One).seq n
                | 2 => (w cmoFin2Zero).seq n | _ => (w cmoFin2One).seq n)
              (.sub
                (.add (.add (.add cmoPZero (.mul (.neg cmoPOne) (cmoPVar 0))) (.mul cmoPZero (cmoPVar 1)))
                      (.add (.mul cmoPOne (cmoPVar 1))
                            (.add cmoPZero (.mul (.sub cmoPZero cmoPOne) (.sub (cmoPVar 0) (cmoPVar 1))))))
                (.add (.add (.add cmoPZero (.mul (.neg cmoPOne) (cmoPVar 2))) (.mul cmoPZero (cmoPVar 3)))
                      (.add (.mul cmoPOne (cmoPVar 3))
                            (.add cmoPZero (.mul (.sub cmoPZero cmoPOne) (.sub (cmoPVar 2) (cmoPVar 3)))))))
              (.add (.add (.sub (cmoPVar 1) (cmoPVar 3)) (.sub (cmoPVar 1) (cmoPVar 3)))
                    (.neg (.add (.sub (cmoPVar 0) (cmoPVar 2)) (.sub (cmoPVar 0) (cmoPVar 2))))) rfl)
        have hTri1 :
            realAbs (realAdd (realAdd d1 d1) (realNeg (realAdd d0 d0))) ≤ᵣ
            realAdd (realAdd (realAbs d1) (realAbs d1)) (realAdd (realAbs d0) (realAbs d0)) :=
          realLe_trans (realAbs_add_le _ _)
            (realAdd_le_add (realAbs_add_le d1 d1)
              (realLe_trans (realLe_of_equiv (realAbs_neg _)) (realAbs_add_le d0 d0)))
        have h4Eq : realAdd (realAdd d d) (realAdd d d) ≈ᵣ realMul cmoFour d :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq (fun _ => d.seq n)
              (.add (.add (cmoPVar 0) (cmoPVar 0)) (.add (cmoPVar 0) (cmoPVar 0)))
              (.mul cmoPFour (cmoPVar 0)) rfl)
        exact realLe_trans (realLe_of_equiv (realAbs_congr hEq1))
          (realLe_trans hTri1
            (realLe_congr (realEquiv_refl _) h4Eq
              (realAdd_le_add
                (realAdd_le_add (huw cmoFin2One) (huw cmoFin2One))
                (realAdd_le_add (huw cmoFin2Zero) (huw cmoFin2Zero)))))

/-! ## Section 7: True Non-Quadratic Itoh–Abe Secant Discrete-Gradient Network & Varactor Witness -/

/-- Multi-node MNA network equipped with general non-quadratic charge-controlled capacitor
    energies `capEnergy i q` and division-free symmetric Itoh–Abe secant discrete gradients
    `discreteGrad i q0 q1` satisfying `E_i(q_1) - E_i(q_0) ≈ᵣ discreteGrad_i(q_0, q_1) · (q_1 - q_0)`. -/
structure NonlinearCapMnaNetwork (V E : Nat) where
  base : ContinuumMnaNetwork V E
  capEnergy : Fin V → CauchyReal → CauchyReal
  discreteGrad : Fin V → CauchyReal → CauchyReal → CauchyReal
  energyCongr : ∀ (i : Fin V) {q1 q2 : CauchyReal},
    q1 ≈ᵣ q2 → capEnergy i q1 ≈ᵣ capEnergy i q2
  gradCongr : ∀ (i : Fin V) {a1 a2 b1 b2 : CauchyReal},
    a1 ≈ᵣ a2 → b1 ≈ᵣ b2 → discreteGrad i a1 b1 ≈ᵣ discreteGrad i a2 b2
  gradSymm : ∀ (i : Fin V) (q0 q1 : CauchyReal),
    discreteGrad i q0 q1 ≈ᵣ discreteGrad i q1 q0
  secantGradLaw : ∀ (i : Fin V) (q0 q1 : CauchyReal),
    realSub (capEnergy i q1) (capEnergy i q0) ≈ᵣ
      realMul (discreteGrad i q0 q1) (realSub q1 q0)
  energyNonneg : ∀ (i : Fin V) (q : CauchyReal),
    realZero ≤ᵣ capEnergy i q
  energyZero : ∀ (i : Fin V),
    capEnergy i realZero ≈ᵣ realZero

/-- Total non-quadratic stored capacitive charge energy `∑_{i=1}^V E_i(q_i)`. -/
def nonlinearCapTotalEnergy {V E : Nat}
    (nlNet : NonlinearCapMnaNetwork V E) (q : Fin V → CauchyReal) : CauchyReal :=
  cmoFinSum V (fun i => nlNet.capEnergy i (q i))

theorem nonlinearCapTotalEnergy_congr {V E : Nat}
    (nlNet : NonlinearCapMnaNetwork V E) {q1 q2 : Fin V → CauchyReal}
    (hq : ∀ i : Fin V, q1 i ≈ᵣ q2 i) :
    nonlinearCapTotalEnergy nlNet q1 ≈ᵣ nonlinearCapTotalEnergy nlNet q2 :=
  cmoFinSum_congr V (fun i => nlNet.energyCongr i (hq i))

theorem nonlinearCapTotalEnergy_nonneg {V E : Nat}
    (nlNet : NonlinearCapMnaNetwork V E) (q : Fin V → CauchyReal) :
    realZero ≤ᵣ nonlinearCapTotalEnergy nlNet q :=
  cmoFinSum_nonneg V (fun i => nlNet.energyNonneg i (q i))

theorem nonlinearCapTotalEnergy_zero {V E : Nat}
    (nlNet : NonlinearCapMnaNetwork V E) {q : Fin V → CauchyReal}
    (hq : ∀ i : Fin V, q i ≈ᵣ realZero) :
    nonlinearCapTotalEnergy nlNet q ≈ᵣ realZero :=
  realEquiv_trans
    (cmoFinSum_congr V (fun i =>
      realEquiv_trans (nlNet.energyCongr i (hq i)) (nlNet.energyZero i)))
    (cmoFinSum_zero V)

/-- Time-reversal symmetry and Setoid congruence of the Itoh–Abe secant discrete gradient. -/
theorem nonlinearCap_discreteGrad_symm_congr {V E : Nat}
    (nlNet : NonlinearCapMnaNetwork V E) (i : Fin V)
    {q0 q0' q1 q1' : CauchyReal}
    (h0 : q0 ≈ᵣ q0') (h1 : q1 ≈ᵣ q1') :
    nlNet.discreteGrad i q0 q1 ≈ᵣ nlNet.discreteGrad i q1' q0' :=
  realEquiv_trans (nlNet.gradCongr i h0 h1) (nlNet.gradSymm i q0' q1')

/-- True non-quadratic charge-form Itoh–Abe discrete-gradient step advancing nodal charges
    `qPrev` to `qNext` across time step `h ≥ᵣ 0` at secant potential `vBar_i ≈ᵣ discreteGrad_i(qPrev_i, qNext_i)`. -/
structure IsTrueItohAbeDiscreteGradStep {V E : Nat}
    (nlNet : NonlinearCapMnaNetwork V E)
    (h : CauchyReal)
    (srcMid qPrev qNext vBar : Fin V → CauchyReal) : Prop where
  stepNonneg : realZero ≤ᵣ h
  secantPotential : ∀ i : Fin V,
    vBar i ≈ᵣ nlNet.discreteGrad i (qPrev i) (qNext i)
  chargeStepKcl : ∀ i : Fin V,
    realSub (qNext i) (qPrev i) ≈ᵣ
      realMul h (realSub (srcMid i) (mnaPassiveCurrent nlNet.base vBar i))

/-- **True Non-Quadratic Itoh–Abe Discrete-Gradient Energy Balance & Passivity**:
    Establishes exact discrete energy conservation/dissipation
    `E_total(qNext) - E_total(qPrev) ≈ᵣ h (<vBar, srcMid>_V - <vBar, F(vBar)>_V)`,
    unconditional energy non-increase `0 ≤ᵣ E_total(qNext) ≤ᵣ E_total(qPrev)` for
    autonomous passive networks, and exact zero-energy equilibrium preservation. -/
theorem trueItohAbe_nonlinearCap_step_energy_balance {V E : Nat}
    (nlNet : NonlinearCapMnaNetwork V E)
    {h : CauchyReal}
    {srcMid qPrev qNext vBar : Fin V → CauchyReal}
    (hStep : IsTrueItohAbeDiscreteGradStep nlNet h srcMid qPrev qNext vBar) :
    (realSub (nonlinearCapTotalEnergy nlNet qNext) (nonlinearCapTotalEnergy nlNet qPrev) ≈ᵣ
      realMul h (realSub (cmoDot V vBar srcMid) (cmoDot V vBar (mnaPassiveCurrent nlNet.base vBar)))) ∧
    ((∀ e : Fin E, nlNet.base.branchLaw e realZero ≈ᵣ realZero) →
      (∀ i : Fin V, srcMid i ≈ᵣ realZero) →
      realZero ≤ᵣ nonlinearCapTotalEnergy nlNet qNext ∧
      nonlinearCapTotalEnergy nlNet qNext ≤ᵣ nonlinearCapTotalEnergy nlNet qPrev ∧
      ((∀ i : Fin V, qPrev i ≈ᵣ realZero) →
        nonlinearCapTotalEnergy nlNet qNext ≈ᵣ realZero)) := by
  have hNode : ∀ i : Fin V,
      realSub (nlNet.capEnergy i (qNext i)) (nlNet.capEnergy i (qPrev i)) ≈ᵣ
        realMul h (realSub (realMul (vBar i) (srcMid i))
          (realMul (vBar i) (mnaPassiveCurrent nlNet.base vBar i))) := by
    intro i
    have h1 := nlNet.secantGradLaw i (qPrev i) (qNext i)
    have h2 :
        realMul (nlNet.discreteGrad i (qPrev i) (qNext i)) (realSub (qNext i) (qPrev i)) ≈ᵣ
        realMul (vBar i) (realMul h (realSub (srcMid i) (mnaPassiveCurrent nlNet.base vBar i))) :=
      realMul_congr (realEquiv_symm (hStep.secantPotential i)) (hStep.chargeStepKcl i)
    have h3 :
        realMul (vBar i) (realMul h (realSub (srcMid i) (mnaPassiveCurrent nlNet.base vBar i))) ≈ᵣ
        realMul h (realSub (realMul (vBar i) (srcMid i))
          (realMul (vBar i) (mnaPassiveCurrent nlNet.base vBar i))) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => (vBar i).seq n | 1 => h.seq n
            | 2 => (srcMid i).seq n | _ => (mnaPassiveCurrent nlNet.base vBar i).seq n)
          (.mul (cmoPVar 0) (.mul (cmoPVar 1) (.sub (cmoPVar 2) (cmoPVar 3))))
          (.mul (cmoPVar 1) (.sub (.mul (cmoPVar 0) (cmoPVar 2)) (.mul (cmoPVar 0) (cmoPVar 3)))) rfl)
    exact realEquiv_trans h1 (realEquiv_trans h2 h3)
  have hBalance :
      realSub (nonlinearCapTotalEnergy nlNet qNext) (nonlinearCapTotalEnergy nlNet qPrev) ≈ᵣ
        realMul h (realSub (cmoDot V vBar srcMid)
          (cmoDot V vBar (mnaPassiveCurrent nlNet.base vBar))) :=
    realEquiv_trans
      (realEquiv_symm (cmoFinSum_sub V _ _))
      (realEquiv_trans
        (cmoFinSum_congr V hNode)
        (realEquiv_trans (cmoFinSum_scale V h _)
          (realMul_congr (realEquiv_refl h) (cmoFinSum_sub V _ _))))
  refine ⟨hBalance, ?_⟩
  intro hZeroBranch hZeroSrc
  have hSrc0 : cmoDot V vBar srcMid ≈ᵣ realZero :=
    realEquiv_trans
      (cmoFinSum_congr V (fun i =>
        realEquiv_trans (realMul_congr (realEquiv_refl _) (hZeroSrc i)) (realMul_zero_right _)))
      (cmoFinSum_zero V)
  have hPass0 := mnaPassiveCurrent_zero nlNet.base hZeroBranch
  have hMono0 := mnaPassiveCurrent_monotone_dissipation nlNet.base vBar (fun _ => realZero)
  have hDotEq :
      cmoDot V (fun i => realSub (vBar i) realZero)
        (fun i => realSub (mnaPassiveCurrent nlNet.base vBar i)
          (mnaPassiveCurrent nlNet.base (fun _ => realZero) i)) ≈ᵣ
      cmoDot V vBar (mnaPassiveCurrent nlNet.base vBar) :=
    cmoFinSum_congr V (fun i =>
      realMul_congr (realSub_zero (vBar i))
        (realEquiv_trans (realSub_congr (realEquiv_refl _) (hPass0 i)) (realSub_zero _)))
  have hLeakNn :
      realZero ≤ᵣ cmoWeightedEnergy V nlNet.base.nodalLeak (fun i => realSub (vBar i) realZero) :=
    cmoFinSum_nonneg V (fun i =>
      realMul_nonneg (nlNet.base.nodalLeakNonneg i) (realSq_nonneg _))
  have hPassNn : realZero ≤ᵣ cmoDot V vBar (mnaPassiveCurrent nlNet.base vBar) :=
    realLe_congr (realEquiv_refl realZero) hDotEq (realLe_trans hLeakNn hMono0)
  have hProdNn : realZero ≤ᵣ realMul h (cmoDot V vBar (mnaPassiveCurrent nlNet.base vBar)) :=
    realMul_nonneg hStep.stepNonneg hPassNn
  have hDiffNeg :
      realSub (nonlinearCapTotalEnergy nlNet qNext) (nonlinearCapTotalEnergy nlNet qPrev) ≈ᵣ
        realNeg (realMul h (cmoDot V vBar (mnaPassiveCurrent nlNet.base vBar))) :=
    realEquiv_trans hBalance
      (realEquiv_trans
        (realMul_congr (realEquiv_refl h)
          (realEquiv_trans (realSub_congr hSrc0 (realEquiv_refl _)) (realZero_sub _)))
        (realMul_neg_right h _))
  have hSubLe0 :
      realSub (nonlinearCapTotalEnergy nlNet qNext) (nonlinearCapTotalEnergy nlNet qPrev) ≤ᵣ
        realZero :=
    realLe_congr
      (realEquiv_trans (realZero_add _) (realEquiv_symm hDiffNeg))
      (realAdd_neg_cancel _)
      (realAdd_le_add hProdNn (realLe_refl _))
  have hNextLePrev := cmo_le_of_sub_nonpos hSubLe0
  have hNextNn := nonlinearCapTotalEnergy_nonneg nlNet qNext
  refine ⟨hNextNn, hNextLePrev, ?_⟩
  intro hPrev0
  have hPrevEq0 := nonlinearCapTotalEnergy_zero nlNet hPrev0
  exact realLe_antisymm
    (realLe_congr (realEquiv_refl _) hPrevEq0 hNextLePrev)
    hNextNn

/-- Quartic varactor charge energy `E(q) = q^2 + q^4`. -/
def quarticCapEnergy (q : CauchyReal) : CauchyReal :=
  realAdd (realMul q q) (realMul (realMul q q) (realMul q q))

/-- Exact division-free symmetric Itoh–Abe secant gradient `(q_1 + q_0)(1 + q_1^2 + q_0^2)`
    for `quarticCapEnergy`. -/
def quarticDiscreteGrad (q0 q1 : CauchyReal) : CauchyReal :=
  realMul (realAdd q1 q0)
    (realAdd realOne (realAdd (realMul q1 q1) (realMul q0 q0)))

/-- Base 2-node gyrator-RC passive network for `quarticVaractorNet` (`g_0 = 1`, `g_1 = 5`). -/
def quarticVaractorBaseNet : ContinuumMnaNetwork 2 1 where
  graph := twoNodeGyratorGraph
  cap := fun _ => realOne
  capLower := realOne
  gyrator := twoNodeSkewMat
  branchLaw := fun _ u => u
  nodalLeak := fun i => if i.val = 0 then realOne else realOfNat 5
  capLowerNonneg := _root_.AxiomaticCircuits.shared_754_realZero_le_one
  capBoundedBelow := fun _ => realLe_refl realOne
  gyratorSkew := twoNodeSkewMat_isSkew
  branchCongr := fun _ _ _ h => h
  branchMonotone := fun _ u w => realSq_nonneg (realSub u w)
  nodalLeakNonneg := fun i => by
    cases cmo_fin2_cases i with
    | inl hi0 => rw [hi0]; exact _root_.AxiomaticCircuits.shared_754_realZero_le_one
    | inr hi1 => rw [hi1]; exact _root_.AxiomaticCircuits.shared_161_realOfNat_nonneg 5

/-- Concrete constructive witness of `NonlinearCapMnaNetwork 2 1` with non-quadratic quartic
    varactor charge energy `E(q) = q^2 + q^4`. -/
def quarticVaractorNet : NonlinearCapMnaNetwork 2 1 where
  base := quarticVaractorBaseNet
  capEnergy := fun _ q => quarticCapEnergy q
  discreteGrad := fun _ q0 q1 => quarticDiscreteGrad q0 q1
  energyCongr := fun _ {_ _} hq =>
    realAdd_congr (realMul_congr hq hq)
      (realMul_congr (realMul_congr hq hq) (realMul_congr hq hq))
  gradCongr := fun _ {_ _ _ _} ha hb =>
    realMul_congr (realAdd_congr hb ha)
      (realAdd_congr (realEquiv_refl realOne)
        (realAdd_congr (realMul_congr hb hb) (realMul_congr ha ha)))
  gradSymm := fun _ q0 q1 =>
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun k => match k with | 0 => q0.seq n | _ => q1.seq n)
        (.mul (.add (cmoPVar 1) (cmoPVar 0))
              (.add cmoPOne (.add (.mul (cmoPVar 1) (cmoPVar 1)) (.mul (cmoPVar 0) (cmoPVar 0)))))
        (.mul (.add (cmoPVar 0) (cmoPVar 1))
              (.add cmoPOne (.add (.mul (cmoPVar 0) (cmoPVar 0)) (.mul (cmoPVar 1) (cmoPVar 1))))) rfl)
  secantGradLaw := fun _ q0 q1 =>
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun k => match k with | 0 => q0.seq n | _ => q1.seq n)
        (.sub (.add (.mul (cmoPVar 1) (cmoPVar 1))
                    (.mul (.mul (cmoPVar 1) (cmoPVar 1)) (.mul (cmoPVar 1) (cmoPVar 1))))
              (.add (.mul (cmoPVar 0) (cmoPVar 0))
                    (.mul (.mul (cmoPVar 0) (cmoPVar 0)) (.mul (cmoPVar 0) (cmoPVar 0)))))
        (.mul
          (.mul (.add (cmoPVar 1) (cmoPVar 0))
                (.add cmoPOne (.add (.mul (cmoPVar 1) (cmoPVar 1)) (.mul (cmoPVar 0) (cmoPVar 0)))))
          (.sub (cmoPVar 1) (cmoPVar 0))) rfl)
  energyNonneg := fun _ q =>
    realLe_congr (realZero_add realZero) (realEquiv_refl _)
      (realAdd_le_add (realSq_nonneg q) (realSq_nonneg (realMul q q)))
  energyZero := fun _ =>
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
      change (0 : FieldLeanRat) * 0 + (0 * 0) * (0 * 0) = 0; decide)

/-- Non-zero autonomous dissipating step witness on `quarticVaractorNet`:
    from `qPrev = (2, 1)` to `qNext = (1, 1)` across `h = 1/36` (`invSucc 35`) at secant potential
    `vBar = (18, 6)`, stored quartic energy drops strictly from `22` to `4` (`RealPos` gap `18`). -/
theorem quarticVaractor_nonzero_dissipative_step :
    let qPrev : Fin 2 → CauchyReal := fun i => if i.val = 0 then cmoTwo else realOne
    let qNext : Fin 2 → CauchyReal := fun _ => realOne
    let vBar : Fin 2 → CauchyReal := fun i =>
      if i.val = 0 then realOfNat 18 else realOfNat 6
    let h : CauchyReal := realOfRat (invSucc 35)
    IsTrueItohAbeDiscreteGradStep quarticVaractorNet h (fun _ => realZero) qPrev qNext vBar ∧
    Nonempty (RealPos (realSub
      (nonlinearCapTotalEnergy quarticVaractorNet qPrev)
      (nonlinearCapTotalEnergy quarticVaractorNet qNext))) := by
  intro qPrev qNext vBar h
  have hStep : IsTrueItohAbeDiscreteGradStep quarticVaractorNet h
      (fun _ => realZero) qPrev qNext vBar :=
    { stepNonneg := realOfRat_invSucc_nonneg 35
      secantPotential := fun i => by
        cases cmo_fin2_cases i with
        | inl hi0 =>
            rw [hi0]
            exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
              change ratNatCast 18 = (1 + (1 + 1)) * (1 + (1 * 1 + (1 + 1) * (1 + 1)))
              decide)
        | inr hi1 =>
            rw [hi1]
            exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
              change ratNatCast 6 = (1 + 1) * (1 + (1 * 1 + 1 * 1))
              decide)
      chargeStepKcl := fun i => by
        cases cmo_fin2_cases i with
        | inl hi0 =>
            rw [hi0]
            exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
              change (1 : FieldLeanRat) + -(1 + 1) =
                invSucc 35 * (0 + -(((0 + 0 * ratNatCast 18) + 1 * ratNatCast 6) +
                  (1 * ratNatCast 18 + (0 + (1 + -0) * (ratNatCast 18 + -(ratNatCast 6))))))
              decide)
        | inr hi1 =>
            rw [hi1]
            exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
              change (1 : FieldLeanRat) + -1 =
                invSucc 35 * (0 + -(((0 + (-1) * ratNatCast 18) + 0 * ratNatCast 6) +
                  (ratNatCast 5 * ratNatCast 6 + (0 + (0 + -1) * (ratNatCast 18 + -(ratNatCast 6))))))
              decide) }
  have hGapEq :
      realSub (nonlinearCapTotalEnergy quarticVaractorNet qPrev)
        (nonlinearCapTotalEnergy quarticVaractorNet qNext) ≈ᵣ realOfNat 18 :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
      change ((0 + ((1 + 1) * (1 + 1) + ((1 + 1) * (1 + 1)) * ((1 + 1) * (1 + 1)))) +
              (1 * 1 + (1 * 1) * (1 * 1))) +
             -(((0 + (1 * 1 + (1 * 1) * (1 * 1))) + (1 * 1 + (1 * 1) * (1 * 1)))) =
             ratNatCast 18
      decide)
  exact ⟨hStep, realPos_congr (realEquiv_symm hGapEq) (realPos_of_rat_pos (ratNatCast_pos 17))⟩

/-- Naive arithmetic-midpoint gradient `∇E((q_0 + q_1)/2)` for `quarticCapEnergy` (`E'(q) = 2q + 4q^3`),
    which VIOLATES exact energy conservation on `q_0 = 0 → q_1 = 2` by a strict `RealPos` gap of `8`,
    whereas `quarticDiscreteGrad` matches `E(2) - E(0) = 20` identically. -/
def quarticDeriv (q : CauchyReal) : CauchyReal :=
  realAdd (realMul cmoTwo q) (realMul cmoFour (realMul q (realMul q q)))

theorem quarticVaractor_midpoint_violates_secant_energy :
    let q0 := realZero
    let q1 := cmoTwo
    let qMid := realOne
    (realAdd qMid qMid ≈ᵣ realAdd q1 q0) ∧
    (realSub (quarticCapEnergy q1) (quarticCapEnergy q0) ≈ᵣ
      realMul (quarticDiscreteGrad q0 q1) (realSub q1 q0)) ∧
    Nonempty (RealPos (realSub
      (realSub (quarticCapEnergy q1) (quarticCapEnergy q0))
      (realMul (quarticDeriv qMid) (realSub q1 q0)))) := by
  intro q0 q1 qMid
  have hMid : realAdd qMid qMid ≈ᵣ realAdd q1 q0 :=
    realEquiv_symm (realAdd_zero cmoTwo)
  have hSec := quarticVaractorNet.secantGradLaw cmoFin2Zero q0 q1
  have hGap8 :
      realSub (realSub (quarticCapEnergy q1) (quarticCapEnergy q0))
        (realMul (quarticDeriv qMid) (realSub q1 q0)) ≈ᵣ realOfNat 8 :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
      change (((1 + 1) * (1 + 1) + ((1 + 1) * (1 + 1)) * ((1 + 1) * (1 + 1))) +
              -(0 * 0 + (0 * 0) * (0 * 0))) +
             -((((1 + 1) * 1 + ((1 + 1) + (1 + 1)) * (1 * (1 * 1))) * ((1 + 1) + -0))) =
             ratNatCast 8
      decide)
  exact ⟨hMid, hSec, realPos_congr (realEquiv_symm hGap8) (realPos_of_rat_pos (ratNatCast_pos 7))⟩

/-! ## Section 8: Zero-Leakage (`g_min = 0`) Unconditional `O(h^2)` Convergence & Graph-Poincaré Coercivity -/

/-- **Division-Free Finite Cauchy–Schwarz (`cmoDot_sq_le_mul_dot`)**:
    `<x, y>_n^2 ≤ᵣ <x, x>_n · <y, y>_n` proved constructively via Lagrange's double-sum identity
    `∑_i ∑_j (x_i y_j - x_j y_i)^2 ≈ᵣ 2 (<x, x>_n <y, y>_n - <x, y>_n^2) ≥ᵣ 0`. -/
theorem cmoDot_sq_le_mul_dot (n : Nat) (x y : Fin n → CauchyReal) :
    realMul (cmoDot n x y) (cmoDot n x y) ≤ᵣ
      realMul (cmoDot n x x) (cmoDot n y y) := by
  let lag : CauchyReal :=
    cmoFinSum n (fun i =>
      cmoFinSum n (fun j =>
        realMul (realSub (realMul (x i) (y j)) (realMul (x j) (y i)))
          (realSub (realMul (x i) (y j)) (realMul (x j) (y i)))))
  have hLagNn : realZero ≤ᵣ lag :=
    cmoFinSum_nonneg n (fun i => cmoFinSum_nonneg n (fun j => realSq_nonneg _))
  have hInnerExpand : ∀ i : Fin n,
      cmoFinSum n (fun j =>
        realMul (realSub (realMul (x i) (y j)) (realMul (x j) (y i)))
          (realSub (realMul (x i) (y j)) (realMul (x j) (y i)))) ≈ᵣ
      realSub
        (realAdd
          (realMul (realMul (x i) (x i)) (cmoDot n y y))
          (realMul (realMul (y i) (y i)) (cmoDot n x x)))
        (realMul (realMul cmoTwo (realMul (x i) (y i))) (cmoDot n x y)) := by
    intro i
    have hCell : ∀ j : Fin n,
        realMul (realSub (realMul (x i) (y j)) (realMul (x j) (y i)))
          (realSub (realMul (x i) (y j)) (realMul (x j) (y i))) ≈ᵣ
        realSub
          (realAdd
            (realMul (realMul (x i) (x i)) (realMul (y j) (y j)))
            (realMul (realMul (y i) (y i)) (realMul (x j) (x j))))
          (realMul (realMul cmoTwo (realMul (x i) (y i))) (realMul (x j) (y j))) :=
      fun j => _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => (x i).seq m | 1 => (y i).seq m
            | 2 => (x j).seq m | _ => (y j).seq m)
          (.mul (.sub (.mul (cmoPVar 0) (cmoPVar 3)) (.mul (cmoPVar 2) (cmoPVar 1)))
                (.sub (.mul (cmoPVar 0) (cmoPVar 3)) (.mul (cmoPVar 2) (cmoPVar 1))))
          (.sub
            (.add (.mul (.mul (cmoPVar 0) (cmoPVar 0)) (.mul (cmoPVar 3) (cmoPVar 3)))
                  (.mul (.mul (cmoPVar 1) (cmoPVar 1)) (.mul (cmoPVar 2) (cmoPVar 2))))
            (.mul (.mul cmoPTwo (.mul (cmoPVar 0) (cmoPVar 1)))
                  (.mul (cmoPVar 2) (cmoPVar 3)))) rfl)
    exact realEquiv_trans (cmoFinSum_congr n hCell)
      (realEquiv_trans (cmoFinSum_sub n _ _)
        (realSub_congr
          (realEquiv_trans (cmoFinSum_add n _ _)
            (realAdd_congr (cmoFinSum_scale n _ _) (cmoFinSum_scale n _ _)))
          (cmoFinSum_scale n _ _)))
  have hRightScale : ∀ (m : Nat) (f : Fin m → CauchyReal) (c : CauchyReal),
      cmoFinSum m (fun i => realMul (f i) c) ≈ᵣ realMul (cmoFinSum m f) c :=
    fun m f c =>
      realEquiv_trans
        (cmoFinSum_congr m (fun i => realMul_comm (f i) c))
        (realEquiv_trans (cmoFinSum_scale m c f) (realMul_comm c (cmoFinSum m f)))
  have hLagId :
      lag ≈ᵣ
        realMul cmoTwo
          (realSub (realMul (cmoDot n x x) (cmoDot n y y))
            (realMul (cmoDot n x y) (cmoDot n x y))) := by
    have h1 := cmoFinSum_congr n hInnerExpand
    have h2 := cmoFinSum_sub n
      (fun i => realAdd (realMul (realMul (x i) (x i)) (cmoDot n y y))
        (realMul (realMul (y i) (y i)) (cmoDot n x x)))
      (fun i => realMul (realMul cmoTwo (realMul (x i) (y i))) (cmoDot n x y))
    have hPosPart :
        cmoFinSum n (fun i => realAdd (realMul (realMul (x i) (x i)) (cmoDot n y y))
          (realMul (realMul (y i) (y i)) (cmoDot n x x))) ≈ᵣ
        realMul cmoTwo (realMul (cmoDot n x x) (cmoDot n y y)) :=
      realEquiv_trans (cmoFinSum_add n _ _)
        (realEquiv_trans
          (realAdd_congr
            (hRightScale n (fun i => realMul (x i) (x i)) (cmoDot n y y))
            (realEquiv_trans
              (hRightScale n (fun i => realMul (y i) (y i)) (cmoDot n x x))
              (realMul_comm (cmoDot n y y) (cmoDot n x x))))
          (cmo_double_as_two_prod (realMul (cmoDot n x x) (cmoDot n y y))))
    have hNegPart :
        cmoFinSum n (fun i => realMul (realMul cmoTwo (realMul (x i) (y i))) (cmoDot n x y)) ≈ᵣ
        realMul cmoTwo (realMul (cmoDot n x y) (cmoDot n x y)) :=
      realEquiv_trans
        (hRightScale n (fun i => realMul cmoTwo (realMul (x i) (y i))) (cmoDot n x y))
        (realEquiv_trans
          (realMul_congr (cmoFinSum_scale n cmoTwo (fun i => realMul (x i) (y i))) (realEquiv_refl _))
          (realMul_assoc cmoTwo (cmoDot n x y) (cmoDot n x y)))
    exact realEquiv_trans h1
      (realEquiv_trans h2
        (realEquiv_trans (realSub_congr hPosPart hNegPart)
          (realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub cmoTwo _ _))))
  have hDiffNn :
      realZero ≤ᵣ
        realSub (realMul (cmoDot n x x) (cmoDot n y y))
          (realMul (cmoDot n x y) (cmoDot n x y)) := by
    have hMulHalf := realMul_le_mul_of_nonneg_left cmoHalf_nonneg
      (realLe_congr (realEquiv_refl realZero) hLagId hLagNn)
    have hCancel :
        realMul cmoHalf
          (realMul cmoTwo
            (realSub (realMul (cmoDot n x x) (cmoDot n y y))
              (realMul (cmoDot n x y) (cmoDot n x y)))) ≈ᵣ
        realSub (realMul (cmoDot n x x) (cmoDot n y y))
          (realMul (cmoDot n x y) (cmoDot n x y)) :=
      realEquiv_trans
        (realEquiv_symm (realMul_assoc cmoHalf cmoTwo _))
        (realEquiv_trans
          (realMul_congr (realEquiv_trans (realMul_comm cmoHalf cmoTwo) cmoTwo_mul_half)
            (realEquiv_refl _))
          (realOne_mul _))
    exact realLe_congr (realMul_zero_right cmoHalf) hCancel hMulHalf
  exact realLe_of_realSub_nonneg hDiffNn

private theorem cmo_ratMax_zero_cases (q : FieldLeanRat) :
    (0 ≤ q ∧ ratMax 0 q = q) ∨ ratMax 0 q = 0 := by
  unfold ratMax
  cases instDecidableLeFieldLeanRat 0 q with
  | isTrue h => exact Or.inl ⟨h, rfl⟩
  | isFalse _ => exact Or.inr rfl

private def cmoSqrtStepLhsP : AlgebraStd.PolyExpr :=
  let pu := AlgebraStd.PolyExpr.sub (cmoPVar 0) (.add (cmoPVar 1) (cmoPVar 2))
  let pw := AlgebraStd.PolyExpr.add (.add (cmoPVar 1) (cmoPVar 1)) (cmoPVar 2)
  .add (.mul pu pu) (.mul pu pw)

private def cmoSqrtStepRhsP : AlgebraStd.PolyExpr :=
  .sub (.sub (.mul (cmoPVar 0) (cmoPVar 0)) (.mul (cmoPVar 1) (cmoPVar 1)))
       (.mul (.add (cmoPVar 0) (cmoPVar 1)) (cmoPVar 2))

private theorem cmoSqrtStep_norm_eq :
    AlgebraStd.normalizePoly cmoSqrtStepLhsP = AlgebraStd.normalizePoly cmoSqrtStepRhsP := rfl

/-- Constructive square-root linear recurrence helper:
    `a^2 - b^2 ≤ᵣ (a + b) σ` with `b ≥ᵣ 0` and `σ ≥ᵣ 0` implies `a ≤ᵣ b + σ`
    (with zero case-splits on `a + b` and zero division by `a + b`). -/
private theorem cmo_sqrt_step_le {a b σ : CauchyReal}
    (hb : realZero ≤ᵣ b) (hσ : realZero ≤ᵣ σ)
    (hStep : realSub (realMul a a) (realMul b b) ≤ᵣ realMul (realAdd a b) σ) :
    a ≤ᵣ realAdd b σ := by
  let u := realSub a (realAdd b σ)
  let w := realAdd (realAdd b b) σ
  have hwNn : realZero ≤ᵣ w :=
    realLe_congr (realZero_add realZero) (realEquiv_refl w)
      (realAdd_le_add
        (realLe_congr (realZero_add realZero) (realEquiv_refl _) (realAdd_le_add hb hb))
        hσ)
  have hFactor :
      realAdd (realMul u u) (realMul u w) ≈ᵣ
        realSub (realSub (realMul a a) (realMul b b)) (realMul (realAdd a b) σ) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq
        (fun k => match k with | 0 => a.seq n | 1 => b.seq n | _ => σ.seq n)
        cmoSqrtStepLhsP cmoSqrtStepRhsP cmoSqrtStep_norm_eq)
  have hQuadLe0 : realAdd (realMul u u) (realMul u w) ≤ᵣ realZero :=
    realLe_congr (realEquiv_symm hFactor) (realSub_self _)
      (realAdd_le_add hStep (realLe_refl (realNeg (realMul (realAdd a b) σ))))
  let uPos := ccRealMax realZero u
  let wPos := ccRealMax realZero w
  have hwPosEq : wPos ≈ᵣ w := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hwNn
  have hQuadWPosLe0 : realAdd (realMul u u) (realMul u wPos) ≤ᵣ realZero :=
    realLe_congr
      (realAdd_congr (realEquiv_refl _) (realMul_congr (realEquiv_refl u) (realEquiv_symm hwPosEq)))
      (realEquiv_refl realZero)
      hQuadLe0
  have hClampedLe0 :
      ccRealMax realZero (realAdd (realMul u u) (realMul u wPos)) ≤ᵣ realZero :=
    _root_.AxiomaticCircuits.shared_926_cc_realMax_le (realLe_refl realZero) hQuadWPosLe0
  have hSeqSqLe :
      realMul uPos uPos ≤ᵣ ccRealMax realZero (realAdd (realMul u u) (realMul u wPos)) :=
    cmo_realLe_of_seq_le (fun n => by
      show ratMax 0 (u.seq n) * ratMax 0 (u.seq n) ≤
           ratMax 0 (u.seq n * u.seq n + u.seq n * ratMax 0 (w.seq n))
      cases cmo_ratMax_zero_cases (u.seq n) with
      | inl hpos =>
          rw [hpos.2]
          have h0w : (0 : FieldLeanRat) ≤ ratMax 0 (w.seq n) := le_ratMax_left 0 (w.seq n)
          have hprod : (0 : FieldLeanRat) ≤ u.seq n * ratMax 0 (w.seq n) :=
            _root_.AxiomaticCircuits.cdi_rat_mul_nonneg hpos.1 h0w
          have hadd := ord_add_le_add_right hprod (u.seq n * u.seq n)
          rw [zero_add, add_comm] at hadd
          exact _root_.AxiomaticCircuits.cdi_rat_le_trans hadd
            (le_ratMax_right 0 (u.seq n * u.seq n + u.seq n * ratMax 0 (w.seq n)))
      | inr hzero =>
          rw [hzero, zero_mul]
          exact le_ratMax_left 0 (u.seq n * u.seq n + u.seq n * ratMax 0 (w.seq n)))
  have huPosSqEq0 : realMul uPos uPos ≈ᵣ realZero :=
    realLe_antisymm (realLe_trans hSeqSqLe hClampedLe0) (realSq_nonneg uPos)
  have huLe0 : u ≤ᵣ realZero :=
    realLe_trans (_root_.AxiomaticCircuits.shared_3_cc_le_realMax_right realZero u) (cmo_sq_zero_le_zero huPosSqEq0)
  exact cmo_le_of_sub_nonpos huLe0

private theorem cmo_le_of_sq_le_sq {a b : CauchyReal}
    (hb : realZero ≤ᵣ b) (hSq : realMul a a ≤ᵣ realMul b b) : a ≤ᵣ b := by
  have hStep : realSub (realMul a a) (realMul b b) ≤ᵣ realMul (realAdd a b) realZero := by
    have h1 : realSub (realMul a a) (realMul b b) ≤ᵣ realZero :=
      realLe_congr (realEquiv_refl _) (realSub_self (realMul b b))
        (realAdd_le_add hSq (realLe_refl (realNeg (realMul b b))))
    exact realLe_congr (realEquiv_refl _) (realEquiv_symm (realMul_zero_right _)) h1
  exact realLe_congr (realEquiv_refl a) (realAdd_zero b)
    (cmo_sqrt_step_le hb (realLe_refl realZero) hStep)

private theorem cmo_sq_le_sq_of_nonneg {a b : CauchyReal}
    (ha : realZero ≤ᵣ a) (hab : a ≤ᵣ b) : realMul a a ≤ᵣ realMul b b :=
  realLe_trans
    (realMul_le_mul_of_nonneg_left ha hab)
    (realMul_le_mul_of_nonneg_right (realLe_trans ha hab) hab)

/-- Zero-leakage (`g_min = 0` permitted!) multi-step implicit-midpoint vs. continuum MNA
    convergence run: completely omits `gMin` and `leakCoercive`. -/
structure IsItohAbeZeroLeakConvergenceRun {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (N : Nat)
    (h T mTruncSq : CauchyReal)
    (srcMid : Nat → Fin V → CauchyReal)
    (uGrid uMid vGrid vMid tau : Nat → Fin V → CauchyReal) : Prop where
  stepNonneg : realZero ≤ᵣ h
  truncNonneg : realZero ≤ᵣ mTruncSq
  horizonBound : realMul (realOfNat N) h ≤ᵣ T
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

/-- **Unconditional Zero-Leakage (`g_min = 0`) Global `O(h^2)` Midpoint Convergence**:
    Requires ONLY `RealPos net.capLower` (zero ground-shunt coercivity: valid even on 100%
    lossless LC and multi-port skew-gyrator networks with `nodalLeak = 0`), bounding both
    `V_C(U^N - v^N)` and `C_lower ||U^N - v^N||_2^2` by `(T^2 * C_lower⁻¹ * V * mTruncSq) * h^4`. -/
theorem itohAbe_midpoint_converges_unconditional_zero_leak {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {N : Nat}
    {h T mTruncSq : CauchyReal}
    {srcMid uGrid uMid vGrid vMid tau : Nat → Fin V → CauchyReal}
    (hCapPos : RealPos net.capLower)
    (hRun : IsItohAbeZeroLeakConvergenceRun net N h T mTruncSq srcMid uGrid uMid vGrid vMid tau) :
    let errN : Fin V → CauchyReal := fun i => realSub (uGrid N i) (vGrid N i)
    let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
    let errConst : CauchyReal :=
      realMul (realMul T T)
        (realMul (realInvPos net.capLower hCapPos) (realMul (realOfNat V) mTruncSq))
    (cmoWeightedEnergy V net.cap errN ≤ᵣ realMul errConst hPow4) ∧
    (realMul net.capLower (cmoDot V errN errN) ≤ᵣ realMul errConst hPow4) := by
  intro errN hPow4 errConst
  let err : Nat → Fin V → CauchyReal := fun n i => realSub (uGrid n i) (vGrid n i)
  let cInv : CauchyReal := realInvPos net.capLower hCapPos
  have hcInvNn : realZero ≤ᵣ cInv := (cmo_pos_and_invPos_nonneg hCapPos).2
  let E : Nat → CauchyReal := fun n => cmoWeightedEnergy V net.cap (err n)
  have hENn : ∀ n : Nat, realZero ≤ᵣ E n := fun n =>
    cmoFinSum_nonneg V (fun i =>
      realMul_nonneg (realLe_trans net.capLowerNonneg (net.capBoundedBelow i))
        (realSq_nonneg (err n i)))
  let R : Nat → CauchyReal := fun n => realSqrt (E n) (hENn n)
  let W : CauchyReal := realMul cInv (realMul (realOfNat V) mTruncSq)
  have hWNn : realZero ≤ᵣ W :=
    realMul_nonneg hcInvNn (realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg V) hRun.truncNonneg)
  let wSqrt : CauchyReal := realSqrt W hWNn
  have hwSqrtNn : realZero ≤ᵣ wSqrt := realSqrt_nonneg W hWNn
  let hSq : CauchyReal := realMul h h
  let hCube : CauchyReal := realMul h hSq
  have hhSqNn : realZero ≤ᵣ hSq := realSq_nonneg h
  have hhCubeNn : realZero ≤ᵣ hCube := realMul_nonneg hRun.stepNonneg hhSqNn
  let σ : CauchyReal := realMul wSqrt hCube
  have hσNn : realZero ≤ᵣ σ := realMul_nonneg hwSqrtNn hhCubeNn
  have hDotLeE : ∀ n : Nat, cmoDot V (err n) (err n) ≤ᵣ realMul cInv (E n) := by
    intro n
    have h1 : realMul net.capLower (cmoDot V (err n) (err n)) ≤ᵣ E n :=
      realLe_congr
        (cmoFinSum_scale V net.capLower (fun i => realMul (err n i) (err n i)))
        (realEquiv_refl _)
        (cmoFinSum_le V (fun i =>
          realMul_le_mul_of_nonneg_right (realSq_nonneg (err n i)) (net.capBoundedBelow i)))
    have hCancel :
        realMul cInv (realMul net.capLower (cmoDot V (err n) (err n))) ≈ᵣ
          cmoDot V (err n) (err n) :=
      realEquiv_trans
        (realEquiv_symm (realMul_assoc cInv net.capLower _))
        (realEquiv_trans
          (realMul_congr
            (realEquiv_trans (realMul_comm cInv net.capLower)
              (realMul_invPos_cancel net.capLower hCapPos))
            (realEquiv_refl _))
          (realOne_mul _))
    exact realLe_congr hCancel (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_left hcInvNn h1)
  have hStepR : ∀ n : Nat, n < N → realSub (R (n + 1)) (R n) ≤ᵣ σ := by
    intro n hn
    let ePrev := err n
    let eNext := err (n + 1)
    let eMid : Fin V → CauchyReal := fun i => realSub (uMid n i) (vMid n i)
    let dPass : Fin V → CauchyReal :=
      fun i => realSub (mnaPassiveCurrent net (uMid n) i) (mnaPassiveCurrent net (vMid n) i)
    let negTau : Fin V → CauchyReal := fun i => realNeg (tau n i)
    have hDStep := hRun.discreteSteps n hn
    have hMidErr : ∀ i : Fin V,
        realAdd (eMid i) (eMid i) ≈ᵣ realAdd (eNext i) (ePrev i) := fun i =>
      realEquiv_trans
        (realEquiv_symm (cmo_sub_add_distrib (uMid n i) (uMid n i) (vMid n i) (vMid n i)))
        (realEquiv_trans
          (realSub_congr (hDStep.midpointRel i) (hRun.exactMidpoint n hn i))
          (cmo_sub_add_distrib (uGrid (n + 1) i) (uGrid n i) (vGrid (n + 1) i) (vGrid n i)))
    have hKclErr : ∀ i : Fin V,
        realMul (net.cap i) (realSub (eNext i) (ePrev i)) ≈ᵣ
          realMul h (realAdd (realNeg (dPass i)) (negTau i)) := by
      intro i
      have hDiffSwap :
          realSub (eNext i) (ePrev i) ≈ᵣ
            realSub (realSub (uGrid (n + 1) i) (uGrid n i))
              (realSub (vGrid (n + 1) i) (vGrid n i)) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => (uGrid (n + 1) i).seq m | 1 => (vGrid (n + 1) i).seq m
              | 2 => (uGrid n i).seq m | _ => (vGrid n i).seq m)
            (.sub (.sub (cmoPVar 0) (cmoPVar 1)) (.sub (cmoPVar 2) (cmoPVar 3)))
            (.sub (.sub (cmoPVar 0) (cmoPVar 2)) (.sub (cmoPVar 1) (cmoPVar 3))) rfl)
      have hSubRhs :
          realSub (realSub (srcMid n i) (mnaPassiveCurrent net (uMid n) i))
            (realAdd (realSub (srcMid n i) (mnaPassiveCurrent net (vMid n) i)) (tau n i)) ≈ᵣ
          realAdd (realNeg (dPass i)) (negTau i) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => (srcMid n i).seq m
              | 1 => (mnaPassiveCurrent net (uMid n) i).seq m
              | 2 => (mnaPassiveCurrent net (vMid n) i).seq m
              | _ => (tau n i).seq m)
            (.sub (.sub (cmoPVar 0) (cmoPVar 1)) (.add (.sub (cmoPVar 0) (cmoPVar 2)) (cmoPVar 3)))
            (.add (.neg (.sub (cmoPVar 1) (cmoPVar 2))) (.neg (cmoPVar 3))) rfl)
      exact realEquiv_trans (realMul_congr (realEquiv_refl _) hDiffSwap)
        (realEquiv_trans (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (net.cap i) _ _)
          (realEquiv_trans
            (realSub_congr (hDStep.stepKcl i) (hRun.exactConsistency n hn i))
            (realEquiv_trans (realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub h _ _))
              (realMul_congr (realEquiv_refl h) hSubRhs))))
    have hEDiff :
        realSub (E (n + 1)) (E n) ≈ᵣ
          realAdd
            (realNeg (realMul (realMul cmoTwo h) (cmoDot V eMid dPass)))
            (realMul h (realAdd (cmoDot V eNext negTau) (cmoDot V ePrev negTau))) := by
      have hNode : ∀ i : Fin V,
          realSub (realMul (net.cap i) (realMul (eNext i) (eNext i)))
            (realMul (net.cap i) (realMul (ePrev i) (ePrev i))) ≈ᵣ
          realAdd
            (realNeg (realMul (realMul cmoTwo h) (realMul (eMid i) (dPass i))))
            (realMul h (realAdd (realMul (eNext i) (negTau i)) (realMul (ePrev i) (negTau i)))) := by
        intro i
        have h1 :
            realSub (realMul (net.cap i) (realMul (eNext i) (eNext i)))
              (realMul (net.cap i) (realMul (ePrev i) (ePrev i))) ≈ᵣ
            realMul (realAdd (eNext i) (ePrev i))
              (realMul h (realAdd (realNeg (dPass i)) (negTau i))) :=
          realEquiv_trans
            (realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (net.cap i) _ _))
            (realEquiv_trans
              (realMul_congr (realEquiv_refl _) (cmo_diff_sq_factor (eNext i) (ePrev i)))
              (realEquiv_trans
                (@_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq
                  (realMul (net.cap i) (realMul (realAdd (eNext i) (ePrev i)) (realSub (eNext i) (ePrev i))))
                  (realMul (realAdd (eNext i) (ePrev i)) (realMul (net.cap i) (realSub (eNext i) (ePrev i))))
                  (fun m =>
                  cmo_poly_seq_eq
                    (fun k => match k with
                      | 0 => (net.cap i).seq m | 1 => (eNext i).seq m | _ => (ePrev i).seq m)
                    (.mul (cmoPVar 0) (.mul (.add (cmoPVar 1) (cmoPVar 2)) (.sub (cmoPVar 1) (cmoPVar 2))))
                    (.mul (.add (cmoPVar 1) (cmoPVar 2)) (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 2)))) rfl))
                (realMul_congr (realEquiv_refl _) (hKclErr i))))
        have h2 :
            realMul (realAdd (eNext i) (ePrev i))
              (realMul h (realAdd (realNeg (dPass i)) (negTau i))) ≈ᵣ
            realAdd
              (realMul (realAdd (eMid i) (eMid i)) (realMul h (realNeg (dPass i))))
              (realMul (realAdd (eNext i) (ePrev i)) (realMul h (negTau i))) :=
          realEquiv_trans
            (realMul_congr (realEquiv_refl _) (realLeft_distrib h _ _))
            (realEquiv_trans (realLeft_distrib _ _ _)
              (realAdd_congr
                (realMul_congr (realEquiv_symm (hMidErr i)) (realEquiv_refl _))
                (realEquiv_refl _)))
        have h3 :
            realAdd
              (realMul (realAdd (eMid i) (eMid i)) (realMul h (realNeg (dPass i))))
              (realMul (realAdd (eNext i) (ePrev i)) (realMul h (negTau i))) ≈ᵣ
            realAdd
              (realNeg (realMul (realMul cmoTwo h) (realMul (eMid i) (dPass i))))
              (realMul h (realAdd (realMul (eNext i) (negTau i)) (realMul (ePrev i) (negTau i)))) :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
            cmo_poly_seq_eq
              (fun k => match k with
                | 0 => (eMid i).seq m | 1 => (eNext i).seq m | 2 => (ePrev i).seq m
                | 3 => h.seq m | 4 => (dPass i).seq m | _ => (negTau i).seq m)
              (.add (.mul (.add (cmoPVar 0) (cmoPVar 0)) (.mul (cmoPVar 3) (.neg (cmoPVar 4))))
                    (.mul (.add (cmoPVar 1) (cmoPVar 2)) (.mul (cmoPVar 3) (cmoPVar 5))))
              (.add (.neg (.mul (.mul cmoPTwo (cmoPVar 3)) (.mul (cmoPVar 0) (cmoPVar 4))))
                    (.mul (cmoPVar 3) (.add (.mul (cmoPVar 1) (cmoPVar 5)) (.mul (cmoPVar 2) (cmoPVar 5))))) rfl)
        exact realEquiv_trans h1 (realEquiv_trans h2 h3)
      have hNegSum :
          cmoFinSum V (fun i =>
            realNeg (realMul (realMul cmoTwo h) (realMul (eMid i) (dPass i)))) ≈ᵣ
          realNeg (realMul (realMul cmoTwo h) (cmoDot V eMid dPass)) :=
        realEquiv_trans (cmoFinSum_neg V _)
          (realNeg_congr (cmoFinSum_scale V (realMul cmoTwo h) _))
      have hTauSum :
          cmoFinSum V (fun i =>
            realMul h (realAdd (realMul (eNext i) (negTau i)) (realMul (ePrev i) (negTau i)))) ≈ᵣ
          realMul h (realAdd (cmoDot V eNext negTau) (cmoDot V ePrev negTau)) :=
        realEquiv_trans (cmoFinSum_scale V h _)
          (realMul_congr (realEquiv_refl h) (cmoFinSum_add V _ _))
      exact realEquiv_trans
        (realEquiv_symm (cmoFinSum_sub V _ _))
        (realEquiv_trans (cmoFinSum_congr V hNode)
          (realEquiv_trans (cmoFinSum_add V _ _) (realAdd_congr hNegSum hTauSum)))
    have hDissNn : realZero ≤ᵣ realMul (realMul cmoTwo h) (cmoDot V eMid dPass) :=
      realMul_nonneg (realMul_nonneg cmoTwo_nonneg hRun.stepNonneg)
        (realLe_trans
          (cmoFinSum_nonneg V (fun i =>
            realMul_nonneg (net.nodalLeakNonneg i) (realSq_nonneg (eMid i))))
          (mnaPassiveCurrent_monotone_dissipation net (uMid n) (vMid n)))
    have hEDiffLeTau :
        realSub (E (n + 1)) (E n) ≤ᵣ
          realMul h (realAdd (cmoDot V eNext negTau) (cmoDot V ePrev negTau)) := by
      let A := realMul (realMul cmoTwo h) (cmoDot V eMid dPass)
      let B := realMul h (realAdd (cmoDot V eNext negTau) (cmoDot V ePrev negTau))
      have hNegALe0 : realNeg A ≤ᵣ realZero :=
        realLe_congr (realZero_add _) (realAdd_neg_cancel A)
          (realAdd_le_add hDissNn (realLe_refl _))
      exact realLe_congr (realEquiv_symm hEDiff) (realZero_add B)
        (realAdd_le_add hNegALe0 (realLe_refl B))
    have hNegTauDot :
        cmoDot V negTau negTau ≤ᵣ realMul (realMul (realOfNat V) mTruncSq) hPow4 := by
      have hEach : ∀ i : Fin V,
          realMul (negTau i) (negTau i) ≤ᵣ realMul mTruncSq hPow4 := fun i =>
        realLe_congr
          (realEquiv_symm
            (realEquiv_trans (realMul_neg_left (tau n i) (realNeg (tau n i)))
              (realEquiv_trans (realNeg_congr (realMul_neg_right (tau n i) (tau n i)))
                (realNeg_neg (realMul (tau n i) (tau n i))))))
          (realEquiv_refl _)
          (hRun.localTruncOrder2 n hn i)
      exact realLe_congr (realEquiv_refl _)
        (realEquiv_trans (cmoFinSum_const V (realMul mTruncSq hPow4))
          (realEquiv_symm (realMul_assoc (realOfNat V) mTruncSq hPow4)))
        (cmoFinSum_le V hEach)
    have hCS : ∀ k : Nat,
        cmoDot V (err k) negTau ≤ᵣ realMul (R k) (realMul wSqrt hSq) := by
      intro k
      have h1 := cmoDot_sq_le_mul_dot V (err k) negTau
      have h2 :
          realMul (cmoDot V (err k) (err k)) (cmoDot V negTau negTau) ≤ᵣ
          realMul (realMul cInv (E k)) (realMul (realMul (realOfNat V) mTruncSq) hPow4) :=
        realLe_trans
          (realMul_le_mul_of_nonneg_right
            (cmoFinSum_nonneg V (fun i => realSq_nonneg (negTau i)))
            (hDotLeE k))
          (realMul_le_mul_of_nonneg_left (realMul_nonneg hcInvNn (hENn k)) hNegTauDot)
      have hTargetSq :
          realMul (realMul cInv (E k)) (realMul (realMul (realOfNat V) mTruncSq) hPow4) ≈ᵣ
          realMul (realMul (R k) (realMul wSqrt hSq)) (realMul (R k) (realMul wSqrt hSq)) := by
        have hRkSq : realMul (R k) (R k) ≈ᵣ E k := realSqrt_mul_self (E k) (hENn k)
        have hwSq : realMul wSqrt wSqrt ≈ᵣ W := realSqrt_mul_self W hWNn
        have hStep1 :
            realMul (realMul cInv (E k)) (realMul (realMul (realOfNat V) mTruncSq) hPow4) ≈ᵣ
            realMul (E k) (realMul W hPow4) :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
            cmo_poly_seq_eq
              (fun r => match r with
                | 0 => cInv.seq m | 1 => (E k).seq m
                | 2 => (realMul (realOfNat V) mTruncSq).seq m | _ => hPow4.seq m)
              (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 2) (cmoPVar 3)))
              (.mul (cmoPVar 1) (.mul (.mul (cmoPVar 0) (cmoPVar 2)) (cmoPVar 3))) rfl)
        have hStep2 :
            realMul (E k) (realMul W hPow4) ≈ᵣ
            realMul (realMul (R k) (R k)) (realMul (realMul wSqrt wSqrt) (realMul hSq hSq)) :=
          realMul_congr (realEquiv_symm hRkSq)
            (realMul_congr (realEquiv_symm hwSq) (realEquiv_refl hPow4))
        have hStep3 :
            realMul (realMul (R k) (R k)) (realMul (realMul wSqrt wSqrt) (realMul hSq hSq)) ≈ᵣ
            realMul (realMul (R k) (realMul wSqrt hSq)) (realMul (R k) (realMul wSqrt hSq)) :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
            cmo_poly_seq_eq
              (fun r => match r with | 0 => (R k).seq m | 1 => wSqrt.seq m | _ => hSq.seq m)
              (.mul (.mul (cmoPVar 0) (cmoPVar 0))
                    (.mul (.mul (cmoPVar 1) (cmoPVar 1)) (.mul (cmoPVar 2) (cmoPVar 2))))
              (.mul (.mul (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 2)))
                    (.mul (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 2)))) rfl)
        exact realEquiv_trans hStep1 (realEquiv_trans hStep2 hStep3)
      have hRhsNn : realZero ≤ᵣ realMul (R k) (realMul wSqrt hSq) :=
        realMul_nonneg (realSqrt_nonneg (E k) (hENn k)) (realMul_nonneg hwSqrtNn hhSqNn)
      exact cmo_le_of_sq_le_sq hRhsNn
        (realLe_congr (realEquiv_refl _) hTargetSq (realLe_trans h1 h2))
    have hRSqStep :
        realSub (realMul (R (n + 1)) (R (n + 1))) (realMul (R n) (R n)) ≤ᵣ
          realMul (realAdd (R (n + 1)) (R n)) σ := by
      have hSumCS :
          realMul h (realAdd (cmoDot V eNext negTau) (cmoDot V ePrev negTau)) ≤ᵣ
          realMul (realAdd (R (n + 1)) (R n)) σ := by
        have hAddLe := realAdd_le_add (hCS (n + 1)) (hCS n)
        have hFactorR :
            realMul h
              (realAdd (realMul (R (n + 1)) (realMul wSqrt hSq))
                (realMul (R n) (realMul wSqrt hSq))) ≈ᵣ
            realMul (realAdd (R (n + 1)) (R n)) σ :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
            cmo_poly_seq_eq
              (fun r => match r with
                | 0 => h.seq m | 1 => (R (n + 1)).seq m | 2 => (R n).seq m
                | 3 => wSqrt.seq m | _ => hSq.seq m)
              (.mul (cmoPVar 0)
                    (.add (.mul (cmoPVar 1) (.mul (cmoPVar 3) (cmoPVar 4)))
                          (.mul (cmoPVar 2) (.mul (cmoPVar 3) (cmoPVar 4)))))
              (.mul (.add (cmoPVar 1) (cmoPVar 2))
                    (.mul (cmoPVar 3) (.mul (cmoPVar 0) (cmoPVar 4)))) rfl)
        exact realLe_congr (realEquiv_refl _) hFactorR
          (realMul_le_mul_of_nonneg_left hRun.stepNonneg hAddLe)
      exact realLe_congr
        (realSub_congr
          (realEquiv_symm (realSqrt_mul_self (E (n + 1)) (hENn (n + 1))))
          (realEquiv_symm (realSqrt_mul_self (E n) (hENn n))))
        (realEquiv_refl _)
        (realLe_trans hEDiffLeTau hSumCS)
    have hRNextLe := cmo_sqrt_step_le (realSqrt_nonneg (E n) (hENn n)) hσNn hRSqStep
    exact realLe_congr
      (realEquiv_refl _)
      (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
        cmo_poly_seq_eq (fun r => match r with | 0 => (R n).seq m | _ => σ.seq m)
          (.add (.add (cmoPVar 0) (cmoPVar 1)) (.neg (cmoPVar 0)))
          (cmoPVar 1) rfl))
      (realAdd_le_add hRNextLe (realLe_refl (realNeg (R n))))
  have hTel := realSum_le_sum_lt N hStepR
  have hR0Zero : R 0 ≈ᵣ realZero := by
    have hE0Zero : E 0 ≈ᵣ realZero := by
      refine realEquiv_trans (cmoFinSum_congr V (fun i => ?_)) (cmoFinSum_zero V)
      have hi0 : err 0 i ≈ᵣ realZero := _root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv (hRun.initMatch i)
      exact realEquiv_trans
        (realMul_congr (realEquiv_refl _)
          (realEquiv_trans (realMul_congr hi0 hi0) (realMul_zero_right realZero)))
        (realMul_zero_right _)
    have hR0Sq : realMul (R 0) (R 0) ≈ᵣ realZero :=
      realEquiv_trans (realSqrt_mul_self (E 0) (hENn 0)) hE0Zero
    exact _root_.AxiomaticCircuits.realSq_eq_zero_imp hR0Sq
  have hRN_le_Nσ : R N ≤ᵣ realMul (realOfNat N) σ :=
    realLe_congr
      (realEquiv_trans (realSum_telescope R N)
        (realEquiv_trans (realSub_congr (realEquiv_refl (R N)) hR0Zero) (realSub_zero (R N))))
      (realSum_const σ N)
      hTel
  have hRN_le_T : R N ≤ᵣ realMul T (realMul wSqrt hSq) := by
    have h1 : realMul (realOfNat N) σ ≈ᵣ realMul (realMul (realOfNat N) h) (realMul wSqrt hSq) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
        cmo_poly_seq_eq
          (fun r => match r with
            | 0 => (realOfNat N).seq m | 1 => wSqrt.seq m | 2 => h.seq m | _ => hSq.seq m)
          (.mul (cmoPVar 0) (.mul (cmoPVar 1) (.mul (cmoPVar 2) (cmoPVar 3))))
          (.mul (.mul (cmoPVar 0) (cmoPVar 2)) (.mul (cmoPVar 1) (cmoPVar 3))) rfl)
    exact realLe_trans hRN_le_Nσ
      (realLe_congr (realEquiv_symm h1) (realEquiv_refl _)
        (realMul_le_mul_of_nonneg_right (realMul_nonneg hwSqrtNn hhSqNn) hRun.horizonBound))
  have hENSq := cmo_sq_le_sq_of_nonneg (realSqrt_nonneg (E N) (hENn N)) hRN_le_T
  have hRhsSq :
      realMul (realMul T (realMul wSqrt hSq)) (realMul T (realMul wSqrt hSq)) ≈ᵣ
      realMul errConst hPow4 := by
    have hRearr :
        realMul (realMul T (realMul wSqrt hSq)) (realMul T (realMul wSqrt hSq)) ≈ᵣ
        realMul (realMul (realMul T T) (realMul wSqrt wSqrt)) hPow4 :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
        cmo_poly_seq_eq
          (fun r => match r with | 0 => T.seq m | 1 => wSqrt.seq m | _ => hSq.seq m)
          (.mul (.mul (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 2)))
                (.mul (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 2))))
          (.mul (.mul (.mul (cmoPVar 0) (cmoPVar 0)) (.mul (cmoPVar 1) (cmoPVar 1)))
                (.mul (cmoPVar 2) (cmoPVar 2))) rfl)
    exact realEquiv_trans hRearr
      (realMul_congr
        (realMul_congr (realEquiv_refl (realMul T T)) (realSqrt_mul_self W hWNn))
        (realEquiv_refl hPow4))
  have hMain : E N ≤ᵣ realMul errConst hPow4 :=
    realLe_congr (realSqrt_mul_self (E N) (hENn N)) hRhsSq hENSq
  have hLower : realMul net.capLower (cmoDot V errN errN) ≤ᵣ E N :=
    realLe_congr
      (cmoFinSum_scale V net.capLower (fun i => realMul (errN i) (errN i)))
      (realEquiv_refl _)
      (cmoFinSum_le V (fun i =>
        realMul_le_mul_of_nonneg_right (realSq_nonneg (errN i)) (net.capBoundedBelow i)))
  exact ⟨hMain, realLe_trans hLower hMain⟩

/-- Graph-Poincaré passive dissipation coercivity: combined boundary ground shunts and monotone
    passive branches coerce the full `l^2` nodal difference norm with constant `cPoincare`,
    even when interior nodes have zero ground shunt (`nodalLeak i = 0`). -/
def HasGraphPoincareCoercivity {V E : Nat}
    (net : ContinuumMnaNetwork V E) (cPoincare : CauchyReal) : Prop :=
  ∀ u w : Fin V → CauchyReal,
    realMul cPoincare (cmoDot V (fun i => realSub (u i) (w i)) (fun i => realSub (u i) (w i))) ≤ᵣ
      cmoDot V (fun i => realSub (u i) (w i))
        (fun i => realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))

/-- **Graph-Poincaré Linear-in-`T` Global `O(h^2)` Midpoint Convergence**:
    Recovers the linear-in-`T` global bound `(T * cPoincare⁻¹ * V * mTruncSq) * h^4`
    on networks with floating interior nodes (`nodalLeak i = 0`) connected through a coercive
    resistive tree to at least one grounded boundary node. -/
theorem itohAbe_midpoint_converges_of_graphCoercive {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {N : Nat}
    {h T cPoincare mTruncSq : CauchyReal}
    {srcMid uGrid uMid vGrid vMid tau : Nat → Fin V → CauchyReal}
    (hcPos : RealPos cPoincare)
    (hPoincare : HasGraphPoincareCoercivity net cPoincare)
    (hRun : IsItohAbeZeroLeakConvergenceRun net N h T mTruncSq srcMid uGrid uMid vGrid vMid tau) :
    let errN : Fin V → CauchyReal := fun i => realSub (uGrid N i) (vGrid N i)
    let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
    let errConst : CauchyReal :=
      realMul T (realMul (realInvPos cPoincare hcPos) (realMul (realOfNat V) mTruncSq))
    (realMul cmoTwo (cmoWeightedEnergy V net.cap errN) ≤ᵣ realMul errConst hPow4) ∧
    (realMul (realMul cmoTwo net.capLower) (cmoDot V errN errN) ≤ᵣ realMul errConst hPow4) := by
  intro errN hPow4 errConst
  let err : Nat → Fin V → CauchyReal := fun n i => realSub (uGrid n i) (vGrid n i)
  let cInv : CauchyReal := realInvPos cPoincare hcPos
  let stepFactor : CauchyReal :=
    realMul cInv (realMul (realOfNat V) (realMul mTruncSq hPow4))
  let scaledE : Nat → CauchyReal :=
    fun n => realMul cmoTwo (cmoWeightedEnergy V net.cap (err n))
  have hStepBound : ∀ n : Nat, n < N →
      realSub (scaledE (n + 1)) (scaledE n) ≤ᵣ realMul h stepFactor := by
    intro n hn
    let ePrev := err n
    let eNext := err (n + 1)
    let eMid : Fin V → CauchyReal := fun i => realSub (uMid n i) (vMid n i)
    let dPassive : Fin V → CauchyReal :=
      fun i => realSub (mnaPassiveCurrent net (uMid n) i) (mnaPassiveCurrent net (vMid n) i)
    have hDStep := hRun.discreteSteps n hn
    have hMidErr : ∀ i : Fin V,
        realAdd (eMid i) (eMid i) ≈ᵣ realAdd (eNext i) (ePrev i) := fun i =>
      realEquiv_trans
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
              (realSub (vGrid (n + 1) i) (vGrid n i)) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => (uGrid (n + 1) i).seq m | 1 => (vGrid (n + 1) i).seq m
              | 2 => (uGrid n i).seq m | _ => (vGrid n i).seq m)
            (.sub (.sub (cmoPVar 0) (cmoPVar 1)) (.sub (cmoPVar 2) (cmoPVar 3)))
            (.sub (.sub (cmoPVar 0) (cmoPVar 2)) (.sub (cmoPVar 1) (cmoPVar 3))) rfl)
      have hSubRhs :
          realSub (realSub (srcMid n i) (mnaPassiveCurrent net (uMid n) i))
            (realAdd (realSub (srcMid n i) (mnaPassiveCurrent net (vMid n) i)) (tau n i)) ≈ᵣ
          realAdd (realNeg (dPassive i)) (realNeg (tau n i)) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => (srcMid n i).seq m
              | 1 => (mnaPassiveCurrent net (uMid n) i).seq m
              | 2 => (mnaPassiveCurrent net (vMid n) i).seq m
              | _ => (tau n i).seq m)
            (.sub (.sub (cmoPVar 0) (cmoPVar 1)) (.add (.sub (cmoPVar 0) (cmoPVar 2)) (cmoPVar 3)))
            (.add (.neg (.sub (cmoPVar 1) (cmoPVar 2))) (.neg (cmoPVar 3))) rfl)
      exact realEquiv_trans (realMul_congr (realEquiv_refl _) hDiffSwap)
        (realEquiv_trans (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (net.cap i) _ _)
          (realEquiv_trans
            (realSub_congr (hDStep.stepKcl i) (hRun.exactConsistency n hn i))
            (realEquiv_trans (realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub h _ _))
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
            (realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub (net.cap i) _ _))
            (realEquiv_trans
              (realMul_congr (realEquiv_refl _) (cmo_diff_sq_factor (eNext i) (ePrev i)))
              (realEquiv_trans
                (realEquiv_symm (realMul_assoc (net.cap i) (realAdd (eNext i) (ePrev i)) _))
                (realEquiv_trans
                  (realMul_congr (realMul_comm (net.cap i) (realAdd (eNext i) (ePrev i)))
                    (realEquiv_refl _))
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
              (realAdd (realNeg (realMul cmoFour (realMul (eMid i) (dPassive i))))
                (realNeg (realMul cmoFour (realMul (eMid i) (tau n i))))) :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
            cmo_poly_seq_eq
              (fun k => match k with
                | 0 => (eMid i).seq m | 1 => h.seq m
                | 2 => (dPassive i).seq m | _ => (tau n i).seq m)
              (.mul cmoPTwo (.mul (.mul cmoPTwo (cmoPVar 0))
                (.mul (cmoPVar 1) (.add (.neg (cmoPVar 2)) (.neg (cmoPVar 3))))))
              (.mul (cmoPVar 1)
                (.add (.neg (.mul cmoPFour (.mul (cmoPVar 0) (cmoPVar 2))))
                      (.neg (.mul cmoPFour (.mul (cmoPVar 0) (cmoPVar 3)))))) rfl)
        exact realEquiv_trans (realMul_congr (realEquiv_refl cmoTwo) h1) h2
      have hLhs :
          realSub (scaledE (n + 1)) (scaledE n) ≈ᵣ
            cmoFinSum V (fun i =>
              realMul cmoTwo
                (realSub (realMul (net.cap i) (realMul (eNext i) (eNext i)))
                  (realMul (net.cap i) (realMul (ePrev i) (ePrev i))))) :=
        realEquiv_trans
          (realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub cmoTwo _ _))
          (realEquiv_trans
            (realMul_congr (realEquiv_refl cmoTwo) (realEquiv_symm (cmoFinSum_sub V _ _)))
            (realEquiv_symm (cmoFinSum_scale V cmoTwo _)))
      have hNegFourDot :
          cmoFinSum V (fun i => realNeg (realMul cmoFour (realMul (eMid i) (dPassive i)))) ≈ᵣ
            realNeg (realMul cmoFour (cmoDot V eMid dPassive)) :=
        realEquiv_trans (cmoFinSum_neg V _) (realNeg_congr (cmoFinSum_scale V cmoFour _))
      exact realEquiv_trans hLhs
        (realEquiv_trans (cmoFinSum_congr V hNode)
          (realEquiv_trans (cmoFinSum_scale V h _)
            (realMul_congr (realEquiv_refl h)
              (realEquiv_trans (cmoFinSum_add V _ _)
                (realAdd_congr hNegFourDot (realEquiv_refl _))))))
    have hDissLower :
        cmoFinSum V (fun i => realMul (realMul cmoFour cPoincare) (realMul (eMid i) (eMid i))) ≤ᵣ
          realMul cmoFour (cmoDot V eMid dPassive) := by
      have hP := hPoincare (uMid n) (vMid n)
      have hScale :
          cmoFinSum V (fun i => realMul (realMul cmoFour cPoincare) (realMul (eMid i) (eMid i))) ≈ᵣ
            realMul cmoFour (realMul cPoincare (cmoDot V eMid eMid)) :=
        realEquiv_trans
          (cmoFinSum_congr V (fun i => realMul_assoc cmoFour cPoincare _))
          (realEquiv_trans (cmoFinSum_scale V cmoFour _)
            (realMul_congr (realEquiv_refl cmoFour) (cmoFinSum_scale V cPoincare _)))
      exact realLe_congr (realEquiv_symm hScale) (realEquiv_refl _)
        (realMul_le_mul_of_nonneg_left cmoFour_nonneg hP)
    have hNegDissLe :
        realNeg (realMul cmoFour (cmoDot V eMid dPassive)) ≤ᵣ
          cmoFinSum V (fun i =>
            realNeg (realMul (realMul cmoFour cPoincare) (realMul (eMid i) (eMid i)))) := by
      let A := cmoFinSum V (fun i =>
        realMul (realMul cmoFour cPoincare) (realMul (eMid i) (eMid i)))
      let B := realMul cmoFour (cmoDot V eMid dPassive)
      have hSub : realZero ≤ᵣ realSub B A := realSub_nonneg_of_realLe hDissLower
      have hEq : realSub B A ≈ᵣ realSub (realNeg A) (realNeg B) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
          cmo_poly_seq_eq (fun k => match k with | 0 => A.seq m | _ => B.seq m)
            (.sub (cmoPVar 1) (cmoPVar 0))
            (.sub (.neg (cmoPVar 0)) (.neg (cmoPVar 1))) rfl)
      exact realLe_congr (realEquiv_refl _) (realEquiv_symm (cmoFinSum_neg V _))
        (realLe_of_realSub_nonneg (realLe_congr (realEquiv_refl realZero) hEq hSub))
    have hInnerLe :
        realAdd (realNeg (realMul cmoFour (cmoDot V eMid dPassive)))
          (cmoFinSum V (fun i => realNeg (realMul cmoFour (realMul (eMid i) (tau n i))))) ≤ᵣ
        stepFactor := by
      have hComb1 :=
        realAdd_le_add hNegDissLe
          (realLe_refl (cmoFinSum V (fun i =>
            realNeg (realMul cmoFour (realMul (eMid i) (tau n i))))))
      have hSumYoung :
          cmoFinSum V (fun i =>
            realAdd (realNeg (realMul (realMul cmoFour cPoincare) (realMul (eMid i) (eMid i))))
              (realNeg (realMul cmoFour (realMul (eMid i) (tau n i))))) ≤ᵣ
          cmoFinSum V (fun i => realMul cInv (realMul (tau n i) (tau n i))) :=
        cmoFinSum_le V (fun i => cmo_young_square_absorb (eMid i) (tau n i) cPoincare hcPos)
      have hTauLe :
          cmoFinSum V (fun i => realMul cInv (realMul (tau n i) (tau n i))) ≤ᵣ stepFactor := by
        have hInvNn : realZero ≤ᵣ cInv := (cmo_pos_and_invPos_nonneg hcPos).2
        have hEach : ∀ i : Fin V,
            realMul cInv (realMul (tau n i) (tau n i)) ≤ᵣ
              realMul cInv (realMul mTruncSq hPow4) :=
          fun i => realMul_le_mul_of_nonneg_left hInvNn (hRun.localTruncOrder2 n hn i)
        have hConstEq :
            cmoFinSum V (fun _ => realMul cInv (realMul mTruncSq hPow4)) ≈ᵣ stepFactor :=
          realEquiv_trans (cmoFinSum_const V _)
            (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
              cmo_poly_seq_eq
                (fun k => match k with
                  | 0 => (realOfNat V).seq m | 1 => cInv.seq m
                  | 2 => mTruncSq.seq m | _ => hPow4.seq m)
                (.mul (cmoPVar 0) (.mul (cmoPVar 1) (.mul (cmoPVar 2) (cmoPVar 3))))
                (.mul (cmoPVar 1) (.mul (cmoPVar 0) (.mul (cmoPVar 2) (cmoPVar 3)))) rfl))
        exact realLe_congr (realEquiv_refl _) hConstEq (cmoFinSum_le V hEach)
      exact realLe_trans
        (realLe_congr (realEquiv_refl _) (realEquiv_symm (cmoFinSum_add V _ _)) hComb1)
        (realLe_trans hSumYoung hTauLe)
    exact realLe_congr (realEquiv_symm hEnergyIdentity) (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_left hRun.stepNonneg hInnerLe)
  have hTelescopeLe := realSum_le_sum_lt N hStepBound
  have hInitZero : scaledE 0 ≈ᵣ realZero := by
    have hE0 : cmoWeightedEnergy V net.cap (err 0) ≈ᵣ realZero := by
      refine realEquiv_trans (cmoFinSum_congr V (fun i => ?_)) (cmoFinSum_zero V)
      have hi0 : err 0 i ≈ᵣ realZero := _root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv (hRun.initMatch i)
      exact realEquiv_trans
        (realMul_congr (realEquiv_refl _)
          (realEquiv_trans (realMul_congr hi0 hi0) (realMul_zero_right realZero)))
        (realMul_zero_right _)
    exact realEquiv_trans (realMul_congr (realEquiv_refl cmoTwo) hE0) (realMul_zero_right cmoTwo)
  have hLhsEq :
      realSum (fun n => realSub (scaledE (n + 1)) (scaledE n)) N ≈ᵣ scaledE N :=
    realEquiv_trans (realSum_telescope scaledE N)
      (realEquiv_trans (realSub_congr (realEquiv_refl _) hInitZero) (realSub_zero (scaledE N)))
  have hStepFactorNn : realZero ≤ᵣ stepFactor :=
    realMul_nonneg ((cmo_pos_and_invPos_nonneg hcPos).2)
      (realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg V)
        (realMul_nonneg hRun.truncNonneg (realMul_nonneg (realSq_nonneg h) (realSq_nonneg h))))
  have hRhsLe :
      realSum (fun _ => realMul h stepFactor) N ≤ᵣ realMul errConst hPow4 := by
    have h1 :
        realSum (fun _ => realMul h stepFactor) N ≈ᵣ
          realMul (realMul (realOfNat N) h) stepFactor :=
      realEquiv_trans (realSum_const (realMul h stepFactor) N)
        (realEquiv_symm (realMul_assoc (realOfNat N) h stepFactor))
    have h2 :
        realMul (realMul (realOfNat N) h) stepFactor ≤ᵣ realMul T stepFactor :=
      realMul_le_mul_of_nonneg_right hStepFactorNn hRun.horizonBound
    have h3 : realMul T stepFactor ≈ᵣ realMul errConst hPow4 :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => T.seq m | 1 => cInv.seq m | 2 => (realOfNat V).seq m
            | 3 => mTruncSq.seq m | _ => hPow4.seq m)
          (.mul (cmoPVar 0) (.mul (cmoPVar 1) (.mul (cmoPVar 2) (.mul (cmoPVar 3) (cmoPVar 4)))))
          (.mul (.mul (cmoPVar 0) (.mul (cmoPVar 1) (.mul (cmoPVar 2) (cmoPVar 3)))) (cmoPVar 4)) rfl)
    exact realLe_congr (realEquiv_symm h1) h3 h2
  have hMainBound : scaledE N ≤ᵣ realMul errConst hPow4 :=
    realLe_trans (realLe_congr hLhsEq (realEquiv_refl _) hTelescopeLe) hRhsLe
  have hLowerBound :
      realMul (realMul cmoTwo net.capLower) (cmoDot V errN errN) ≤ᵣ scaledE N := by
    have hDotLe :
        realMul net.capLower (cmoDot V errN errN) ≤ᵣ cmoWeightedEnergy V net.cap errN :=
      realLe_congr (cmoFinSum_scale V net.capLower _) (realEquiv_refl _)
        (cmoFinSum_le V (fun i =>
          realMul_le_mul_of_nonneg_right (realSq_nonneg (errN i)) (net.capBoundedBelow i)))
    exact realLe_congr (realEquiv_symm (realMul_assoc cmoTwo net.capLower _)) (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_left cmoTwo_nonneg hDotLe)
  exact ⟨hMainBound, realLe_trans hLowerBound hMainBound⟩

def cmoFourPos : RealPos cmoFour :=
  ⟨0, 0, fun _ _ => by
    change invSucc 0 ≤ ((1 : FieldLeanRat) + 1) + (1 + 1)
    exact @of_decide_eq_true _ (instDecidableLeFieldLeanRat _ _) rfl⟩

/-- 2-node network with grounded boundary node 0 (`nodalLeak 0 = 1`), FLOATING interior node 1
    (`nodalLeak 1 = 0`), coupling resistor `0 → 1`, and skew gyrator `twoNodeSkewMat`. -/
def twoNodeFloatingInteriorNet : ContinuumMnaNetwork 2 1 where
  graph := twoNodeGyratorGraph
  cap := fun _ => realOne
  capLower := realOne
  gyrator := twoNodeSkewMat
  branchLaw := fun _ u => u
  nodalLeak := fun i => if i.val = 0 then realOne else realZero
  capLowerNonneg := _root_.AxiomaticCircuits.shared_754_realZero_le_one
  capBoundedBelow := fun _ => realLe_refl realOne
  gyratorSkew := twoNodeSkewMat_isSkew
  branchCongr := fun _ _ _ h => h
  branchMonotone := fun _ u w => realSq_nonneg (realSub u w)
  nodalLeakNonneg := fun i => by
    cases cmo_fin2_cases i with
    | inl hi0 => rw [hi0]; exact _root_.AxiomaticCircuits.shared_754_realZero_le_one
    | inr hi1 => rw [hi1]; exact realLe_refl realZero

private def cmoPoincareSosLhsP : AlgebraStd.PolyExpr :=
  let p0 := cmoPVar 0
  let p1 := cmoPVar 1
  let pd := AlgebraStd.PolyExpr.sub p0 p1
  .sub (.mul cmoPFour (.add (.mul p0 p0) (.mul pd pd)))
       (.add (.mul p0 p0) (.mul p1 p1))

private def cmoPoincareSosRhsP : AlgebraStd.PolyExpr :=
  let p0 := cmoPVar 0
  let p1 := cmoPVar 1
  let pd := AlgebraStd.PolyExpr.sub p0 p1
  let p20 := AlgebraStd.PolyExpr.sub (.add p0 p0) p1
  .add (.mul p20 p20) (.add (.mul cmoPTwo (.mul pd pd)) (.mul p0 p0))

private theorem cmoPoincareSos_norm_eq :
    AlgebraStd.normalizePoly cmoPoincareSosLhsP =
      AlgebraStd.normalizePoly cmoPoincareSosRhsP := rfl

private def cmoPoincareDissLhsP : AlgebraStd.PolyExpr :=
  let pd0 := AlgebraStd.PolyExpr.sub (cmoPVar 0) (cmoPVar 2)
  let pd1 := AlgebraStd.PolyExpr.sub (cmoPVar 1) (cmoPVar 3)
  .add (.mul pd0 pd0) (.mul (.sub pd0 pd1) (.sub pd0 pd1))

private def cmoPoincareDissRhsP : AlgebraStd.PolyExpr :=
  let pu0 := cmoPVar 0
  let pu1 := cmoPVar 1
  let pw0 := cmoPVar 2
  let pw1 := cmoPVar 3
  let pd0 := AlgebraStd.PolyExpr.sub pu0 pw0
  let pd1 := AlgebraStd.PolyExpr.sub pu1 pw1
  let f0 := fun a b : AlgebraStd.PolyExpr =>
    AlgebraStd.PolyExpr.add
      (.add (.add cmoPZero (.mul cmoPZero a)) (.mul cmoPOne b))
      (.add (.mul cmoPOne a) (.add cmoPZero (.mul (.sub cmoPOne cmoPZero) (.sub a b))))
  let f1 := fun a b : AlgebraStd.PolyExpr =>
    AlgebraStd.PolyExpr.add
      (.add (.add cmoPZero (.mul (.neg cmoPOne) a)) (.mul cmoPZero b))
      (.add (.mul cmoPZero b) (.add cmoPZero (.mul (.sub cmoPZero cmoPOne) (.sub a b))))
  .add (.add cmoPZero (.mul pd0 (.sub (f0 pu0 pu1) (f0 pw0 pw1))))
       (.mul pd1 (.sub (f1 pu0 pu1) (f1 pw0 pw1)))

private theorem cmoPoincareDiss_norm_eq :
    AlgebraStd.normalizePoly cmoPoincareDissLhsP =
      AlgebraStd.normalizePoly cmoPoincareDissRhsP := rfl

/-- Witness: `twoNodeFloatingInteriorNet` satisfies `HasGraphPoincareCoercivity` with Poincaré
    constant `1/4` (`realInvPos cmoFour cmoFourPos`), while admitting NO positive uniform per-node
    shunt floor `gMin > 0` because interior node 1 has `nodalLeak 1 = 0`. -/
theorem twoNodeFloatingInteriorNet_hasGraphPoincareCoercivity :
    HasGraphPoincareCoercivity twoNodeFloatingInteriorNet (realInvPos cmoFour cmoFourPos) ∧
    (∀ gMin : CauchyReal, RealPos gMin →
      ¬ (∀ i : Fin 2, gMin ≤ᵣ twoNodeFloatingInteriorNet.nodalLeak i)) := by
  refine ⟨?_, ?_⟩
  · intro u w
    let d0 := realSub (u cmoFin2Zero) (w cmoFin2Zero)
    let d1 := realSub (u cmoFin2One) (w cmoFin2One)
    let d : Fin 2 → CauchyReal := fun i => realSub (u i) (w i)
    let fInv := realInvPos cmoFour cmoFourPos
    have hfInvNn : realZero ≤ᵣ fInv := (cmo_pos_and_invPos_nonneg cmoFourPos).2
    have hSos :
        realSub
          (realMul cmoFour (realAdd (realMul d0 d0) (realMul (realSub d0 d1) (realSub d0 d1))))
          (realAdd (realMul d0 d0) (realMul d1 d1)) ≈ᵣ
        realAdd
          (realMul (realSub (realAdd d0 d0) d1) (realSub (realAdd d0 d0) d1))
          (realAdd
            (realMul cmoTwo (realMul (realSub d0 d1) (realSub d0 d1)))
            (realMul d0 d0)) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
        cmo_poly_seq_eq (fun k => match k with | 0 => d0.seq m | _ => d1.seq m)
          cmoPoincareSosLhsP cmoPoincareSosRhsP cmoPoincareSos_norm_eq)
    have hSosNn :
        realZero ≤ᵣ
          realAdd
            (realMul (realSub (realAdd d0 d0) d1) (realSub (realAdd d0 d0) d1))
            (realAdd
              (realMul cmoTwo (realMul (realSub d0 d1) (realSub d0 d1)))
              (realMul d0 d0)) :=
      realLe_congr (realZero_add realZero) (realEquiv_refl _)
        (realAdd_le_add (realSq_nonneg _)
          (realLe_congr (realZero_add realZero) (realEquiv_refl _)
            (realAdd_le_add
              (realMul_nonneg cmoTwo_nonneg (realSq_nonneg _))
              (realSq_nonneg d0))))
    have h4Bound :
        realAdd (realMul d0 d0) (realMul d1 d1) ≤ᵣ
          realMul cmoFour (realAdd (realMul d0 d0) (realMul (realSub d0 d1) (realSub d0 d1))) :=
      realLe_of_realSub_nonneg (realLe_congr (realEquiv_refl realZero) (realEquiv_symm hSos) hSosNn)
    have hQuarterBound :
        realMul fInv (cmoDot 2 d d) ≤ᵣ
          realAdd (realMul d0 d0) (realMul (realSub d0 d1) (realSub d0 d1)) := by
      have hDot2 : cmoDot 2 d d ≈ᵣ realAdd (realMul d0 d0) (realMul d1 d1) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
          cmo_poly_seq_eq (fun k => match k with | 0 => d0.seq m | _ => d1.seq m)
            (.add (.add cmoPZero (.mul (cmoPVar 0) (cmoPVar 0))) (.mul (cmoPVar 1) (cmoPVar 1)))
            (.add (.mul (cmoPVar 0) (cmoPVar 0)) (.mul (cmoPVar 1) (cmoPVar 1))) rfl)
      have hCancel4 :
          realMul fInv
            (realMul cmoFour (realAdd (realMul d0 d0) (realMul (realSub d0 d1) (realSub d0 d1)))) ≈ᵣ
          realAdd (realMul d0 d0) (realMul (realSub d0 d1) (realSub d0 d1)) :=
        realEquiv_trans (realEquiv_symm (realMul_assoc fInv cmoFour _))
          (realEquiv_trans
            (realMul_congr
              (realEquiv_trans (realMul_comm fInv cmoFour) (realMul_invPos_cancel cmoFour cmoFourPos))
              (realEquiv_refl _))
            (realOne_mul _))
      exact realLe_congr
        (realMul_congr (realEquiv_refl fInv) (realEquiv_symm hDot2))
        hCancel4
        (realMul_le_mul_of_nonneg_left hfInvNn h4Bound)
    have hDissExact :
        realAdd (realMul d0 d0) (realMul (realSub d0 d1) (realSub d0 d1)) ≈ᵣ
        cmoDot 2 d (fun i =>
          realSub (mnaPassiveCurrent twoNodeFloatingInteriorNet u i)
            (mnaPassiveCurrent twoNodeFloatingInteriorNet w i)) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => (u cmoFin2Zero).seq m | 1 => (u cmoFin2One).seq m
            | 2 => (w cmoFin2Zero).seq m | _ => (w cmoFin2One).seq m)
          cmoPoincareDissLhsP cmoPoincareDissRhsP cmoPoincareDiss_norm_eq)
    exact realLe_congr (realEquiv_refl _) hDissExact hQuarterBound
  · intro gMin hgPos hAll
    have h1 : gMin ≤ᵣ realZero := hAll cmoFin2One
    obtain ⟨N, hN⟩ := h1 (2 * hgPos.idx + 1)
    let m := natMax hgPos.start N
    have hLo : invSucc hgPos.idx ≤ gMin.seq m := hgPos.bound m (le_natMax_left _ _)
    have hHi : gMin.seq m ≤ 0 + invSucc (2 * hgPos.idx + 1) := hN m (le_natMax_right _ _)
    rw [zero_add] at hHi
    have hLe : invSucc hgPos.idx ≤ invSucc (2 * hgPos.idx + 1) := _root_.AxiomaticCircuits.cdi_rat_le_trans hLo hHi
    have hDouble := invSucc_add_invSucc_eq hgPos.idx
    have hPos : 0 < invSucc (2 * hgPos.idx + 1) := invSucc_pos (2 * hgPos.idx + 1)
    have hLt : invSucc (2 * hgPos.idx + 1) < invSucc hgPos.idx := by
      rw [← hDouble]
      have htmp := OrderedField.add_lt_add_left hPos (invSucc (2 * hgPos.idx + 1))
      rw [add_zero] at htmp
      exact htmp
    cases (OrderedField.le_def _ _).mp hLe with
    | inl hlt2 => exact OrderedField.lt_irrefl _ (OrderedField.lt_trans hLt hlt2)
    | inr heq2 => exact OrderedField.lt_irrefl _ (heq2 ▸ hLt)


/-! ## Section 9: Constructive `C^3 ⟹ O(h^2)` Peano/FTC Taylor Consistency Bridge & Non-Trivial Witnesses -/

/-- Strictly positive length witness for the unit parameter interval `[realZero, realOne]`. -/
def cmoUnitIntervalPos : RealPos (realSub realOne realZero) :=
  realZero_lt_one

def cmoQuarter : CauchyReal := realMul cmoHalf cmoHalf
def cmoEighth : CauchyReal := realMul cmoHalf cmoQuarter

private theorem cmoQuarter_nonneg : realZero ≤ᵣ cmoQuarter :=
  realMul_nonneg cmoHalf_nonneg cmoHalf_nonneg

private theorem cmoEighth_nonneg : realZero ≤ᵣ cmoEighth :=
  realMul_nonneg cmoHalf_nonneg cmoQuarter_nonneg

/-- Affine pullback of `HasUniformDeriv f f' t0 t1 ω` along `s ↦ tm + c · s` on `[0, 1]`. -/
private theorem cmo_hasUniformDeriv_affine
    {f f' : CauchyReal → CauchyReal} {t0 t1 tm c : CauchyReal} {ω : Nat → Nat}
    (hd : HasUniformDeriv f f' t0 t1 ω)
    (hMaps : ∀ s : CauchyReal, realZero ≤ᵣ s → s ≤ᵣ realOne →
      t0 ≤ᵣ realAdd tm (realMul c s) ∧ realAdd tm (realMul c s) ≤ᵣ t1) :
    let Bc := realBound c
    let kScaled := fun k : Nat => (Bc + 1) * (k + 1) - 1
    HasUniformDeriv
      (fun s => f (realAdd tm (realMul c s)))
      (fun s => realMul c (f' (realAdd tm (realMul c s))))
      realZero realOne
      (fun k => (Bc + 1) * (ω (kScaled k) + 1) - 1) := by
  intro Bc kScaled k s1 s2 hs10 hs11 hs20 hs21 hds
  let x := realAdd tm (realMul c s1)
  let y := realAdd tm (realMul c s2)
  have hx := hMaps s1 hs10 hs11
  have hy := hMaps s2 hs20 hs21
  have hcLe : realAbs c ≤ᵣ realOfNat (Bc + 1) :=
    realLe_trans (realAbs_le_realBound c) (cmo_realOfNat_le_mono (Nat.le_succ Bc))
  have hyxId : realSub y x ≈ᵣ realMul c (realSub s2 s1) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq
        (fun r => match r with
          | 0 => tm.seq n | 1 => c.seq n | 2 => s1.seq n | _ => s2.seq n)
        (.sub (.add (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 3)))
              (.add (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 2))))
        (.mul (cmoPVar 1) (.sub (cmoPVar 3) (cmoPVar 2))) rfl)
  have hAbsYx : realAbs (realSub y x) ≈ᵣ realMul (realAbs c) (realAbs (realSub s2 s1)) :=
    realEquiv_trans (realAbs_congr hyxId) (_root_.AxiomaticCircuits.realAbs_mul c (realSub s2 s1))
  have hAbsDsNn : realZero ≤ᵣ realAbs (realSub s2 s1) :=
    cmo_realLe_of_seq_le (fun _ => ratAbs_nonneg _)
  have hYxLeBc : realAbs (realSub y x) ≤ᵣ realMul (realOfNat (Bc + 1)) (realAbs (realSub s2 s1)) :=
    realLe_congr (realEquiv_symm hAbsYx) (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_right hAbsDsNn hcLe)
  have hYxMod : realAbs (realSub y x) ≤ᵣ realOfRat (invSucc (ω (kScaled k))) :=
    realLe_trans hYxLeBc
      (realLe_congr (realEquiv_refl _)
        (cmo_realOfNat_succ_mul_invSucc_cancel Bc (ω (kScaled k)))
        (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg (Bc + 1)) hds))
  have hEst := hd (kScaled k) x y hx.1 hx.2 hy.1 hy.2 hYxMod
  have hRemId :
      realSub (realSub (f y) (f x)) (realMul (realMul c (f' x)) (realSub s2 s1)) ≈ᵣ
      realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x)) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq
        (fun r => match r with
          | 0 => (f y).seq n | 1 => (f x).seq n | 2 => (f' x).seq n
          | 3 => tm.seq n | 4 => c.seq n | 5 => s1.seq n | _ => s2.seq n)
        (.sub (.sub (cmoPVar 0) (cmoPVar 1))
              (.mul (.mul (cmoPVar 4) (cmoPVar 2)) (.sub (cmoPVar 6) (cmoPVar 5))))
        (.sub (.sub (cmoPVar 0) (cmoPVar 1))
              (.mul (cmoPVar 2)
                    (.sub (.add (cmoPVar 3) (.mul (cmoPVar 4) (cmoPVar 6)))
                          (.add (cmoPVar 3) (.mul (cmoPVar 4) (cmoPVar 5)))))) rfl)
  have hRhsLe :
      realMul (realOfRat (invSucc (kScaled k))) (realAbs (realSub y x)) ≤ᵣ
      realMul (realOfRat (invSucc k)) (realAbs (realSub s2 s1)) := by
    have h1 := realMul_le_mul_of_nonneg_left (realOfRat_invSucc_nonneg (kScaled k)) hYxLeBc
    have hAssoc :
        realMul (realOfRat (invSucc (kScaled k)))
          (realMul (realOfNat (Bc + 1)) (realAbs (realSub s2 s1))) ≈ᵣ
        realMul (realMul (realOfNat (Bc + 1)) (realOfRat (invSucc (kScaled k))))
          (realAbs (realSub s2 s1)) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun r => match r with
            | 0 => (realOfRat (invSucc (kScaled k))).seq n
            | 1 => (realOfNat (Bc + 1)).seq n
            | _ => (realAbs (realSub s2 s1)).seq n)
          (.mul (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 2)))
          (.mul (.mul (cmoPVar 1) (cmoPVar 0)) (cmoPVar 2)) rfl)
    exact realLe_congr (realEquiv_refl _)
      (realMul_congr (cmo_realOfNat_succ_mul_invSucc_cancel Bc k) (realEquiv_refl _))
      (realLe_congr (realEquiv_refl _) hAssoc h1)
  exact realLe_trans
    (realLe_of_equiv (realAbs_congr hRemId))
    (realLe_trans hEst hRhsLe)

private theorem cmo_midpoint_rays_in_interval
    {t0 t1 tn tn1 tm h : CauchyReal}
    (hh : realZero ≤ᵣ h)
    (ht0 : t0 ≤ᵣ tn)
    (ht1 : tn1 ≤ᵣ t1)
    (htn1 : tn1 ≈ᵣ realAdd tn h)
    (htm : tm ≈ᵣ realAdd tn (realMul cmoHalf h)) :
    let η := realMul cmoHalf h
    (realAdd tm η ≈ᵣ tn1) ∧
    (realAdd tm (realNeg η) ≈ᵣ tn) ∧
    (∀ s : CauchyReal, realZero ≤ᵣ s → s ≤ᵣ realOne →
      t0 ≤ᵣ realAdd tm (realMul η s) ∧ realAdd tm (realMul η s) ≤ᵣ t1) ∧
    (∀ s : CauchyReal, realZero ≤ᵣ s → s ≤ᵣ realOne →
      t0 ≤ᵣ realAdd tm (realMul (realNeg η) s) ∧ realAdd tm (realMul (realNeg η) s) ≤ᵣ t1) := by
  intro η
  have hηNn : realZero ≤ᵣ η := realMul_nonneg cmoHalf_nonneg hh
  have hTwoη : realAdd η η ≈ᵣ h :=
    realEquiv_trans (cmo_double_as_two_prod η)
      (realEquiv_trans (realEquiv_symm (realMul_assoc cmoTwo cmoHalf h))
        (realEquiv_trans (realMul_congr cmoTwo_mul_half (realEquiv_refl h)) (realOne_mul h)))
  have hPlusEnd : realAdd tm η ≈ᵣ tn1 :=
    realEquiv_trans (realAdd_congr htm (realEquiv_refl η))
      (realEquiv_trans (realAdd_assoc tn η η)
        (realEquiv_trans (realAdd_congr (realEquiv_refl tn) hTwoη) (realEquiv_symm htn1)))
  have hMinusEnd : realAdd tm (realNeg η) ≈ᵣ tn :=
    realEquiv_trans (realAdd_congr htm (realEquiv_refl (realNeg η)))
      (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun k => match k with | 0 => tn.seq n | _ => η.seq n)
          (.add (.add (cmoPVar 0) (cmoPVar 1)) (.neg (cmoPVar 1)))
          (cmoPVar 0) rfl))
  have htnLeTm : tn ≤ᵣ tm :=
    realLe_congr (realAdd_zero tn) (realEquiv_symm htm) (realAdd_le_add (realLe_refl tn) hηNn)
  have htmLeTn1 : tm ≤ᵣ tn1 :=
    realLe_congr (realAdd_zero tm) hPlusEnd (realAdd_le_add (realLe_refl tm) hηNn)
  refine ⟨hPlusEnd, hMinusEnd, ?_, ?_⟩
  · intro s hs0 hs1
    have h0le : realZero ≤ᵣ realMul η s := realMul_nonneg hηNn hs0
    have hleη : realMul η s ≤ᵣ η :=
      realLe_congr (realEquiv_refl _) (realMul_one η) (realMul_le_mul_of_nonneg_left hηNn hs1)
    have hLo : t0 ≤ᵣ realAdd tm (realMul η s) :=
      realLe_trans (realLe_trans ht0 htnLeTm)
        (realLe_congr (realAdd_zero tm) (realEquiv_refl _) (realAdd_le_add (realLe_refl tm) h0le))
    have hHi : realAdd tm (realMul η s) ≤ᵣ t1 :=
      realLe_trans
        (realLe_congr (realEquiv_refl _) hPlusEnd (realAdd_le_add (realLe_refl tm) hleη))
        ht1
    exact ⟨hLo, hHi⟩
  · intro s hs0 hs1
    have h0le : realZero ≤ᵣ realMul η s := realMul_nonneg hηNn hs0
    have hleη : realMul η s ≤ᵣ η :=
      realLe_congr (realEquiv_refl _) (realMul_one η) (realMul_le_mul_of_nonneg_left hηNn hs1)
    have hEqSub : realAdd tm (realMul (realNeg η) s) ≈ᵣ realSub tm (realMul η s) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with | 0 => tm.seq n | 1 => η.seq n | _ => s.seq n)
          (.add (cmoPVar 0) (.mul (.neg (cmoPVar 1)) (cmoPVar 2)))
          (.sub (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 2))) rfl)
    have hLo : t0 ≤ᵣ realAdd tm (realMul (realNeg η) s) := by
      have hNegLe : realNeg η ≤ᵣ realNeg (realMul η s) := by
        have hSub := realSub_nonneg_of_realLe hleη
        have hId : realSub η (realMul η s) ≈ᵣ realSub (realNeg (realMul η s)) (realNeg η) :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq (fun k => match k with | 0 => η.seq n | _ => (realMul η s).seq n)
              (.sub (cmoPVar 0) (cmoPVar 1))
              (.sub (.neg (cmoPVar 1)) (.neg (cmoPVar 0))) rfl)
        exact realLe_of_realSub_nonneg (realLe_congr (realEquiv_refl realZero) hId hSub)
      exact realLe_trans ht0
        (realLe_congr hMinusEnd (realEquiv_symm hEqSub)
          (realAdd_le_add (realLe_refl tm) hNegLe))
    have hHi : realAdd tm (realMul (realNeg η) s) ≤ᵣ t1 := by
      have hNegLe0 : realNeg (realMul η s) ≤ᵣ realZero :=
        realLe_congr (realZero_add _) (realAdd_neg_cancel _)
          (realAdd_le_add h0le (realLe_refl _))
      exact realLe_trans
        (realLe_congr (realEquiv_symm hEqSub) (realAdd_zero tm)
          (realAdd_le_add (realLe_refl tm) hNegLe0))
        (realLe_trans htmLeTn1 ht1)
    exact ⟨hLo, hHi⟩

private def cmoPeanoKLhsP : AlgebraStd.PolyExpr :=
  let half := cmoPVar 0
  let eta := cmoPVar 1
  let s := cmoPVar 2
  let f1p := cmoPVar 3
  let f1m := cmoPVar 4
  let f2p := cmoPVar 5
  let f2m := cmoPVar 6
  let oneSubS := AlgebraStd.PolyExpr.sub cmoPOne s
  .add (.mul half (.add (.mul eta f1p) (.mul (.neg eta) f1m)))
       (.mul (.mul half eta)
             (.add (.mul (.sub cmoPZero cmoPOne) (.sub f1p f1m))
                   (.mul oneSubS (.sub (.mul eta f2p) (.mul (.neg eta) f2m)))))

private def cmoPeanoKRhsP : AlgebraStd.PolyExpr :=
  let half := cmoPVar 0
  let eta := cmoPVar 1
  let s := cmoPVar 2
  let f2p := cmoPVar 5
  let f2m := cmoPVar 6
  .mul (.mul half (.mul eta eta)) (.mul (.sub cmoPOne s) (.add f2p f2m))

private theorem cmoPeanoK_norm_eq :
    AlgebraStd.normalizePoly cmoPeanoKLhsP = AlgebraStd.normalizePoly cmoPeanoKRhsP := rfl

private def cmoPeanoKBoundLhsP : AlgebraStd.PolyExpr :=
  .mul (.mul (cmoPVar 0) (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 0) (cmoPVar 1))))
       (.mul cmoPTwo (cmoPVar 2))

private def cmoPeanoKBoundRhsP : AlgebraStd.PolyExpr :=
  .mul (.mul cmoPTwo (cmoPVar 0))
       (.mul (.mul (.mul (cmoPVar 0) (cmoPVar 0)) (cmoPVar 2))
             (.mul (cmoPVar 1) (cmoPVar 1)))

private theorem cmoPeanoKBound_norm_eq :
    AlgebraStd.normalizePoly cmoPeanoKBoundLhsP =
      AlgebraStd.normalizePoly cmoPeanoKBoundRhsP := rfl

private def cmoPeanoH2LhsP : AlgebraStd.PolyExpr :=
  -- Fraction-free doubled Peano kernel H2(s):
  -- 0 => eta, 1 => s, 2 => f1p, 3 => f1m, 4 => f2p, 5 => f2m, 6 => f3p, 7 => f3m
  let eta := cmoPVar 0
  let s := cmoPVar 1
  let f1p := cmoPVar 2
  let f1m := cmoPVar 3
  let f2p := cmoPVar 4
  let f2m := cmoPVar 5
  let f3p := cmoPVar 6
  let f3m := cmoPVar 7
  let u := AlgebraStd.PolyExpr.sub cmoPOne s
  let du := AlgebraStd.PolyExpr.sub cmoPZero cmoPOne
  let d1 := AlgebraStd.PolyExpr.mul cmoPTwo (.sub (.mul eta f1p) (.mul (.neg eta) f1m))
  let d2 := AlgebraStd.PolyExpr.mul (.mul cmoPTwo eta)
    (.add (.mul du (.add f1p f1m))
          (.mul u (.add (.mul eta f2p) (.mul (.neg eta) f2m))))
  let d3 := AlgebraStd.PolyExpr.mul (.mul eta eta)
    (.add (.mul (.mul (.add u u) du) (.sub f2p f2m))
          (.mul (.mul u u) (.sub (.mul eta f3p) (.mul (.neg eta) f3m))))
  .add (.add d1 d2) d3

private def cmoPeanoH2RhsP : AlgebraStd.PolyExpr :=
  let eta := cmoPVar 0
  let s := cmoPVar 1
  let f3p := cmoPVar 6
  let f3m := cmoPVar 7
  let u := AlgebraStd.PolyExpr.sub cmoPOne s
  .mul (.mul eta (.mul eta eta)) (.mul (.mul u u) (.add f3p f3m))

private theorem cmoPeanoH2_norm_eq :
    AlgebraStd.normalizePoly cmoPeanoH2LhsP = AlgebraStd.normalizePoly cmoPeanoH2RhsP := rfl

private def cmoPeanoH2BoundLhsP : AlgebraStd.PolyExpr :=
  -- 0 => half, 1 => h, 2 => B3:  half * ((eta * (eta * eta)) * (2 * B3)) = (2 * half) * ((eighth * B3) * (h * (h * h)))
  let half := cmoPVar 0
  let h := cmoPVar 1
  let b3 := cmoPVar 2
  let eta := AlgebraStd.PolyExpr.mul half h
  .mul half (.mul (.mul eta (.mul eta eta)) (.mul cmoPTwo b3))

private def cmoPeanoH2BoundRhsP : AlgebraStd.PolyExpr :=
  let half := cmoPVar 0
  let h := cmoPVar 1
  let b3 := cmoPVar 2
  let eighth := AlgebraStd.PolyExpr.mul half (.mul half half)
  .mul (.mul cmoPTwo half) (.mul (.mul eighth b3) (.mul h (.mul h h)))

private theorem cmoPeanoH2Bound_norm_eq :
    AlgebraStd.normalizePoly cmoPeanoH2BoundLhsP =
      AlgebraStd.normalizePoly cmoPeanoH2BoundRhsP := rfl

/-- **Constructive `C^2` Peano-Kernel / FTC Midpoint State-Average Error Bound**:
    For any `C^2` function on `[t0, t1]` (`HasUniformDeriv f f1`, `HasUniformDeriv f1 f2`)
    with `|f2(t)| ≤ᵣ B2` and non-negative step `h ≥ᵣ 0` (`tn1 ≈ᵣ tn + h`, `tm ≈ᵣ tn + h/2`),
    `|(1/2)(f(tn1) + f(tn)) - f(tm)| ≤ᵣ (1/4) B2 h^2`. -/
theorem cmo_c2_midpoint_avg_error_ftc
    {f f1 f2 : CauchyReal → CauchyReal}
    {t0 t1 tn tn1 tm h B2 : CauchyReal}
    {ω1 ω2 : Nat → Nat}
    (hh : realZero ≤ᵣ h)
    (ht0 : t0 ≤ᵣ tn)
    (ht1 : tn1 ≤ᵣ t1)
    (htn1 : tn1 ≈ᵣ realAdd tn h)
    (htm : tm ≈ᵣ realAdd tn (realMul cmoHalf h))
    (hd1 : HasUniformDeriv f f1 t0 t1 ω1)
    (hd2 : HasUniformDeriv f1 f2 t0 t1 ω2)
    (hB2 : ∀ t : CauchyReal, t0 ≤ᵣ t → t ≤ᵣ t1 → realAbs (f2 t) ≤ᵣ B2) :
    realAbs (realSub (realMul cmoHalf (realAdd (f tn1) (f tn))) (f tm)) ≤ᵣ
      realMul (realMul cmoQuarter B2) (realMul h h) := by
  let η := realMul cmoHalf h
  have hRays := cmo_midpoint_rays_in_interval hh ht0 ht1 htn1 htm
  let φp : CauchyReal → CauchyReal := fun s => realAdd tm (realMul η s)
  let φm : CauchyReal → CauchyReal := fun s => realAdd tm (realMul (realNeg η) s)
  have hfp := cmo_hasUniformDeriv_affine hd1 hRays.2.2.1
  have hfm := cmo_hasUniformDeriv_affine hd1 hRays.2.2.2
  have hf1p := cmo_hasUniformDeriv_affine hd2 hRays.2.2.1
  have hf1m := cmo_hasUniformDeriv_affine hd2 hRays.2.2.2
  have hOneSubS := hasUniformDeriv_sub
    (hasUniformDeriv_const realOne realZero realOne)
    (hasUniformDeriv_id realZero realOne)
  have hTerm1 := hasUniformDeriv_scale cmoHalf (hasUniformDeriv_add hfp hfm)
  have hTerm2 := hasUniformDeriv_scale (realMul cmoHalf η)
    (hasUniformDeriv_mul_auto cmoUnitIntervalPos hOneSubS (hasUniformDeriv_sub hf1p hf1m))
  let K : CauchyReal → CauchyReal := fun s =>
    realAdd
      (realMul cmoHalf (realAdd (f (φp s)) (f (φm s))))
      (realMul (realMul cmoHalf η)
        (realMul (realSub realOne s) (realSub (f1 (φp s)) (f1 (φm s)))))
  let K' : CauchyReal → CauchyReal := fun s =>
    realMul (realMul cmoHalf (realMul η η))
      (realMul (realSub realOne s) (realAdd (f2 (φp s)) (f2 (φm s))))
  have hRawK := hasUniformDeriv_add hTerm1 hTerm2
  have hDerivK : HasUniformDeriv K K' realZero realOne _ :=
    hasUniformDeriv_congr
      (fun _ _ _ => realEquiv_refl _)
      (fun s _ _ =>
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => cmoHalf.seq n | 1 => η.seq n | 2 => s.seq n
              | 3 => (f1 (φp s)).seq n | 4 => (f1 (φm s)).seq n
              | 5 => (f2 (φp s)).seq n | _ => (f2 (φm s)).seq n)
            cmoPeanoKLhsP cmoPeanoKRhsP cmoPeanoK_norm_eq))
      hRawK
  have hFtc := ftc_constructive_of_pos _root_.AxiomaticCircuits.shared_754_realZero_le_one cmoUnitIntervalPos hDerivK
  have htnIn : t0 ≤ᵣ tn ∧ tn ≤ᵣ t1 := by
    have h0 := hRays.2.2.2 realOne _root_.AxiomaticCircuits.shared_754_realZero_le_one (realLe_refl realOne)
    have hEq1 : realAdd tm (realMul (realNeg η) realOne) ≈ᵣ tn :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_one _)) hRays.2.1
    exact ⟨ht0, realLe_congr hEq1 (realEquiv_refl t1) h0.2⟩
  have htn1In : t0 ≤ᵣ tn1 ∧ tn1 ≤ᵣ t1 := by
    have h0 := hRays.2.2.1 realOne _root_.AxiomaticCircuits.shared_754_realZero_le_one (realLe_refl realOne)
    have hEq1 : realAdd tm (realMul η realOne) ≈ᵣ tn1 :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_one η)) hRays.1
    exact ⟨realLe_congr (realEquiv_refl t0) hEq1 h0.1, ht1⟩
  have htmIn : t0 ≤ᵣ tm ∧ tm ≤ᵣ t1 := by
    have h0 := hRays.2.2.1 realZero (realLe_refl realZero) _root_.AxiomaticCircuits.shared_754_realZero_le_one
    have hEq0 : realAdd tm (realMul η realZero) ≈ᵣ tm :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_zero_right η)) (realAdd_zero tm)
    exact ⟨realLe_congr (realEquiv_refl t0) hEq0 h0.1, realLe_congr hEq0 (realEquiv_refl t1) h0.2⟩
  have hK1 : K realOne ≈ᵣ realMul cmoHalf (realAdd (f tn1) (f tn)) := by
    have hp1In := hRays.2.2.1 realOne _root_.AxiomaticCircuits.shared_754_realZero_le_one (realLe_refl realOne)
    have hm1In := hRays.2.2.2 realOne _root_.AxiomaticCircuits.shared_754_realZero_le_one (realLe_refl realOne)
    have hp1Eq : φp realOne ≈ᵣ tn1 :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_one η)) hRays.1
    have hm1Eq : φm realOne ≈ᵣ tn :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_one _)) hRays.2.1
    have hfp1 : f (φp realOne) ≈ᵣ f tn1 :=
      hasUniformDeriv_eval_congr hd1 hp1In.1 hp1In.2 htn1In.1 htn1In.2 hp1Eq
    have hfm1 : f (φm realOne) ≈ᵣ f tn :=
      hasUniformDeriv_eval_congr hd1 hm1In.1 hm1In.2 htnIn.1 htnIn.2 hm1Eq
    have hZeroTail :
        realMul (realMul cmoHalf η)
          (realMul (realSub realOne realOne) (realSub (f1 (φp realOne)) (f1 (φm realOne)))) ≈ᵣ
        realZero :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => (realMul cmoHalf η).seq n
            | _ => (realSub (f1 (φp realOne)) (f1 (φm realOne))).seq n)
          (.mul (cmoPVar 0) (.mul (.sub cmoPOne cmoPOne) (cmoPVar 1)))
          cmoPZero rfl)
    exact realEquiv_trans
      (realAdd_congr
        (realMul_congr (realEquiv_refl cmoHalf) (realAdd_congr hfp1 hfm1))
        hZeroTail)
      (realAdd_zero _)
  have hK0 : K realZero ≈ᵣ f tm := by
    have hp0In := hRays.2.2.1 realZero (realLe_refl realZero) _root_.AxiomaticCircuits.shared_754_realZero_le_one
    have hm0In := hRays.2.2.2 realZero (realLe_refl realZero) _root_.AxiomaticCircuits.shared_754_realZero_le_one
    have hp0Eq : φp realZero ≈ᵣ tm :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_zero_right η)) (realAdd_zero tm)
    have hm0Eq : φm realZero ≈ᵣ tm :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_zero_right _)) (realAdd_zero tm)
    have hfp0 : f (φp realZero) ≈ᵣ f tm :=
      hasUniformDeriv_eval_congr hd1 hp0In.1 hp0In.2 htmIn.1 htmIn.2 hp0Eq
    have hfm0 : f (φm realZero) ≈ᵣ f tm :=
      hasUniformDeriv_eval_congr hd1 hm0In.1 hm0In.2 htmIn.1 htmIn.2 hm0Eq
    have hf1p0 : f1 (φp realZero) ≈ᵣ f1 tm :=
      hasUniformDeriv_eval_congr hd2 hp0In.1 hp0In.2 htmIn.1 htmIn.2 hp0Eq
    have hf1m0 : f1 (φm realZero) ≈ᵣ f1 tm :=
      hasUniformDeriv_eval_congr hd2 hm0In.1 hm0In.2 htmIn.1 htmIn.2 hm0Eq
    have hSub0 : realSub (f1 (φp realZero)) (f1 (φm realZero)) ≈ᵣ realZero :=
      realEquiv_trans (realSub_congr hf1p0 hf1m0) (realSub_self (f1 tm))
    have hTail0 :
        realMul (realMul cmoHalf η)
          (realMul (realSub realOne realZero) (realSub (f1 (φp realZero)) (f1 (φm realZero)))) ≈ᵣ
        realZero :=
      realEquiv_trans
        (realMul_congr (realEquiv_refl _)
          (realEquiv_trans (realMul_congr (realEquiv_refl _) hSub0) (realMul_zero_right _)))
        (realMul_zero_right _)
    exact realEquiv_trans
      (realAdd_congr
        (realEquiv_trans
          (realMul_congr (realEquiv_refl cmoHalf) (realAdd_congr hfp0 hfm0))
          (cmo_half_mul_double (f tm)))
        hTail0)
      (realAdd_zero (f tm))
  have hB2Nn : realZero ≤ᵣ B2 :=
    realLe_trans (@cmo_realLe_of_seq_le realZero (realAbs (f2 tm)) (fun n => ratAbs_nonneg ((f2 tm).seq n)))
      (hB2 tm htmIn.1 htmIn.2)
  let M := realMul (realMul cmoQuarter B2) (realMul h h)
  have hK'Bound : ∀ s : CauchyReal, realZero ≤ᵣ s → s ≤ᵣ realOne → realAbs (K' s) ≤ᵣ M := by
    intro s hs0 hs1
    have hpIn := hRays.2.2.1 s hs0 hs1
    have hmIn := hRays.2.2.2 s hs0 hs1
    have h1sNn : realZero ≤ᵣ realSub realOne s := realSub_nonneg_of_realLe hs1
    have h1sLe1 : realSub realOne s ≤ᵣ realOne := by
      have hNegLe0 : realNeg s ≤ᵣ realZero :=
        realLe_congr (realZero_add _) (realAdd_neg_cancel s) (realAdd_le_add hs0 (realLe_refl _))
      exact realLe_congr (realEquiv_refl _) (realAdd_zero realOne)
        (realAdd_le_add (realLe_refl realOne) hNegLe0)
    have hCoeffNn : realZero ≤ᵣ realMul (realMul cmoHalf (realMul η η)) (realSub realOne s) :=
      realMul_nonneg (realMul_nonneg cmoHalf_nonneg (realSq_nonneg η)) h1sNn
    have hCoeffLe :
        realMul (realMul cmoHalf (realMul η η)) (realSub realOne s) ≤ᵣ
        realMul cmoHalf (realMul η η) :=
      realLe_congr (realEquiv_refl _) (realMul_one _)
        (realMul_le_mul_of_nonneg_left (realMul_nonneg cmoHalf_nonneg (realSq_nonneg η)) h1sLe1)
    have hAbsSplit :
        realAbs (K' s) ≈ᵣ
          realMul (realMul (realMul cmoHalf (realMul η η)) (realSub realOne s))
            (realAbs (realAdd (f2 (φp s)) (f2 (φm s)))) :=
      realEquiv_trans
        (realAbs_congr
          (realEquiv_symm (realMul_assoc (realMul cmoHalf (realMul η η)) (realSub realOne s) _)))
        (realEquiv_trans (_root_.AxiomaticCircuits.realAbs_mul _ _)
          (realMul_congr (realAbs_of_nonneg hCoeffNn) (realEquiv_refl _)))
    have hSumF2 :
        realAbs (realAdd (f2 (φp s)) (f2 (φm s))) ≤ᵣ realMul cmoTwo B2 :=
      realLe_trans (realAbs_add_le _ _)
        (realLe_congr (realEquiv_refl _) (cmo_double_as_two_prod B2)
          (realAdd_le_add (hB2 (φp s) hpIn.1 hpIn.2) (hB2 (φm s) hmIn.1 hmIn.2)))
    have hProdLe :
        realMul (realMul (realMul cmoHalf (realMul η η)) (realSub realOne s))
          (realAbs (realAdd (f2 (φp s)) (f2 (φm s)))) ≤ᵣ
        realMul (realMul cmoHalf (realMul η η)) (realMul cmoTwo B2) :=
      realLe_trans
        (realMul_le_mul_of_nonneg_left hCoeffNn hSumF2)
        (realMul_le_mul_of_nonneg_right (realMul_nonneg cmoTwo_nonneg hB2Nn) hCoeffLe)
    have hCancelTwo :
        realMul (realMul cmoHalf (realMul η η)) (realMul cmoTwo B2) ≈ᵣ M := by
      have hStep1 :
          realMul (realMul cmoHalf (realMul η η)) (realMul cmoTwo B2) ≈ᵣ
          realMul (realMul cmoTwo cmoHalf) M :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun k => match k with | 0 => cmoHalf.seq n | 1 => h.seq n | _ => B2.seq n)
            cmoPeanoKBoundLhsP cmoPeanoKBoundRhsP cmoPeanoKBound_norm_eq)
      exact realEquiv_trans hStep1
        (realEquiv_trans (realMul_congr cmoTwo_mul_half (realEquiv_refl M)) (realOne_mul M))
    exact realLe_trans (realLe_of_equiv hAbsSplit)
      (realLe_congr (realEquiv_refl _) hCancelTwo hProdLe)
  have hIntLe := constructiveIntegral_abs_le _root_.AxiomaticCircuits.shared_754_realZero_le_one
    (hasUniformDeriv_imp_deriv_uniformlyContinuousOn cmoUnitIntervalPos hDerivK)
    hK'Bound
  have hLhsEq :
      realAbs (constructiveIntegral K' realZero realOne _root_.AxiomaticCircuits.shared_754_realZero_le_one
        (hasUniformDeriv_imp_deriv_uniformlyContinuousOn cmoUnitIntervalPos hDerivK)) ≈ᵣ
      realAbs (realSub (realMul cmoHalf (realAdd (f tn1) (f tn))) (f tm)) :=
    realAbs_congr (realEquiv_trans hFtc (realSub_congr hK1 hK0))
  have hRhsEq : realMul M (realSub realOne realZero) ≈ᵣ M :=
    realEquiv_trans (realMul_congr (realEquiv_refl M) (realSub_zero realOne)) (realMul_one M)
  exact realLe_congr hLhsEq hRhsEq hIntLe

/-- **Constructive `C^3` Peano-Kernel / FTC Midpoint Derivative Error Bound**:
    For any `C^3` function on `[t0, t1]` (`f, f1, f2, f3`) with `|f3(t)| ≤ᵣ B3` and
    non-negative step `h ≥ᵣ 0` (`tn1 ≈ᵣ tn + h`, `tm ≈ᵣ tn + h/2`),
    `|(f(tn1) - f(tn)) - h f1(tm)| ≤ᵣ (1/8) B3 h^3`. -/
theorem cmo_c3_midpoint_deriv_error_ftc
    {f f1 f2 f3 : CauchyReal → CauchyReal}
    {t0 t1 tn tn1 tm h B3 : CauchyReal}
    {ω1 ω2 ω3 : Nat → Nat}
    (hh : realZero ≤ᵣ h)
    (ht0 : t0 ≤ᵣ tn)
    (ht1 : tn1 ≤ᵣ t1)
    (htn1 : tn1 ≈ᵣ realAdd tn h)
    (htm : tm ≈ᵣ realAdd tn (realMul cmoHalf h))
    (hd1 : HasUniformDeriv f f1 t0 t1 ω1)
    (hd2 : HasUniformDeriv f1 f2 t0 t1 ω2)
    (hd3 : HasUniformDeriv f2 f3 t0 t1 ω3)
    (hB3 : ∀ t : CauchyReal, t0 ≤ᵣ t → t ≤ᵣ t1 → realAbs (f3 t) ≤ᵣ B3) :
    realAbs (realSub (realSub (f tn1) (f tn)) (realMul h (f1 tm))) ≤ᵣ
      realMul (realMul cmoEighth B3) (realMul h (realMul h h)) := by
  let η := realMul cmoHalf h
  have hRays := cmo_midpoint_rays_in_interval hh ht0 ht1 htn1 htm
  let φp : CauchyReal → CauchyReal := fun s => realAdd tm (realMul η s)
  let φm : CauchyReal → CauchyReal := fun s => realAdd tm (realMul (realNeg η) s)
  have hfp := cmo_hasUniformDeriv_affine hd1 hRays.2.2.1
  have hfm := cmo_hasUniformDeriv_affine hd1 hRays.2.2.2
  have hf1p := cmo_hasUniformDeriv_affine hd2 hRays.2.2.1
  have hf1m := cmo_hasUniformDeriv_affine hd2 hRays.2.2.2
  have hf2p := cmo_hasUniformDeriv_affine hd3 hRays.2.2.1
  have hf2m := cmo_hasUniformDeriv_affine hd3 hRays.2.2.2
  have hOneSubS := hasUniformDeriv_sub
    (hasUniformDeriv_const realOne realZero realOne)
    (hasUniformDeriv_id realZero realOne)
  have hOneSubSSq := hasUniformDeriv_sq_auto cmoUnitIntervalPos hOneSubS
  have hT1 := hasUniformDeriv_scale cmoTwo (hasUniformDeriv_sub hfp hfm)
  have hT2 := hasUniformDeriv_scale (realMul cmoTwo η)
    (hasUniformDeriv_mul_auto cmoUnitIntervalPos hOneSubS (hasUniformDeriv_add hf1p hf1m))
  have hT3 := hasUniformDeriv_scale (realMul η η)
    (hasUniformDeriv_mul_auto cmoUnitIntervalPos hOneSubSSq (hasUniformDeriv_sub hf2p hf2m))
  let H2 : CauchyReal → CauchyReal := fun s =>
    realAdd
      (realAdd
        (realMul cmoTwo (realSub (f (φp s)) (f (φm s))))
        (realMul (realMul cmoTwo η)
          (realMul (realSub realOne s) (realAdd (f1 (φp s)) (f1 (φm s))))))
      (realMul (realMul η η)
        (realMul (realMul (realSub realOne s) (realSub realOne s))
          (realSub (f2 (φp s)) (f2 (φm s)))))
  let H2' : CauchyReal → CauchyReal := fun s =>
    realMul (realMul η (realMul η η))
      (realMul (realMul (realSub realOne s) (realSub realOne s))
        (realAdd (f3 (φp s)) (f3 (φm s))))
  have hRawH2 := hasUniformDeriv_add (hasUniformDeriv_add hT1 hT2) hT3
  have hDerivH2 : HasUniformDeriv H2 H2' realZero realOne _ :=
    hasUniformDeriv_congr
      (fun _ _ _ => realEquiv_refl _)
      (fun s _ _ =>
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => η.seq n | 1 => s.seq n
              | 2 => (f1 (φp s)).seq n | 3 => (f1 (φm s)).seq n
              | 4 => (f2 (φp s)).seq n | 5 => (f2 (φm s)).seq n
              | 6 => (f3 (φp s)).seq n | _ => (f3 (φm s)).seq n)
            cmoPeanoH2LhsP cmoPeanoH2RhsP cmoPeanoH2_norm_eq))
      hRawH2
  have hFtc := ftc_constructive_of_pos _root_.AxiomaticCircuits.shared_754_realZero_le_one cmoUnitIntervalPos hDerivH2
  have htnIn : t0 ≤ᵣ tn ∧ tn ≤ᵣ t1 := by
    have h0 := hRays.2.2.2 realOne _root_.AxiomaticCircuits.shared_754_realZero_le_one (realLe_refl realOne)
    have hEq1 : realAdd tm (realMul (realNeg η) realOne) ≈ᵣ tn :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_one _)) hRays.2.1
    exact ⟨ht0, realLe_congr hEq1 (realEquiv_refl t1) h0.2⟩
  have htn1In : t0 ≤ᵣ tn1 ∧ tn1 ≤ᵣ t1 := by
    have h0 := hRays.2.2.1 realOne _root_.AxiomaticCircuits.shared_754_realZero_le_one (realLe_refl realOne)
    have hEq1 : realAdd tm (realMul η realOne) ≈ᵣ tn1 :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_one η)) hRays.1
    exact ⟨realLe_congr (realEquiv_refl t0) hEq1 h0.1, ht1⟩
  have htmIn : t0 ≤ᵣ tm ∧ tm ≤ᵣ t1 := by
    have h0 := hRays.2.2.1 realZero (realLe_refl realZero) _root_.AxiomaticCircuits.shared_754_realZero_le_one
    have hEq0 : realAdd tm (realMul η realZero) ≈ᵣ tm :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_zero_right η)) (realAdd_zero tm)
    exact ⟨realLe_congr (realEquiv_refl t0) hEq0 h0.1, realLe_congr hEq0 (realEquiv_refl t1) h0.2⟩
  have hH2_1 : H2 realOne ≈ᵣ realMul cmoTwo (realSub (f tn1) (f tn)) := by
    have hp1In := hRays.2.2.1 realOne _root_.AxiomaticCircuits.shared_754_realZero_le_one (realLe_refl realOne)
    have hm1In := hRays.2.2.2 realOne _root_.AxiomaticCircuits.shared_754_realZero_le_one (realLe_refl realOne)
    have hp1Eq : φp realOne ≈ᵣ tn1 :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_one η)) hRays.1
    have hm1Eq : φm realOne ≈ᵣ tn :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_one _)) hRays.2.1
    have hfp1 : f (φp realOne) ≈ᵣ f tn1 :=
      hasUniformDeriv_eval_congr hd1 hp1In.1 hp1In.2 htn1In.1 htn1In.2 hp1Eq
    have hfm1 : f (φm realOne) ≈ᵣ f tn :=
      hasUniformDeriv_eval_congr hd1 hm1In.1 hm1In.2 htnIn.1 htnIn.2 hm1Eq
    have hSub1 :
        realMul cmoTwo (realSub (f (φp realOne)) (f (φm realOne))) ≈ᵣ
        realMul cmoTwo (realSub (f tn1) (f tn)) :=
      realMul_congr (realEquiv_refl cmoTwo) (realSub_congr hfp1 hfm1)
    have hZero2 :
        realMul (realMul cmoTwo η)
          (realMul (realSub realOne realOne) (realAdd (f1 (φp realOne)) (f1 (φm realOne)))) ≈ᵣ
        realZero :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => (realMul cmoTwo η).seq n
            | _ => (realAdd (f1 (φp realOne)) (f1 (φm realOne))).seq n)
          (.mul (cmoPVar 0) (.mul (.sub cmoPOne cmoPOne) (cmoPVar 1))) cmoPZero rfl)
    have hZero3 :
        realMul (realMul η η)
          (realMul (realMul (realSub realOne realOne) (realSub realOne realOne))
            (realSub (f2 (φp realOne)) (f2 (φm realOne)))) ≈ᵣ realZero :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => (realMul η η).seq n
            | _ => (realSub (f2 (φp realOne)) (f2 (φm realOne))).seq n)
          (.mul (cmoPVar 0) (.mul (.mul (.sub cmoPOne cmoPOne) (.sub cmoPOne cmoPOne)) (cmoPVar 1)))
          cmoPZero rfl)
    exact realEquiv_trans
      (realAdd_congr
        (realEquiv_trans (realAdd_congr hSub1 hZero2) (realAdd_zero _))
        hZero3)
      (realAdd_zero _)
  have hH2_0 : H2 realZero ≈ᵣ realMul cmoTwo (realMul h (f1 tm)) := by
    have hp0In := hRays.2.2.1 realZero (realLe_refl realZero) _root_.AxiomaticCircuits.shared_754_realZero_le_one
    have hm0In := hRays.2.2.2 realZero (realLe_refl realZero) _root_.AxiomaticCircuits.shared_754_realZero_le_one
    have hp0Eq : φp realZero ≈ᵣ tm :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_zero_right η)) (realAdd_zero tm)
    have hm0Eq : φm realZero ≈ᵣ tm :=
      realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_zero_right _)) (realAdd_zero tm)
    have hfp0 : f (φp realZero) ≈ᵣ f tm :=
      hasUniformDeriv_eval_congr hd1 hp0In.1 hp0In.2 htmIn.1 htmIn.2 hp0Eq
    have hfm0 : f (φm realZero) ≈ᵣ f tm :=
      hasUniformDeriv_eval_congr hd1 hm0In.1 hm0In.2 htmIn.1 htmIn.2 hm0Eq
    have hf1p0 : f1 (φp realZero) ≈ᵣ f1 tm :=
      hasUniformDeriv_eval_congr hd2 hp0In.1 hp0In.2 htmIn.1 htmIn.2 hp0Eq
    have hf1m0 : f1 (φm realZero) ≈ᵣ f1 tm :=
      hasUniformDeriv_eval_congr hd2 hm0In.1 hm0In.2 htmIn.1 htmIn.2 hm0Eq
    have hf2p0 : f2 (φp realZero) ≈ᵣ f2 tm :=
      hasUniformDeriv_eval_congr hd3 hp0In.1 hp0In.2 htmIn.1 htmIn.2 hp0Eq
    have hf2m0 : f2 (φm realZero) ≈ᵣ f2 tm :=
      hasUniformDeriv_eval_congr hd3 hm0In.1 hm0In.2 htmIn.1 htmIn.2 hm0Eq
    have hT1_0 : realMul cmoTwo (realSub (f (φp realZero)) (f (φm realZero))) ≈ᵣ realZero :=
      realEquiv_trans
        (realMul_congr (realEquiv_refl cmoTwo)
          (realEquiv_trans (realSub_congr hfp0 hfm0) (realSub_self (f tm))))
        (realMul_zero_right cmoTwo)
    have hT2_0 :
        realMul (realMul cmoTwo η)
          (realMul (realSub realOne realZero) (realAdd (f1 (φp realZero)) (f1 (φm realZero)))) ≈ᵣ
        realMul cmoTwo (realMul h (f1 tm)) := by
      have hMidEq :
          realMul (realMul cmoTwo η)
            (realMul (realSub realOne realZero) (realAdd (f1 (φp realZero)) (f1 (φm realZero)))) ≈ᵣ
          realMul (realMul cmoTwo cmoHalf) (realMul cmoTwo (realMul h (f1 tm))) :=
        realEquiv_trans
          (realMul_congr (realEquiv_refl _)
            (realMul_congr (realSub_zero realOne) (realAdd_congr hf1p0 hf1m0)))
          (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq
              (fun k => match k with | 0 => cmoHalf.seq n | 1 => h.seq n | _ => (f1 tm).seq n)
              (.mul (.mul cmoPTwo (.mul (cmoPVar 0) (cmoPVar 1)))
                    (.mul cmoPOne (.add (cmoPVar 2) (cmoPVar 2))))
              (.mul (.mul cmoPTwo (cmoPVar 0))
                    (.mul cmoPTwo (.mul (cmoPVar 1) (cmoPVar 2)))) rfl))
      exact realEquiv_trans hMidEq
        (realEquiv_trans (realMul_congr cmoTwo_mul_half (realEquiv_refl _)) (realOne_mul _))
    have hT3_0 :
        realMul (realMul η η)
          (realMul (realMul (realSub realOne realZero) (realSub realOne realZero))
            (realSub (f2 (φp realZero)) (f2 (φm realZero)))) ≈ᵣ realZero :=
      realEquiv_trans
        (realMul_congr (realEquiv_refl _)
          (realEquiv_trans
            (realMul_congr (realEquiv_refl _)
              (realEquiv_trans (realSub_congr hf2p0 hf2m0) (realSub_self (f2 tm))))
            (realMul_zero_right _)))
        (realMul_zero_right _)
    exact realEquiv_trans
      (realAdd_congr
        (realEquiv_trans (realAdd_congr hT1_0 hT2_0) (realZero_add _))
        hT3_0)
      (realAdd_zero _)
  have hB3Nn : realZero ≤ᵣ B3 :=
    realLe_trans (@cmo_realLe_of_seq_le realZero (realAbs (f3 tm)) (fun n => ratAbs_nonneg ((f3 tm).seq n)))
      (hB3 tm htmIn.1 htmIn.2)
  let cEta := realMul η (realMul η η)
  let M2 := realMul cEta (realMul cmoTwo B3)
  have hH2'Bound : ∀ s : CauchyReal, realZero ≤ᵣ s → s ≤ᵣ realOne → realAbs (H2' s) ≤ᵣ M2 := by
    intro s hs0 hs1
    have hpIn := hRays.2.2.1 s hs0 hs1
    have hmIn := hRays.2.2.2 s hs0 hs1
    have h1sNn : realZero ≤ᵣ realSub realOne s := realSub_nonneg_of_realLe hs1
    have h1sLe1 : realSub realOne s ≤ᵣ realOne := by
      have hNegLe0 : realNeg s ≤ᵣ realZero :=
        realLe_congr (realZero_add _) (realAdd_neg_cancel s) (realAdd_le_add hs0 (realLe_refl _))
      exact realLe_congr (realEquiv_refl _) (realAdd_zero realOne)
        (realAdd_le_add (realLe_refl realOne) hNegLe0)
    have h1sSqLe1 : realMul (realSub realOne s) (realSub realOne s) ≤ᵣ realOne :=
      realLe_congr (realEquiv_refl _) (realMul_one realOne)
        (cmo_sq_le_sq_of_nonneg h1sNn h1sLe1)
    have hcEtaNn : realZero ≤ᵣ cEta :=
      realMul_nonneg (realMul_nonneg cmoHalf_nonneg hh) (realSq_nonneg η)
    have hCoeffNn :
        realZero ≤ᵣ realMul cEta (realMul (realSub realOne s) (realSub realOne s)) :=
      realMul_nonneg hcEtaNn (realSq_nonneg (realSub realOne s))
    have hCoeffLe :
        realMul cEta (realMul (realSub realOne s) (realSub realOne s)) ≤ᵣ cEta :=
      realLe_congr (realEquiv_refl _) (realMul_one cEta)
        (realMul_le_mul_of_nonneg_left hcEtaNn h1sSqLe1)
    have hAbsSplit :
        realAbs (H2' s) ≈ᵣ
          realMul (realMul cEta (realMul (realSub realOne s) (realSub realOne s)))
            (realAbs (realAdd (f3 (φp s)) (f3 (φm s)))) :=
      realEquiv_trans
        (realAbs_congr (realEquiv_symm (realMul_assoc cEta _ _)))
        (realEquiv_trans (_root_.AxiomaticCircuits.realAbs_mul _ _)
          (realMul_congr (realAbs_of_nonneg hCoeffNn) (realEquiv_refl _)))
    have hSumF3 : realAbs (realAdd (f3 (φp s)) (f3 (φm s))) ≤ᵣ realMul cmoTwo B3 :=
      realLe_trans (realAbs_add_le _ _)
        (realLe_congr (realEquiv_refl _) (cmo_double_as_two_prod B3)
          (realAdd_le_add (hB3 (φp s) hpIn.1 hpIn.2) (hB3 (φm s) hmIn.1 hmIn.2)))
    have hProdLe :
        realMul (realMul cEta (realMul (realSub realOne s) (realSub realOne s)))
          (realAbs (realAdd (f3 (φp s)) (f3 (φm s)))) ≤ᵣ M2 :=
      realLe_trans
        (realMul_le_mul_of_nonneg_left hCoeffNn hSumF3)
        (realMul_le_mul_of_nonneg_right (realMul_nonneg cmoTwo_nonneg hB3Nn) hCoeffLe)
    exact realLe_trans (realLe_of_equiv hAbsSplit) hProdLe
  have hIntLe := constructiveIntegral_abs_le _root_.AxiomaticCircuits.shared_754_realZero_le_one
    (hasUniformDeriv_imp_deriv_uniformlyContinuousOn cmoUnitIntervalPos hDerivH2)
    hH2'Bound
  let target := realSub (realSub (f tn1) (f tn)) (realMul h (f1 tm))
  have hDoubleEq :
      realAbs (constructiveIntegral H2' realZero realOne _root_.AxiomaticCircuits.shared_754_realZero_le_one
        (hasUniformDeriv_imp_deriv_uniformlyContinuousOn cmoUnitIntervalPos hDerivH2)) ≈ᵣ
      realMul cmoTwo (realAbs target) :=
    realEquiv_trans
      (realAbs_congr
        (realEquiv_trans hFtc
          (realEquiv_trans (realSub_congr hH2_1 hH2_0)
            (realEquiv_symm (_root_.AxiomaticCircuits.cdi_realLeft_distrib_sub cmoTwo _ _)))))
      (realEquiv_trans (_root_.AxiomaticCircuits.realAbs_mul cmoTwo target)
        (realMul_congr (realAbs_of_nonneg cmoTwo_nonneg) (realEquiv_refl _)))
  have hDoubleBound : realMul cmoTwo (realAbs target) ≤ᵣ M2 :=
    realLe_congr hDoubleEq
      (realEquiv_trans (realMul_congr (realEquiv_refl M2) (realSub_zero realOne)) (realMul_one M2))
      hIntLe
  have hHalfLhs : realMul cmoHalf (realMul cmoTwo (realAbs target)) ≈ᵣ realAbs target :=
    realEquiv_trans (realEquiv_symm (realMul_assoc cmoHalf cmoTwo _))
      (realEquiv_trans
        (realMul_congr (realEquiv_trans (realMul_comm cmoHalf cmoTwo) cmoTwo_mul_half)
          (realEquiv_refl _))
        (realOne_mul _))
  let M := realMul (realMul cmoEighth B3) (realMul h (realMul h h))
  have hHalfRhs : realMul cmoHalf M2 ≈ᵣ M := by
    have hStep1 : realMul cmoHalf M2 ≈ᵣ realMul (realMul cmoTwo cmoHalf) M :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with | 0 => cmoHalf.seq n | 1 => h.seq n | _ => B3.seq n)
          cmoPeanoH2BoundLhsP cmoPeanoH2BoundRhsP cmoPeanoH2Bound_norm_eq)
    exact realEquiv_trans hStep1
      (realEquiv_trans (realMul_congr cmoTwo_mul_half (realEquiv_refl M)) (realOne_mul M))
  exact realLe_congr hHalfLhs hHalfRhs
    (realMul_le_mul_of_nonneg_left cmoHalf_nonneg hDoubleBound)

/-- Bound-free `C^3` continuum MNA trajectory predicate on `[t0, t1]` (`v, v^{(1)}, v^{(2)}, v^{(3)}`). -/
structure IsContinuumMnaC3SolutionOn {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal)
    (t0 t1 : CauchyReal)
    (ω1 ω2 ω3 : Fin V → Nat → Nat) : Prop where
  intervalOrd : t0 ≤ᵣ t1
  hasDeriv1 : ∀ i : Fin V, HasUniformDeriv (v i) (v1 i) t0 t1 (ω1 i)
  hasDeriv2 : ∀ i : Fin V, HasUniformDeriv (v1 i) (v2 i) t0 t1 (ω2 i)
  hasDeriv3 : ∀ i : Fin V, HasUniformDeriv (v2 i) (v3 i) t0 t1 (ω3 i)
  kclOde : ∀ (i : Fin V) (t : CauchyReal),
    t0 ≤ᵣ t → t ≤ᵣ t1 →
    realMul (net.cap i) (v1 i t) ≈ᵣ
      realSub (src i t) (mnaPassiveCurrent net (fun k => v k t) i)

def cmoGridTime (t0 h : CauchyReal) (n : Nat) : CauchyReal :=
  realAdd t0 (realMul (realOfNat n) h)

def cmoMidTime (t0 h : CauchyReal) (n : Nat) : CauchyReal :=
  realAdd (cmoGridTime t0 h n) (realMul cmoHalf h)

def cmoSampleSrcMid {V : Nat} (src : Fin V → CauchyReal → CauchyReal)
    (t0 h : CauchyReal) (n : Nat) (i : Fin V) : CauchyReal :=
  src i (cmoMidTime t0 h n)

def cmoSampleExactGrid {V : Nat} (v : Fin V → CauchyReal → CauchyReal)
    (t0 h : CauchyReal) (n : Nat) (i : Fin V) : CauchyReal :=
  v i (cmoGridTime t0 h n)

def cmoSampleExactMidAvg {V : Nat} (v : Fin V → CauchyReal → CauchyReal)
    (t0 h : CauchyReal) (n : Nat) (i : Fin V) : CauchyReal :=
  realMul cmoHalf
    (realAdd (cmoSampleExactGrid v t0 h (n + 1) i) (cmoSampleExactGrid v t0 h n i))

def cmoC3TruncResidual {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (v v1 : Fin V → CauchyReal → CauchyReal)
    (t0 h : CauchyReal) (hhPos : RealPos h)
    (n : Nat) (i : Fin V) : CauchyReal :=
  realAdd
    (realMul (net.cap i)
      (realMul (realInvPos h hhPos)
        (realSub
          (realSub (cmoSampleExactGrid v t0 h (n + 1) i) (cmoSampleExactGrid v t0 h n i))
          (realMul h (v1 i (cmoMidTime t0 h n))))))
    (realSub
      (mnaPassiveCurrent net (cmoSampleExactMidAvg v t0 h n) i)
      (mnaPassiveCurrent net (fun k => v k (cmoMidTime t0 h n)) i))

/-- Automatic compact-interval bound extraction for `net.cap`, `v^{(2)}`, and `v^{(3)}`
    from `IsContinuumMnaC3SolutionOn` via Bishop–Bridges Proposition 5.4. -/
theorem cmo_c3_compact_bounds {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    (htPos : RealPos (realSub t1 t0))
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3) :
    ∃ (capMax B2 B3 : CauchyReal),
      realZero ≤ᵣ capMax ∧ realZero ≤ᵣ B2 ∧ realZero ≤ᵣ B3 ∧
      (∀ i : Fin V, realAbs (net.cap i) ≤ᵣ capMax) ∧
      (∀ (i : Fin V) (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 → realAbs (v2 i t) ≤ᵣ B2) ∧
      (∀ (i : Fin V) (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 → realAbs (v3 i t) ≤ᵣ B3) := by
  let b3Fn : Fin V → Nat := fun i => ucBound (v3 i) t0 t1 (derivUniformModulus htPos (ω3 i))
  let b2Fn : Fin V → Nat := fun i =>
    ucBound (v2 i) t0 t1 (fun k => natMax (ω3 i 0) ((b3Fn i + 1) * (k + 1) - 1))
  let capFn : Fin V → Nat := fun i => realBound (net.cap i)
  refine
    ⟨realOfNat (cmoFinNatMax V capFn),
     realOfNat (cmoFinNatMax V b2Fn),
     realOfNat (cmoFinNatMax V b3Fn),
     _root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _,
     _root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _,
     _root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _,
     fun i => realLe_trans (realAbs_le_realBound (net.cap i))
       (cmo_realOfNat_le_mono (cmo_le_finNatMax V capFn i)),
     fun i t ht0 ht1 =>
       realLe_trans (hasUniformDeriv_bounded htPos (hSol.hasDeriv3 i) ht0 ht1).1
         (cmo_realOfNat_le_mono (cmo_le_finNatMax V b2Fn i)),
     fun i t ht0 ht1 =>
       realLe_trans (hasUniformDeriv_bounded htPos (hSol.hasDeriv3 i) ht0 ht1).2
         (cmo_realOfNat_le_mono (cmo_le_finNatMax V b3Fn i))⟩

/-- **Explicit-Bound `C^3 ⟹ IsItohAbeZeroLeakConvergenceRun` Consistency Synthesis**:
    Produces `IsItohAbeZeroLeakConvergenceRun` with exact truncation amplitude
    `mAmp = capMax · (B3 / 8) + lipF · (B2 / 4)`. -/
theorem continuumMna_c3_induces_zeroLeakRun_of_bounds {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 h lipF capMax B2 B3 : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    {N : Nat}
    {uGrid uMid : Nat → Fin V → CauchyReal}
    (hhPos : RealPos h)
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hCapMaxNn : realZero ≤ᵣ capMax)
    (hB2Nn : realZero ≤ᵣ B2)
    (hB3Nn : realZero ≤ᵣ B3)
    (hCapBound : ∀ i : Fin V, realAbs (net.cap i) ≤ᵣ capMax)
    (hB2Bound : ∀ (i : Fin V) (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 → realAbs (v2 i t) ≤ᵣ B2)
    (hB3Bound : ∀ (i : Fin V) (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 → realAbs (v3 i t) ≤ᵣ B3)
    (hGridEnd : cmoGridTime t0 h N ≤ᵣ t1)
    (hInit : ∀ i : Fin V, uGrid 0 i ≈ᵣ v i t0)
    (hSteps : ∀ n : Nat, n < N →
      IsItohAbeMidpointStep net h (cmoSampleSrcMid src t0 h n) (uGrid n) (uGrid (n + 1)) (uMid n)) :
    let mAmp := realAdd (realMul capMax (realMul cmoEighth B3)) (realMul lipF (realMul cmoQuarter B2))
    IsItohAbeZeroLeakConvergenceRun
      net N h (realSub t1 t0) (realMul mAmp mAmp)
      (cmoSampleSrcMid src t0 h)
      uGrid uMid
      (cmoSampleExactGrid v t0 h)
      (cmoSampleExactMidAvg v t0 h)
      (cmoC3TruncResidual net v v1 t0 h hhPos) := by
  intro mAmp
  have hhNn : realZero ≤ᵣ h := (cmo_pos_and_invPos_nonneg hhPos).1
  have hhInvNn : realZero ≤ᵣ realInvPos h hhPos := (cmo_pos_and_invPos_nonneg hhPos).2
  have hmAmpNn : realZero ≤ᵣ mAmp :=
    realLe_congr (realZero_add realZero) (realEquiv_refl mAmp)
      (realAdd_le_add
        (realMul_nonneg hCapMaxNn (realMul_nonneg cmoEighth_nonneg hB3Nn))
        (realMul_nonneg hLip.lipNonneg (realMul_nonneg cmoQuarter_nonneg hB2Nn)))
  have hHorizon : realMul (realOfNat N) h ≤ᵣ realSub t1 t0 := by
    have hId : realSub (cmoGridTime t0 h N) t0 ≈ᵣ realMul (realOfNat N) h :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
        cmo_poly_seq_eq
          (fun k => match k with | 0 => t0.seq m | _ => (realMul (realOfNat N) h).seq m)
          (.sub (.add (cmoPVar 0) (cmoPVar 1)) (cmoPVar 0)) (cmoPVar 1) rfl)
    exact realLe_congr hId (realEquiv_refl _)
      (realAdd_le_add hGridEnd (realLe_refl (realNeg t0)))
  have hInitMatch : ∀ i : Fin V, uGrid 0 i ≈ᵣ cmoSampleExactGrid v t0 h 0 i := by
    intro i
    have h0Eq : cmoGridTime t0 h 0 ≈ᵣ t0 :=
      realEquiv_trans
        (realAdd_congr (realEquiv_refl t0) (realMul_zero_left h))
        (realAdd_zero t0)
    have ht0In : t0 ≤ᵣ cmoGridTime t0 h 0 ∧ cmoGridTime t0 h 0 ≤ᵣ t1 :=
      ⟨realLe_congr (realEquiv_refl t0) (realEquiv_symm h0Eq) (realLe_refl t0),
       realLe_congr (realEquiv_symm h0Eq) (realEquiv_refl t1) hSol.intervalOrd⟩
    exact realEquiv_trans (hInit i)
      (realEquiv_symm
        (hasUniformDeriv_eval_congr (hSol.hasDeriv1 i)
          ht0In.1 ht0In.2 (realLe_refl t0) hSol.intervalOrd h0Eq))
  have hGridBounds : ∀ n : Nat, n < N →
      t0 ≤ᵣ cmoGridTime t0 h n ∧
      cmoGridTime t0 h (n + 1) ≤ᵣ t1 ∧
      cmoGridTime t0 h (n + 1) ≈ᵣ realAdd (cmoGridTime t0 h n) h := by
    intro n hn
    have hLo : t0 ≤ᵣ cmoGridTime t0 h n :=
      realLe_congr (realAdd_zero t0) (realEquiv_refl _)
        (realAdd_le_add (realLe_refl t0) (realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg n) hhNn))
    have hHi : cmoGridTime t0 h (n + 1) ≤ᵣ t1 :=
      realLe_trans
        (realAdd_le_add (realLe_refl t0)
          (realMul_le_mul_of_nonneg_right hhNn (cmo_realOfNat_le_mono hn)))
        hGridEnd
    have hStepEq : cmoGridTime t0 h (n + 1) ≈ᵣ realAdd (cmoGridTime t0 h n) h := by
      have hNat1 : realOfNat (n + 1) ≈ᵣ realAdd (realOfNat n) realOne :=
        realEquiv_trans
          (realEquiv_symm (_root_.AxiomaticCircuits.shared_500_cc_realOfNat_add n 1))
          (realAdd_congr (realEquiv_refl _) (realEquiv_symm _root_.AxiomaticCircuits.shared_18_cc_one_eq_realOfNat_one))
      exact realEquiv_trans
        (realAdd_congr (realEquiv_refl t0)
          (realEquiv_trans (realMul_congr hNat1 (realEquiv_refl h))
            (realEquiv_trans (realRight_distrib (realOfNat n) realOne h)
              (realAdd_congr (realEquiv_refl _) (realOne_mul h)))))
        (realEquiv_symm (realAdd_assoc t0 (realMul (realOfNat n) h) h))
    exact ⟨hLo, hHi, hStepEq⟩
  refine
    { stepNonneg := hhNn
      truncNonneg := realMul_nonneg hmAmpNn hmAmpNn
      horizonBound := hHorizon
      initMatch := hInitMatch
      discreteSteps := hSteps
      exactMidpoint := fun n _ i =>
        realEquiv_trans (cmo_double_as_two_prod (cmoSampleExactMidAvg v t0 h n i))
          (realEquiv_trans
            (realEquiv_symm (realMul_assoc cmoTwo cmoHalf _))
            (realEquiv_trans (realMul_congr cmoTwo_mul_half (realEquiv_refl _)) (realOne_mul _)))
      exactConsistency := ?_
      localTruncOrder2 := ?_ }
  · intro n hn i
    have hGb := hGridBounds n hn
    have hRays := cmo_midpoint_rays_in_interval hhNn hGb.1 hGb.2.1 hGb.2.2
      (realEquiv_refl (cmoMidTime t0 h n))
    let tm := cmoMidTime t0 h n
    have htmIn : t0 ≤ᵣ tm ∧ tm ≤ᵣ t1 := by
      have h0 := hRays.2.2.1 realZero (realLe_refl realZero) _root_.AxiomaticCircuits.shared_754_realZero_le_one
      have hEq0 : realAdd tm (realMul (realMul cmoHalf h) realZero) ≈ᵣ tm :=
        realEquiv_trans (realAdd_congr (realEquiv_refl tm) (realMul_zero_right _)) (realAdd_zero tm)
      exact ⟨realLe_congr (realEquiv_refl t0) hEq0 h0.1, realLe_congr hEq0 (realEquiv_refl t1) h0.2⟩
    have hOde := hSol.kclOde i tm htmIn.1 htmIn.2
    let dvDiff := realSub (cmoSampleExactGrid v t0 h (n + 1) i) (cmoSampleExactGrid v t0 h n i)
    let rem1 := realSub dvDiff (realMul h (v1 i tm))
    let hInv := realInvPos h hhPos
    have hCancelH :
        realMul h (realMul (net.cap i) (realMul hInv rem1)) ≈ᵣ realMul (net.cap i) rem1 :=
      realEquiv_trans
        (@_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq
          (realMul h (realMul (net.cap i) (realMul hInv rem1)))
          (realMul (realMul h hInv) (realMul (net.cap i) rem1))
          (fun m =>
            cmo_poly_seq_eq
              (fun k => match k with
                | 0 => h.seq m | 1 => (net.cap i).seq m | 2 => hInv.seq m | _ => rem1.seq m)
              (.mul (cmoPVar 0) (.mul (cmoPVar 1) (.mul (cmoPVar 2) (cmoPVar 3))))
              (.mul (.mul (cmoPVar 0) (cmoPVar 2)) (.mul (cmoPVar 1) (cmoPVar 3))) rfl))
        (realEquiv_trans
          (realMul_congr (realMul_invPos_cancel h hhPos) (realEquiv_refl _))
          (realOne_mul _))
    have hRhs1 :
        realMul h
          (realAdd
            (realSub (cmoSampleSrcMid src t0 h n i)
              (mnaPassiveCurrent net (cmoSampleExactMidAvg v t0 h n) i))
            (cmoC3TruncResidual net v v1 t0 h hhPos n i)) ≈ᵣ
        realAdd
          (realMul h (realSub (src i tm) (mnaPassiveCurrent net (fun k => v k tm) i)))
          (realMul h (realMul (net.cap i) (realMul hInv rem1))) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => h.seq m | 1 => (src i tm).seq m
            | 2 => (mnaPassiveCurrent net (cmoSampleExactMidAvg v t0 h n) i).seq m
            | 3 => (mnaPassiveCurrent net (fun r => v r tm) i).seq m
            | _ => (realMul (net.cap i) (realMul hInv rem1)).seq m)
          (.mul (cmoPVar 0)
                (.add (.sub (cmoPVar 1) (cmoPVar 2))
                      (.add (cmoPVar 4) (.sub (cmoPVar 2) (cmoPVar 3)))))
          (.add (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 3)))
                (.mul (cmoPVar 0) (cmoPVar 4))) rfl)
    have hRhs2 :
        realAdd
          (realMul h (realSub (src i tm) (mnaPassiveCurrent net (fun k => v k tm) i)))
          (realMul h (realMul (net.cap i) (realMul hInv rem1))) ≈ᵣ
        realMul (net.cap i) dvDiff :=
      realEquiv_trans
        (realAdd_congr
          (realMul_congr (realEquiv_refl h) (realEquiv_symm hOde))
          hCancelH)
        (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => h.seq m | 1 => (net.cap i).seq m | 2 => (v1 i tm).seq m | _ => dvDiff.seq m)
            (.add (.mul (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 2)))
                  (.mul (cmoPVar 1) (.sub (cmoPVar 3) (.mul (cmoPVar 0) (cmoPVar 2)))))
            (.mul (cmoPVar 1) (cmoPVar 3)) rfl))
    exact realEquiv_symm (realEquiv_trans hRhs1 hRhs2)
  · intro n hn i
    have hGb := hGridBounds n hn
    let tm := cmoMidTime t0 h n
    let hSq := realMul h h
    have hhSqNn : realZero ≤ᵣ hSq := realSq_nonneg h
    have hAvgErr : ∀ j : Fin V,
        realAbs (realSub (cmoSampleExactMidAvg v t0 h n j) (v j tm)) ≤ᵣ
          realMul (realMul cmoQuarter B2) hSq := fun j =>
      cmo_c2_midpoint_avg_error_ftc hhNn hGb.1 hGb.2.1 hGb.2.2 (realEquiv_refl tm)
        (hSol.hasDeriv1 j) (hSol.hasDeriv2 j) (hB2Bound j)
    have hDerivErr :=
      cmo_c3_midpoint_deriv_error_ftc hhNn hGb.1 hGb.2.1 hGb.2.2 (realEquiv_refl tm)
        (hSol.hasDeriv1 i) (hSol.hasDeriv2 i) (hSol.hasDeriv3 i) (hB3Bound i)
    let rem1 := realSub
      (realSub (cmoSampleExactGrid v t0 h (n + 1) i) (cmoSampleExactGrid v t0 h n i))
      (realMul h (v1 i tm))
    let hInv := realInvPos h hhPos
    have hInvRemLe : realAbs (realMul hInv rem1) ≤ᵣ realMul (realMul cmoEighth B3) hSq := by
      have h1 : realAbs (realMul hInv rem1) ≈ᵣ realMul hInv (realAbs rem1) :=
        realEquiv_trans (_root_.AxiomaticCircuits.realAbs_mul hInv rem1)
          (realMul_congr (realAbs_of_nonneg hhInvNn) (realEquiv_refl _))
      have h2 := realMul_le_mul_of_nonneg_left hhInvNn hDerivErr
      have hCancel :
          realMul hInv (realMul (realMul cmoEighth B3) (realMul h hSq)) ≈ᵣ
          realMul (realMul cmoEighth B3) hSq :=
        realEquiv_trans
          (@_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq
            (realMul hInv (realMul (realMul cmoEighth B3) (realMul h hSq)))
            (realMul (realMul h hInv) (realMul (realMul cmoEighth B3) hSq))
            (fun m =>
              cmo_poly_seq_eq
                (fun k => match k with
                  | 0 => hInv.seq m | 1 => (realMul cmoEighth B3).seq m
                  | 2 => h.seq m | _ => hSq.seq m)
                (.mul (cmoPVar 0) (.mul (cmoPVar 1) (.mul (cmoPVar 2) (cmoPVar 3))))
                (.mul (.mul (cmoPVar 2) (cmoPVar 0)) (.mul (cmoPVar 1) (cmoPVar 3))) rfl))
          (realEquiv_trans
            (realMul_congr (realMul_invPos_cancel h hhPos) (realEquiv_refl _))
            (realOne_mul _))
      exact realLe_congr (realEquiv_symm h1) hCancel h2
    have hTerm1Le :
        realAbs (realMul (net.cap i) (realMul hInv rem1)) ≤ᵣ
          realMul (realMul capMax (realMul cmoEighth B3)) hSq := by
      have hAbsRemNn : realZero ≤ᵣ realAbs (realMul hInv rem1) :=
        cmo_realLe_of_seq_le (fun _ => ratAbs_nonneg _)
      have h1 := realLe_trans
        (realMul_le_mul_of_nonneg_right hAbsRemNn (hCapBound i))
        (realMul_le_mul_of_nonneg_left hCapMaxNn hInvRemLe)
      exact realLe_congr
        (realEquiv_symm (_root_.AxiomaticCircuits.realAbs_mul (net.cap i) (realMul hInv rem1)))
        (realEquiv_symm (realMul_assoc capMax (realMul cmoEighth B3) hSq))
        h1
    have hdMidNn : realZero ≤ᵣ realMul (realMul cmoQuarter B2) hSq :=
      realMul_nonneg (realMul_nonneg cmoQuarter_nonneg hB2Nn) hhSqNn
    have hTerm2Le :
        realAbs
          (realSub
            (mnaPassiveCurrent net (cmoSampleExactMidAvg v t0 h n) i)
            (mnaPassiveCurrent net (fun k => v k tm) i)) ≤ᵣ
        realMul (realMul lipF (realMul cmoQuarter B2)) hSq :=
      realLe_congr (realEquiv_refl _)
        (realEquiv_symm (realMul_assoc lipF (realMul cmoQuarter B2) hSq))
        (hLip.lipBound (cmoSampleExactMidAvg v t0 h n) (fun k => v k tm)
          (realMul (realMul cmoQuarter B2) hSq) hdMidNn hAvgErr i)
    have hTauAbsLe :
        realAbs (cmoC3TruncResidual net v v1 t0 h hhPos n i) ≤ᵣ realMul mAmp hSq :=
      realLe_trans (realAbs_add_le _ _)
        (realLe_congr (realEquiv_refl _)
          (realEquiv_symm (realRight_distrib _ _ hSq))
          (realAdd_le_add hTerm1Le hTerm2Le))
    have hAbsTauNn : realZero ≤ᵣ realAbs (cmoC3TruncResidual net v v1 t0 h hhPos n i) :=
      cmo_realLe_of_seq_le (fun _ => ratAbs_nonneg _)
    have hSqAbs :
        realMul (realAbs (cmoC3TruncResidual net v v1 t0 h hhPos n i))
          (realAbs (cmoC3TruncResidual net v v1 t0 h hhPos n i)) ≈ᵣ
        realMul (cmoC3TruncResidual net v v1 t0 h hhPos n i)
          (cmoC3TruncResidual net v v1 t0 h hhPos n i) :=
      realEquiv_trans
        (realEquiv_symm (_root_.AxiomaticCircuits.realAbs_mul _ _))
        (realAbs_of_nonneg (realSq_nonneg _))
    have hRhsSq :
        realMul (realMul mAmp hSq) (realMul mAmp hSq) ≈ᵣ
        realMul (realMul mAmp mAmp) (realMul hSq hSq) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun m =>
        cmo_poly_seq_eq (fun k => match k with | 0 => mAmp.seq m | _ => hSq.seq m)
          (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 0) (cmoPVar 1)))
          (.mul (.mul (cmoPVar 0) (cmoPVar 0)) (.mul (cmoPVar 1) (cmoPVar 1))) rfl)
    exact realLe_congr hSqAbs hRhsSq (cmo_sq_le_sq_of_nonneg hAbsTauNn hTauAbsLe)

/-- **Uniform Bound-Free `C^3 ⟹ IsItohAbeZeroLeakConvergenceRun` Synthesis**:
    Automatically extracts compact-interval derivative bounds via `cmo_c3_compact_bounds`
    and synthesizes a step-size- and grid-independent truncation constant `mTruncSq ≥ᵣ 0`
    valid uniformly for all step counts `N`, step sizes `h > 0`, and midpoint grids. -/
theorem continuumMna_c3_induces_zeroLeakRun {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 lipF : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    (htPos : RealPos (realSub t1 t0))
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF) :
    ∃ mTruncSq : CauchyReal,
      realZero ≤ᵣ mTruncSq ∧
      ∀ (N : Nat) {h : CauchyReal} {uGrid uMid : Nat → Fin V → CauchyReal}
        (hhPos : RealPos h)
        (_hGridEnd : cmoGridTime t0 h N ≤ᵣ t1)
        (_hInit : ∀ i : Fin V, uGrid 0 i ≈ᵣ v i t0)
        (_hSteps : ∀ n : Nat, n < N →
          IsItohAbeMidpointStep net h (cmoSampleSrcMid src t0 h n) (uGrid n) (uGrid (n + 1)) (uMid n)),
        IsItohAbeZeroLeakConvergenceRun
          net N h (realSub t1 t0) mTruncSq
          (cmoSampleSrcMid src t0 h)
          uGrid uMid
          (cmoSampleExactGrid v t0 h)
          (cmoSampleExactMidAvg v t0 h)
          (cmoC3TruncResidual net v v1 t0 h hhPos) := by
  obtain ⟨capMax, B2, B3, hCapNn, hB2Nn, hB3Nn, hCapBd, hB2Bd, hB3Bd⟩ :=
    cmo_c3_compact_bounds net htPos hSol
  let mAmp := realAdd (realMul capMax (realMul cmoEighth B3)) (realMul lipF (realMul cmoQuarter B2))
  refine ⟨realMul mAmp mAmp, realSq_nonneg mAmp, ?_⟩
  intro N h uGrid uMid hhPos hGridEnd hInit hSteps
  exact continuumMna_c3_induces_zeroLeakRun_of_bounds net hhPos hSol hLip
    hCapNn hB2Nn hB3Nn hCapBd hB2Bd hB3Bd hGridEnd hInit hSteps

/-- **Uniform Bound-Free `C^3 ⟹ IsItohAbeConvergenceRun` Synthesis**:
    Combines `continuumMna_c3_induces_zeroLeakRun` with per-node shunt coercivity `gMin ≤ᵣ nodalLeak`,
    yielding a single step-size- and grid-independent truncation constant `mTruncSq ≥ᵣ 0`. -/
theorem continuumMna_c3_induces_convergenceRun {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 gMin lipF : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    (htPos : RealPos (realSub t1 t0))
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hLeak : ∀ i : Fin V, gMin ≤ᵣ net.nodalLeak i) :
    ∃ mTruncSq : CauchyReal,
      realZero ≤ᵣ mTruncSq ∧
      ∀ (N : Nat) {h : CauchyReal} {uGrid uMid : Nat → Fin V → CauchyReal}
        (hhPos : RealPos h)
        (_hGridEnd : cmoGridTime t0 h N ≤ᵣ t1)
        (_hInit : ∀ i : Fin V, uGrid 0 i ≈ᵣ v i t0)
        (_hSteps : ∀ n : Nat, n < N →
          IsItohAbeMidpointStep net h (cmoSampleSrcMid src t0 h n) (uGrid n) (uGrid (n + 1)) (uMid n)),
        IsItohAbeConvergenceRun
          net N h (realSub t1 t0) gMin mTruncSq
          (cmoSampleSrcMid src t0 h)
          uGrid uMid
          (cmoSampleExactGrid v t0 h)
          (cmoSampleExactMidAvg v t0 h)
          (cmoC3TruncResidual net v v1 t0 h hhPos) := by
  obtain ⟨mTruncSq, hmNn, hZAll⟩ :=
    continuumMna_c3_induces_zeroLeakRun net htPos hSol hLip
  refine ⟨mTruncSq, hmNn, ?_⟩
  intro N h uGrid uMid hhPos hGridEnd hInit hSteps
  have hZ := hZAll N hhPos hGridEnd hInit hSteps
  exact
    { stepNonneg := hZ.stepNonneg
      truncNonneg := hZ.truncNonneg
      horizonBound := hZ.horizonBound
      leakCoercive := hLeak
      initMatch := hZ.initMatch
      discreteSteps := hZ.discreteSteps
      exactMidpoint := hZ.exactMidpoint
      exactConsistency := hZ.exactConsistency
      localTruncOrder2 := hZ.localTruncOrder2 }

/-- **End-to-End Uniform Zero-Leakage (`g_min = 0`) Global `O(h^2)` Convergence from `C^3`**:
    Produces a single `(N, h, uGrid)`-independent truncation constant `mTruncSq ≥ᵣ 0` proving
    global `O(h^4)` squared energy and `l^2` convergence uniformly for all step counts `N`
    and step sizes `h > 0` with `t0 + N h ≤ᵣ t1`, with zero `gMin` assumption. -/
theorem itohAbe_midpoint_converges_unconditional_of_c3 {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 lipF : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    (hCapPos : RealPos net.capLower)
    (htPos : RealPos (realSub t1 t0))
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF) :
    ∃ mTruncSq : CauchyReal,
      realZero ≤ᵣ mTruncSq ∧
      ∀ (N : Nat) {h : CauchyReal} {uGrid uMid : Nat → Fin V → CauchyReal}
        (_hhPos : RealPos h)
        (_hGridEnd : cmoGridTime t0 h N ≤ᵣ t1)
        (_hInit : ∀ i : Fin V, uGrid 0 i ≈ᵣ v i t0)
        (_hSteps : ∀ n : Nat, n < N →
          IsItohAbeMidpointStep net h (cmoSampleSrcMid src t0 h n) (uGrid n) (uGrid (n + 1)) (uMid n)),
        let T := realSub t1 t0
        let errN : Fin V → CauchyReal :=
          fun i => realSub (uGrid N i) (cmoSampleExactGrid v t0 h N i)
        let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
        let errConst : CauchyReal :=
          realMul (realMul T T)
            (realMul (realInvPos net.capLower hCapPos) (realMul (realOfNat V) mTruncSq))
        (cmoWeightedEnergy V net.cap errN ≤ᵣ realMul errConst hPow4) ∧
        (realMul net.capLower (cmoDot V errN errN) ≤ᵣ realMul errConst hPow4) := by
  obtain ⟨mTruncSq, hmNn, hRunAll⟩ :=
    continuumMna_c3_induces_zeroLeakRun net htPos hSol hLip
  exact ⟨mTruncSq, hmNn, fun N _ _ _ hhPos hGridEnd hInit hSteps =>
    itohAbe_midpoint_converges_unconditional_zero_leak net hCapPos
      (hRunAll N hhPos hGridEnd hInit hSteps)⟩

/-- **End-to-End Uniform Damped Linear-in-`T` Global `O(h^2)` Convergence from `C^3`**:
    Produces a single `(N, h, uGrid)`-independent truncation constant `mTruncSq ≥ᵣ 0` proving
    global `O(h^4)` squared energy and `l^2` convergence uniformly for all `N` and `h > 0`
    under shunt coercivity `RealPos gMin`. -/
theorem itohAbe_midpoint_converges_of_c3_continuumMna {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 gMin lipF : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    (hgPos : RealPos gMin)
    (htPos : RealPos (realSub t1 t0))
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hLeak : ∀ i : Fin V, gMin ≤ᵣ net.nodalLeak i) :
    ∃ mTruncSq : CauchyReal,
      realZero ≤ᵣ mTruncSq ∧
      ∀ (N : Nat) {h : CauchyReal} {uGrid uMid : Nat → Fin V → CauchyReal}
        (_hhPos : RealPos h)
        (_hGridEnd : cmoGridTime t0 h N ≤ᵣ t1)
        (_hInit : ∀ i : Fin V, uGrid 0 i ≈ᵣ v i t0)
        (_hSteps : ∀ n : Nat, n < N →
          IsItohAbeMidpointStep net h (cmoSampleSrcMid src t0 h n) (uGrid n) (uGrid (n + 1)) (uMid n)),
        let T := realSub t1 t0
        let errN : Fin V → CauchyReal :=
          fun i => realSub (uGrid N i) (cmoSampleExactGrid v t0 h N i)
        let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
        let errConst : CauchyReal :=
          realMul T (realMul (realInvPos gMin hgPos) (realMul (realOfNat V) mTruncSq))
        (realMul cmoTwo (cmoWeightedEnergy V net.cap errN) ≤ᵣ realMul errConst hPow4) ∧
        (realMul (realMul cmoTwo net.capLower) (cmoDot V errN errN) ≤ᵣ realMul errConst hPow4) := by
  obtain ⟨mTruncSq, hmNn, hRunAll⟩ :=
    continuumMna_c3_induces_convergenceRun net htPos hSol hLip hLeak
  exact ⟨mTruncSq, hmNn, fun N _ _ _ hhPos hGridEnd hInit hSteps =>
    itohAbe_midpoint_converges_to_continuumMna net hgPos
      (hRunAll N hhPos hGridEnd hInit hSteps)⟩

/-! ### Witness 9A: Nonlinear Cubic-Branch (`g(u) = u + u^3`) Transcendental Trajectory with `RealPos` Drop -/

/-- Genuine nonlinear cubic passive branch law `g(u) = u + u^3`. -/
def cubicResistorLaw (u : CauchyReal) : CauchyReal :=
  realAdd u (realMul u (realMul u u))

private def cmoCubicMonoLhsP : AlgebraStd.PolyExpr :=
  let u := cmoPVar 0
  let w := cmoPVar 1
  let gu := AlgebraStd.PolyExpr.add u (.mul u (.mul u u))
  let gw := AlgebraStd.PolyExpr.add w (.mul w (.mul w w))
  .mul cmoPFour (.mul (.sub u w) (.sub gu gw))

private def cmoCubicMonoRhsP : AlgebraStd.PolyExpr :=
  let u := cmoPVar 0
  let w := cmoPVar 1
  let d := AlgebraStd.PolyExpr.sub u w
  let s2u := AlgebraStd.PolyExpr.add (.add u u) w
  let c3 := AlgebraStd.PolyExpr.add cmoPTwo cmoPOne
  .mul (.mul d d) (.add cmoPFour (.add (.mul s2u s2u) (.mul c3 (.mul w w))))

private theorem cmoCubicMono_norm_eq :
    AlgebraStd.normalizePoly cmoCubicMonoLhsP = AlgebraStd.normalizePoly cmoCubicMonoRhsP := rfl

theorem cubicResistorLaw_monotone (u w : CauchyReal) :
    realZero ≤ᵣ realMul (realSub u w) (realSub (cubicResistorLaw u) (cubicResistorLaw w)) := by
  have hId :
      realMul cmoFour
        (realMul (realSub u w) (realSub (cubicResistorLaw u) (cubicResistorLaw w))) ≈ᵣ
      realMul (realMul (realSub u w) (realSub u w))
        (realAdd cmoFour
          (realAdd
            (realMul (realAdd (realAdd u u) w) (realAdd (realAdd u u) w))
            (realMul (realAdd cmoTwo realOne) (realMul w w)))) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun k => match k with | 0 => u.seq n | _ => w.seq n)
        cmoCubicMonoLhsP cmoCubicMonoRhsP cmoCubicMono_norm_eq)
  have h3Nn : realZero ≤ᵣ realAdd cmoTwo realOne :=
    realLe_congr (realZero_add realZero) (realEquiv_refl _)
      (realAdd_le_add cmoTwo_nonneg _root_.AxiomaticCircuits.shared_754_realZero_le_one)
  have hRhsNn :
      realZero ≤ᵣ
        realMul (realMul (realSub u w) (realSub u w))
          (realAdd cmoFour
            (realAdd
              (realMul (realAdd (realAdd u u) w) (realAdd (realAdd u u) w))
              (realMul (realAdd cmoTwo realOne) (realMul w w)))) :=
    realMul_nonneg (realSq_nonneg _)
      (realLe_congr (realZero_add realZero) (realEquiv_refl _)
        (realAdd_le_add cmoFour_nonneg
          (realLe_congr (realZero_add realZero) (realEquiv_refl _)
            (realAdd_le_add (realSq_nonneg _) (realMul_nonneg h3Nn (realSq_nonneg w))))))
  have h4Nn := realLe_congr (realEquiv_refl realZero) (realEquiv_symm hId) hRhsNn
  let fInv := realInvPos cmoFour cmoFourPos
  have hfInvNn : realZero ≤ᵣ fInv := (cmo_pos_and_invPos_nonneg cmoFourPos).2
  have hCancel :
      realMul fInv
        (realMul cmoFour
          (realMul (realSub u w) (realSub (cubicResistorLaw u) (cubicResistorLaw w)))) ≈ᵣ
      realMul (realSub u w) (realSub (cubicResistorLaw u) (cubicResistorLaw w)) :=
    realEquiv_trans (realEquiv_symm (realMul_assoc fInv cmoFour _))
      (realEquiv_trans
        (realMul_congr
          (realEquiv_trans (realMul_comm fInv cmoFour) (realMul_invPos_cancel cmoFour cmoFourPos))
          (realEquiv_refl _))
        (realOne_mul _))
  exact realLe_congr (realMul_zero_right fInv) hCancel
    (realMul_le_mul_of_nonneg_left hfInvNn h4Nn)

/-- 2-node gyrator-coupled MNA network with genuine nonlinear cubic branch `g(u) = u + u^3`. -/
def twoNodeCubicExpGyratorNet : ContinuumMnaNetwork 2 1 where
  graph := twoNodeGyratorGraph
  cap := fun _ => realOne
  capLower := realOne
  gyrator := twoNodeSkewMat
  branchLaw := fun _ u => cubicResistorLaw u
  nodalLeak := fun _ => realOne
  capLowerNonneg := _root_.AxiomaticCircuits.shared_754_realZero_le_one
  capBoundedBelow := fun _ => realLe_refl realOne
  gyratorSkew := twoNodeSkewMat_isSkew
  branchCongr := fun _ _ _ h =>
    realAdd_congr h (realMul_congr h (realMul_congr h h))
  branchMonotone := fun _ u w => cubicResistorLaw_monotone u w
  nodalLeakNonneg := fun _ => _root_.AxiomaticCircuits.shared_754_realZero_le_one

def twoNodeCubicExpState (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  if i.val = 0 then realExp t else realZero

def twoNodeCubicExpSource (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  let et := realExp t
  if i.val = 0 then
    realAdd (realAdd et (realAdd et et)) (realMul et (realMul et et))
  else
    realNeg (realAdd (realAdd et et) (realMul et (realMul et et)))

private def cmoCubicOde0RhsP : AlgebraStd.PolyExpr :=
  let e := cmoPVar 0
  let d := AlgebraStd.PolyExpr.sub e cmoPZero
  .sub
    (.add (.add e (.add e e)) (.mul e (.mul e e)))
    (.add
      (.add (.add cmoPZero (.mul cmoPZero e)) (.mul cmoPOne cmoPZero))
      (.add (.mul cmoPOne e)
            (.add cmoPZero (.mul (.sub cmoPOne cmoPZero) (.add d (.mul d (.mul d d)))))))

private theorem cmoCubicOde0_norm_eq :
    AlgebraStd.normalizePoly (.mul cmoPOne (cmoPVar 0)) =
      AlgebraStd.normalizePoly cmoCubicOde0RhsP := rfl

private def cmoCubicOde1RhsP : AlgebraStd.PolyExpr :=
  let e := cmoPVar 0
  let d := AlgebraStd.PolyExpr.sub e cmoPZero
  .sub
    (.neg (.add (.add e e) (.mul e (.mul e e))))
    (.add
      (.add (.add cmoPZero (.mul (.neg cmoPOne) e)) (.mul cmoPZero cmoPZero))
      (.add (.mul cmoPOne cmoPZero)
            (.add cmoPZero (.mul (.sub cmoPZero cmoPOne) (.add d (.mul d (.mul d d)))))))

private theorem cmoCubicOde1_norm_eq :
    AlgebraStd.normalizePoly (.mul cmoPOne cmoPZero) =
      AlgebraStd.normalizePoly cmoCubicOde1RhsP := rfl

/-- Bound-free nonlinear cubic-branch continuum witness on `[realZero, realOne]` with
    distinct nodal voltages `(e^t, 0)` and strictly positive (`RealPos`) branch drop `e^t > 0`. -/
private theorem cmo_hasUniformDeriv_const_any (c a b : CauchyReal) (ω : Nat → Nat) :
    HasUniformDeriv (fun _ => c) (fun _ => realZero) a b ω := by
  intro k x y _ _ _ _ _
  have hL : realAbs (realSub (realSub c c) (realMul realZero (realSub y x))) ≈ᵣ realZero :=
    realEquiv_trans
      (realAbs_congr
        (@_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (realSub (realSub c c) (realMul realZero (realSub y x))) realZero (fun n =>
          cmo_poly_seq_eq (fun r => match r with | 0 => c.seq n | _ => (realSub y x).seq n)
            (.sub (.sub (cmoPVar 0) (cmoPVar 0)) (.mul cmoPZero (cmoPVar 1)))
            cmoPZero rfl)))
      (realAbs_of_nonneg (realLe_refl realZero))
  exact realLe_congr (realEquiv_symm hL) (realEquiv_refl _)
    (realMul_nonneg (realOfRat_invSucc_nonneg k)
      (cmo_realLe_of_seq_le (fun n => ratAbs_nonneg ((realSub y x).seq n))))

theorem twoNodeCubicExpGyrator_isContinuumMnaSolutionAuto :
    IsContinuumMnaSolutionAutoOn
      twoNodeCubicExpGyratorNet
      twoNodeCubicExpSource
      twoNodeCubicExpState
      twoNodeCubicExpState
      realZero realOne
      (fun _ k => realBound (realExp realOne) * (k + 1) - 1) ∧
    (∀ t : CauchyReal,
      Nonempty (RealPos
        (mnaBranchDrop twoNodeGyratorGraph (fun i => twoNodeCubicExpState i t)
          ⟨0, Nat.zero_lt_one⟩))) := by
  refine ⟨?_, ?_⟩
  · refine
      { intervalOrd := _root_.AxiomaticCircuits.shared_754_realZero_le_one
        hasDeriv := fun i => by
          cases cmo_fin2_cases i with
          | inl hi0 =>
              rw [hi0]
              exact hasUniformDeriv_exp realZero realOne
          | inr hi1 =>
              rw [hi1]
              exact cmo_hasUniformDeriv_const_any realZero realZero realOne _
        kclOde := fun i t _ _ => by
          cases cmo_fin2_cases i with
          | inl hi0 =>
              rw [hi0]
              exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
                cmo_poly_seq_eq (fun _ => (realExp t).seq n)
                  (.mul cmoPOne (cmoPVar 0)) cmoCubicOde0RhsP cmoCubicOde0_norm_eq)
          | inr hi1 =>
              rw [hi1]
              exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
                cmo_poly_seq_eq (fun _ => (realExp t).seq n)
                  (.mul cmoPOne cmoPZero) cmoCubicOde1RhsP cmoCubicOde1_norm_eq) }
  · intro t
    have hDrop :
        realExp t ≈ᵣ
          mnaBranchDrop twoNodeGyratorGraph (fun i => twoNodeCubicExpState i t)
            ⟨0, Nat.zero_lt_one⟩ :=
      realEquiv_symm (realSub_zero (realExp t))
    exact realPos_congr hDrop (realExp_pos t)

/-! ### Witness 9B: Autonomous (`s ≡ 0`) Multi-Step 2-Node Gyrator-RC Damped Spiral `O(h^2)` Convergence -/

def emptyMnaGraph2 : MnaRealGraph 2 0 where
  src := fun e => nomatch e
  dst := fun e => nomatch e

/-- Autonomous 2-node gyrator-coupled RC tank (`C = I_2`, `G = I_2`, `J = twoNodeSkewMat`, `E = 0`). -/
def twoNodeAutonomousSpiralNet : ContinuumMnaNetwork 2 0 where
  graph := emptyMnaGraph2
  cap := fun _ => realOne
  capLower := realOne
  gyrator := twoNodeSkewMat
  branchLaw := fun e => nomatch e
  nodalLeak := fun _ => realOne
  capLowerNonneg := _root_.AxiomaticCircuits.shared_754_realZero_le_one
  capBoundedBelow := fun _ => realLe_refl realOne
  gyratorSkew := twoNodeSkewMat_isSkew
  branchCongr := fun e => nomatch e
  branchMonotone := fun e => nomatch e
  nodalLeakNonneg := fun _ => _root_.AxiomaticCircuits.shared_754_realZero_le_one

theorem twoNodeAutonomousSpiralNet_isLipschitz :
    IsPassiveCurrentLInfLipschitz twoNodeAutonomousSpiralNet cmoTwo where
  lipNonneg := cmoTwo_nonneg
  lipBound := by
    intro u w d _ huw i
    let d0 := realSub (u cmoFin2Zero) (w cmoFin2Zero)
    let d1 := realSub (u cmoFin2One) (w cmoFin2One)
    have h2d : realAdd d d ≈ᵣ realMul cmoTwo d := cmo_double_as_two_prod d
    cases cmo_fin2_cases i with
    | inl hi0 =>
        rw [hi0]
        have hEq0 :
            realSub (mnaPassiveCurrent twoNodeAutonomousSpiralNet u cmoFin2Zero)
              (mnaPassiveCurrent twoNodeAutonomousSpiralNet w cmoFin2Zero) ≈ᵣ
            realAdd d0 d1 :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq
              (fun k => match k with
                | 0 => (u cmoFin2Zero).seq n | 1 => (u cmoFin2One).seq n
                | 2 => (w cmoFin2Zero).seq n | _ => (w cmoFin2One).seq n)
              (.sub
                (.add (.add (.add cmoPZero (.mul cmoPZero (cmoPVar 0))) (.mul cmoPOne (cmoPVar 1)))
                      (.add (.mul cmoPOne (cmoPVar 0)) cmoPZero))
                (.add (.add (.add cmoPZero (.mul cmoPZero (cmoPVar 2))) (.mul cmoPOne (cmoPVar 3)))
                      (.add (.mul cmoPOne (cmoPVar 2)) cmoPZero)))
              (.add (.sub (cmoPVar 0) (cmoPVar 2)) (.sub (cmoPVar 1) (cmoPVar 3))) rfl)
        exact realLe_trans (realLe_of_equiv (realAbs_congr hEq0))
          (realLe_trans (realAbs_add_le d0 d1)
            (realLe_congr (realEquiv_refl _) h2d
              (realAdd_le_add (huw cmoFin2Zero) (huw cmoFin2One))))
    | inr hi1 =>
        rw [hi1]
        have hEq1 :
            realSub (mnaPassiveCurrent twoNodeAutonomousSpiralNet u cmoFin2One)
              (mnaPassiveCurrent twoNodeAutonomousSpiralNet w cmoFin2One) ≈ᵣ
            realAdd (realNeg d0) d1 :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq
              (fun k => match k with
                | 0 => (u cmoFin2Zero).seq n | 1 => (u cmoFin2One).seq n
                | 2 => (w cmoFin2Zero).seq n | _ => (w cmoFin2One).seq n)
              (.sub
                (.add (.add (.add cmoPZero (.mul (.neg cmoPOne) (cmoPVar 0))) (.mul cmoPZero (cmoPVar 1)))
                      (.add (.mul cmoPOne (cmoPVar 1)) cmoPZero))
                (.add (.add (.add cmoPZero (.mul (.neg cmoPOne) (cmoPVar 2))) (.mul cmoPZero (cmoPVar 3)))
                      (.add (.mul cmoPOne (cmoPVar 3)) cmoPZero)))
              (.add (.neg (.sub (cmoPVar 0) (cmoPVar 2))) (.sub (cmoPVar 1) (cmoPVar 3))) rfl)
        exact realLe_trans (realLe_of_equiv (realAbs_congr hEq1))
          (realLe_trans (realAbs_add_le (realNeg d0) d1)
            (realLe_congr
              (realAdd_congr (realEquiv_symm (realAbs_neg d0)) (realEquiv_refl _))
              h2d
              (realAdd_le_add (huw cmoFin2Zero) (huw cmoFin2One))))

private theorem cmo_hasUniformDeriv_exp_neg (a b : CauchyReal) :
    ∃ ω : Nat → Nat,
      HasUniformDeriv
        (fun t => realExp (realNeg t))
        (fun t => realNeg (realExp (realNeg t)))
        a b ω := by
  refine ⟨fun k => realBound (realExp (realNeg a)) * (k + 1) - 1, ?_⟩
  have hBase := hasUniformDeriv_exp (realNeg b) (realNeg a)
  intro k x y hax hxb hay hyb hxy
  have hNegLe : ∀ {u v : CauchyReal}, u ≤ᵣ v → realNeg v ≤ᵣ realNeg u := fun {u v} huv => by
    have hSub := realSub_nonneg_of_realLe huv
    have hId : realSub v u ≈ᵣ realSub (realNeg u) (realNeg v) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun r => match r with | 0 => u.seq n | _ => v.seq n)
          (.sub (cmoPVar 1) (cmoPVar 0))
          (.sub (.neg (cmoPVar 0)) (.neg (cmoPVar 1))) rfl)
    exact realLe_of_realSub_nonneg (realLe_congr (realEquiv_refl realZero) hId hSub)
  have hNegSubId : realSub (realNeg y) (realNeg x) ≈ᵣ realNeg (realSub y x) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with | 0 => x.seq n | _ => y.seq n)
        (.sub (.neg (cmoPVar 1)) (.neg (cmoPVar 0)))
        (.neg (.sub (cmoPVar 1) (cmoPVar 0))) rfl)
  have hAbsNeg : realAbs (realSub (realNeg y) (realNeg x)) ≈ᵣ realAbs (realSub y x) :=
    realEquiv_trans (realAbs_congr hNegSubId) (realAbs_neg (realSub y x))
  have hEst := hBase k (realNeg x) (realNeg y)
    (hNegLe hxb) (hNegLe hax) (hNegLe hyb) (hNegLe hay)
    (realLe_congr (realEquiv_symm hAbsNeg) (realEquiv_refl _) hxy)
  have hRemId :
      realSub (realSub (realExp (realNeg y)) (realExp (realNeg x)))
        (realMul (realNeg (realExp (realNeg x))) (realSub y x)) ≈ᵣ
      realSub (realSub (realExp (realNeg y)) (realExp (realNeg x)))
        (realMul (realExp (realNeg x)) (realSub (realNeg y) (realNeg x))) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq
        (fun r => match r with
          | 0 => (realExp (realNeg y)).seq n
          | 1 => (realExp (realNeg x)).seq n
          | 2 => x.seq n | _ => y.seq n)
        (.sub (.sub (cmoPVar 0) (cmoPVar 1))
              (.mul (.neg (cmoPVar 1)) (.sub (cmoPVar 3) (cmoPVar 2))))
        (.sub (.sub (cmoPVar 0) (cmoPVar 1))
              (.mul (cmoPVar 1) (.sub (.neg (cmoPVar 3)) (.neg (cmoPVar 2))))) rfl)
  exact realLe_congr (realAbs_congr (realEquiv_symm hRemId))
    (realMul_congr (realEquiv_refl _) hAbsNeg) hEst

/-- Exact autonomous damped-spiral continuum trajectory `v(t) = (e^{-t} cos t, e^{-t} sin t)`. -/
def twoNodeSpiralExact (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  if i.val = 0 then realMul (realExp (realNeg t)) (realCos t)
  else realMul (realExp (realNeg t)) (realSin t)

def twoNodeSpiralD1 (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  let v0 := twoNodeSpiralExact cmoFin2Zero t
  let v1 := twoNodeSpiralExact cmoFin2One t
  if i.val = 0 then realNeg (realAdd v0 v1) else realSub v0 v1

def twoNodeSpiralD2 (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  let v0 := twoNodeSpiralExact cmoFin2Zero t
  let v1 := twoNodeSpiralExact cmoFin2One t
  if i.val = 0 then realMul cmoTwo v1 else realNeg (realMul cmoTwo v0)

def twoNodeSpiralD3 (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  let v0 := twoNodeSpiralExact cmoFin2Zero t
  let v1 := twoNodeSpiralExact cmoFin2One t
  if i.val = 0 then realMul cmoTwo (realSub v0 v1) else realMul cmoTwo (realAdd v0 v1)

private theorem cmo_exists_hasUniformDeriv_mul
    {f f' g g' : CauchyReal → CauchyReal} {a b : CauchyReal} {ωf ωg : Nat → Nat}
    (hab_pos : RealPos (realSub b a))
    (hf : HasUniformDeriv f f' a b ωf)
    (hg : HasUniformDeriv g g' a b ωg) :
    ∃ ω : Nat → Nat,
      HasUniformDeriv
        (fun x => realMul (f x) (g x))
        (fun x => realAdd (realMul (f' x) (g x)) (realMul (f x) (g' x)))
        a b ω :=
  ⟨_, hasUniformDeriv_mul_auto hab_pos hf hg⟩

private theorem twoNodeAutonomousSpiral_kcl_algebra (v : Fin 2 → CauchyReal) :
    (realMul realOne (realNeg (realAdd (v cmoFin2Zero) (v cmoFin2One))) ≈ᵣ
      realSub realZero (mnaPassiveCurrent twoNodeAutonomousSpiralNet v cmoFin2Zero)) ∧
    (realMul realOne (realSub (v cmoFin2Zero) (v cmoFin2One)) ≈ᵣ
      realSub realZero (mnaPassiveCurrent twoNodeAutonomousSpiralNet v cmoFin2One)) :=
  ⟨_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
     cmo_poly_seq_eq
       (fun k => match k with | 0 => (v cmoFin2Zero).seq n | _ => (v cmoFin2One).seq n)
       (.mul cmoPOne (.neg (.add (cmoPVar 0) (cmoPVar 1))))
       (.sub cmoPZero
         (.add (.add (.add cmoPZero (.mul cmoPZero (cmoPVar 0))) (.mul cmoPOne (cmoPVar 1)))
               (.add (.mul cmoPOne (cmoPVar 0)) cmoPZero))) rfl),
   _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
     cmo_poly_seq_eq
       (fun k => match k with | 0 => (v cmoFin2Zero).seq n | _ => (v cmoFin2One).seq n)
       (.mul cmoPOne (.sub (cmoPVar 0) (cmoPVar 1)))
       (.sub cmoPZero
         (.add (.add (.add cmoPZero (.mul (.neg cmoPOne) (cmoPVar 0))) (.mul cmoPZero (cmoPVar 1)))
               (.add (.mul cmoPOne (cmoPVar 1)) cmoPZero))) rfl)⟩

private theorem cmo_deriv_congr {f f' : CauchyReal → CauchyReal}
    {a b : CauchyReal} {ω : Nat → Nat}
    (hd : HasUniformDeriv f f' a b ω)
    (g g' : CauchyReal → CauchyReal)
    (hf : ∀ x, a ≤ᵣ x → x ≤ᵣ b → f x ≈ᵣ g x)
    (hf' : ∀ x, a ≤ᵣ x → x ≤ᵣ b → f' x ≈ᵣ g' x) :
    HasUniformDeriv g g' a b ω :=
  hasUniformDeriv_congr hf hf' hd

theorem twoNodeAutonomousSpiral_isC3Solution :
    ∃ (ω1 ω2 ω3 : Fin 2 → Nat → Nat),
      IsContinuumMnaC3SolutionOn
        twoNodeAutonomousSpiralNet
        (fun _ _ => realZero)
        twoNodeSpiralExact twoNodeSpiralD1 twoNodeSpiralD2 twoNodeSpiralD3
        realZero realOne ω1 ω2 ω3 := by
  obtain ⟨_, hExpNeg⟩ := cmo_hasUniformDeriv_exp_neg realZero realOne
  have hCos := hasUniformDeriv_cos realZero realOne
  have hSin := hasUniformDeriv_sin realZero realOne
  obtain ⟨ω1_0, hProd0Raw⟩ := cmo_exists_hasUniformDeriv_mul cmoUnitIntervalPos hExpNeg hCos
  obtain ⟨ω1_1, hProd1Raw⟩ := cmo_exists_hasUniformDeriv_mul cmoUnitIntervalPos hExpNeg hSin
  have hD1_0 := cmo_deriv_congr hProd0Raw
    (twoNodeSpiralExact cmoFin2Zero) (twoNodeSpiralD1 cmoFin2Zero)
    (fun _ _ _ => realEquiv_refl _)
    (fun t _ _ =>
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => (realExp (realNeg t)).seq n
            | 1 => (realCos t).seq n | _ => (realSin t).seq n)
          (.add (.mul (.neg (cmoPVar 0)) (cmoPVar 1))
                (.mul (cmoPVar 0) (.neg (cmoPVar 2))))
          (.neg (.add (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 0) (cmoPVar 2)))) rfl))
  have hD1_1 := cmo_deriv_congr hProd1Raw
    (twoNodeSpiralExact cmoFin2One) (twoNodeSpiralD1 cmoFin2One)
    (fun _ _ _ => realEquiv_refl _)
    (fun t _ _ =>
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => (realExp (realNeg t)).seq n
            | 1 => (realCos t).seq n | _ => (realSin t).seq n)
          (.add (.mul (.neg (cmoPVar 0)) (cmoPVar 2))
                (.mul (cmoPVar 0) (cmoPVar 1)))
          (.sub (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 0) (cmoPVar 2))) rfl))
  have hD2_0 := cmo_deriv_congr (hasUniformDeriv_neg (hasUniformDeriv_add hD1_0 hD1_1))
    (twoNodeSpiralD1 cmoFin2Zero) (twoNodeSpiralD2 cmoFin2Zero)
    (fun _ _ _ => realEquiv_refl _)
    (fun t _ _ =>
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => (twoNodeSpiralExact cmoFin2Zero t).seq n
            | _ => (twoNodeSpiralExact cmoFin2One t).seq n)
          (.neg (.add (.neg (.add (cmoPVar 0) (cmoPVar 1)))
                      (.sub (cmoPVar 0) (cmoPVar 1))))
          (.mul cmoPTwo (cmoPVar 1)) rfl))
  have hD2_1 := cmo_deriv_congr (hasUniformDeriv_sub hD1_0 hD1_1)
    (twoNodeSpiralD1 cmoFin2One) (twoNodeSpiralD2 cmoFin2One)
    (fun _ _ _ => realEquiv_refl _)
    (fun t _ _ =>
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => (twoNodeSpiralExact cmoFin2Zero t).seq n
            | _ => (twoNodeSpiralExact cmoFin2One t).seq n)
          (.sub (.neg (.add (cmoPVar 0) (cmoPVar 1)))
                (.sub (cmoPVar 0) (cmoPVar 1)))
          (.neg (.mul cmoPTwo (cmoPVar 0))) rfl))
  have hD3_0 := cmo_deriv_congr (hasUniformDeriv_add hD1_1 hD1_1)
    (twoNodeSpiralD2 cmoFin2Zero) (twoNodeSpiralD3 cmoFin2Zero)
    (fun t _ _ =>
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun _ => (twoNodeSpiralExact cmoFin2One t).seq n)
          (.add (cmoPVar 0) (cmoPVar 0))
          (.mul cmoPTwo (cmoPVar 0)) rfl))
    (fun t _ _ =>
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => (twoNodeSpiralExact cmoFin2Zero t).seq n
            | _ => (twoNodeSpiralExact cmoFin2One t).seq n)
          (.add (.sub (cmoPVar 0) (cmoPVar 1)) (.sub (cmoPVar 0) (cmoPVar 1)))
          (.mul cmoPTwo (.sub (cmoPVar 0) (cmoPVar 1))) rfl))
  have hD3_1 := cmo_deriv_congr (hasUniformDeriv_neg (hasUniformDeriv_add hD1_0 hD1_0))
    (twoNodeSpiralD2 cmoFin2One) (twoNodeSpiralD3 cmoFin2One)
    (fun t _ _ =>
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun _ => (twoNodeSpiralExact cmoFin2Zero t).seq n)
          (.neg (.add (cmoPVar 0) (cmoPVar 0)))
          (.neg (.mul cmoPTwo (cmoPVar 0))) rfl))
    (fun t _ _ =>
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun k => match k with
            | 0 => (twoNodeSpiralExact cmoFin2Zero t).seq n
            | _ => (twoNodeSpiralExact cmoFin2One t).seq n)
          (.neg (.add (.neg (.add (cmoPVar 0) (cmoPVar 1)))
                      (.neg (.add (cmoPVar 0) (cmoPVar 1)))))
          (.mul cmoPTwo (.add (cmoPVar 0) (cmoPVar 1))) rfl))
  obtain ⟨ω2_0, hD2_0'⟩ : ∃ ω, HasUniformDeriv _ _ _ _ ω := ⟨_, hD2_0⟩
  obtain ⟨ω2_1, hD2_1'⟩ : ∃ ω, HasUniformDeriv _ _ _ _ ω := ⟨_, hD2_1⟩
  obtain ⟨ω3_0, hD3_0'⟩ : ∃ ω, HasUniformDeriv _ _ _ _ ω := ⟨_, hD3_0⟩
  obtain ⟨ω3_1, hD3_1'⟩ : ∃ ω, HasUniformDeriv _ _ _ _ ω := ⟨_, hD3_1⟩
  refine
    ⟨fun i => if i.val = 0 then ω1_0 else ω1_1,
     fun i => if i.val = 0 then ω2_0 else ω2_1,
     fun i => if i.val = 0 then ω3_0 else ω3_1,
     { intervalOrd := _root_.AxiomaticCircuits.shared_754_realZero_le_one
       hasDeriv1 := fun i => by
         cases cmo_fin2_cases i with
         | inl hi0 => rw [hi0]; exact hD1_0
         | inr hi1 => rw [hi1]; exact hD1_1
       hasDeriv2 := fun i => by
         cases cmo_fin2_cases i with
         | inl hi0 => rw [hi0]; exact hD2_0'
         | inr hi1 => rw [hi1]; exact hD2_1'
       hasDeriv3 := fun i => by
         cases cmo_fin2_cases i with
         | inl hi0 => rw [hi0]; exact hD3_0'
         | inr hi1 => rw [hi1]; exact hD3_1'
       kclOde := fun i t _ _ => by
         cases cmo_fin2_cases i with
         | inl hi0 =>
             rw [hi0]
             exact (twoNodeAutonomousSpiral_kcl_algebra (fun k => twoNodeSpiralExact k t)).1
         | inr hi1 =>
             rw [hi1]
             exact (twoNodeAutonomousSpiral_kcl_algebra (fun k => twoNodeSpiralExact k t)).2 }⟩

/-- Closed-form `2 × 2` Schur/Cramer determinant `Δ(h) = (2 + h)^2 + h^2` for autonomous
    implicit-midpoint stepping on `twoNodeAutonomousSpiralNet`. -/
def twoNodeSpiralDet (h : CauchyReal) : CauchyReal :=
  realAdd (realMul (realAdd cmoTwo h) (realAdd cmoTwo h)) (realMul h h)

/-- Unconditional `RealPos` witness for `twoNodeSpiralDet h`: `(2 + q)^2 + q^2 = 2(q + 1)^2 + 2 ≥ 1`. -/
def twoNodeSpiralDetPos (h : CauchyReal) : RealPos (twoNodeSpiralDet h) :=
  ⟨0, 0, fun n _ => by
    let q := h.seq n
    have hId : ((1 + 1 + q) * (1 + 1 + q) + q * q) =
        ((q + 1) * (q + 1) + (q + 1) * (q + 1)) + (1 + 1) :=
      cmo_poly_seq_eq (fun _ => q)
        (.add (.mul (.add cmoPTwo (cmoPVar 0)) (.add cmoPTwo (cmoPVar 0)))
              (.mul (cmoPVar 0) (cmoPVar 0)))
        (.add (.add (.mul (.add (cmoPVar 0) cmoPOne) (.add (cmoPVar 0) cmoPOne))
                    (.mul (.add (cmoPVar 0) cmoPOne) (.add (cmoPVar 0) cmoPOne)))
              cmoPTwo) rfl
    show invSucc 0 ≤ (1 + 1 + q) * (1 + 1 + q) + q * q
    rw [hId]
    have hSqNn : (0 : FieldLeanRat) ≤ (q + 1) * (q + 1) :=
      (realOfRat_le_iff 0 ((q + 1) * (q + 1))).mp
        (realLe_congr (realEquiv_refl realZero)
          (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => rfl))
          (realSq_nonneg (realOfRat (q + 1))))
    have h2SqNn : (0 : FieldLeanRat) ≤ (q + 1) * (q + 1) + (q + 1) * (q + 1) := by
      have ha := ord_add_le_add_right hSqNn ((q + 1) * (q + 1))
      rw [zero_add] at ha
      exact _root_.AxiomaticCircuits.cdi_rat_le_trans hSqNn ha
    have h1le2 : invSucc 0 ≤ (1 : FieldLeanRat) + 1 :=
      @of_decide_eq_true _ (instDecidableLeFieldLeanRat (invSucc 0) ((1 : FieldLeanRat) + 1)) rfl
    have hAdd := ord_add_le_add_right h2SqNn ((1 : FieldLeanRat) + 1)
    rw [zero_add] at hAdd
    exact _root_.AxiomaticCircuits.cdi_rat_le_trans h1le2 hAdd⟩

/-- Exact closed-form implicit-midpoint stage `(uNext, uMid)` for `twoNodeAutonomousSpiralNet`. -/
def twoNodeSpiralStep (h : CauchyReal) (uPrev : Fin 2 → CauchyReal) :
    (Fin 2 → CauchyReal) × (Fin 2 → CauchyReal) :=
  let detInv := realInvPos (twoNodeSpiralDet h) (twoNodeSpiralDetPos h)
  let x := uPrev cmoFin2Zero
  let y := uPrev cmoFin2One
  let a := realAdd cmoTwo h
  let uMid0 := realMul detInv (realSub (realMul (realMul cmoTwo a) x) (realMul (realMul cmoTwo h) y))
  let uMid1 := realMul detInv (realAdd (realMul (realMul cmoTwo h) x) (realMul (realMul cmoTwo a) y))
  let uMid : Fin 2 → CauchyReal := fun i => if i.val = 0 then uMid0 else uMid1
  let uNext : Fin 2 → CauchyReal := fun i => realSub (realAdd (uMid i) (uMid i)) (uPrev i)
  (uNext, uMid)

private def cmoSpiralCramer0LhsP : AlgebraStd.PolyExpr :=
  let h := cmoPVar 0
  let x := cmoPVar 1
  let y := cmoPVar 2
  let di := cmoPVar 3
  let a := AlgebraStd.PolyExpr.add cmoPTwo h
  let m0 := AlgebraStd.PolyExpr.mul di (.sub (.mul (.mul cmoPTwo a) x) (.mul (.mul cmoPTwo h) y))
  let m1 := AlgebraStd.PolyExpr.mul di (.add (.mul (.mul cmoPTwo h) x) (.mul (.mul cmoPTwo a) y))
  let n0 := AlgebraStd.PolyExpr.sub (.add m0 m0) x
  let f0 := AlgebraStd.PolyExpr.add
    (.add (.add cmoPZero (.mul cmoPZero m0)) (.mul cmoPOne m1))
    (.add (.mul cmoPOne m0) cmoPZero)
  .sub (.mul cmoPOne (.sub n0 x)) (.mul h (.sub cmoPZero f0))

private def cmoSpiralCramer0RhsP : AlgebraStd.PolyExpr :=
  let h := cmoPVar 0
  let x := cmoPVar 1
  let di := cmoPVar 3
  let a := AlgebraStd.PolyExpr.add cmoPTwo h
  let det := AlgebraStd.PolyExpr.add (.mul a a) (.mul h h)
  .mul (.mul cmoPTwo x) (.sub (.mul det di) cmoPOne)

private theorem cmoSpiralCramer0_norm_eq :
    AlgebraStd.normalizePoly cmoSpiralCramer0LhsP =
      AlgebraStd.normalizePoly cmoSpiralCramer0RhsP := rfl

private def cmoSpiralCramer1LhsP : AlgebraStd.PolyExpr :=
  let h := cmoPVar 0
  let x := cmoPVar 1
  let y := cmoPVar 2
  let di := cmoPVar 3
  let a := AlgebraStd.PolyExpr.add cmoPTwo h
  let m0 := AlgebraStd.PolyExpr.mul di (.sub (.mul (.mul cmoPTwo a) x) (.mul (.mul cmoPTwo h) y))
  let m1 := AlgebraStd.PolyExpr.mul di (.add (.mul (.mul cmoPTwo h) x) (.mul (.mul cmoPTwo a) y))
  let n1 := AlgebraStd.PolyExpr.sub (.add m1 m1) y
  let f1 := AlgebraStd.PolyExpr.add
    (.add (.add cmoPZero (.mul (.neg cmoPOne) m0)) (.mul cmoPZero m1))
    (.add (.mul cmoPOne m1) cmoPZero)
  .sub (.mul cmoPOne (.sub n1 y)) (.mul h (.sub cmoPZero f1))

private def cmoSpiralCramer1RhsP : AlgebraStd.PolyExpr :=
  let h := cmoPVar 0
  let y := cmoPVar 2
  let di := cmoPVar 3
  let a := AlgebraStd.PolyExpr.add cmoPTwo h
  let det := AlgebraStd.PolyExpr.add (.mul a a) (.mul h h)
  .mul (.mul cmoPTwo y) (.sub (.mul det di) cmoPOne)

private theorem cmoSpiralCramer1_norm_eq :
    AlgebraStd.normalizePoly cmoSpiralCramer1LhsP =
      AlgebraStd.normalizePoly cmoSpiralCramer1RhsP := rfl

theorem twoNodeSpiralStep_isMidpointStep {h : CauchyReal}
    (hh : realZero ≤ᵣ h) (uPrev : Fin 2 → CauchyReal) :
    IsItohAbeMidpointStep
      twoNodeAutonomousSpiralNet h (fun _ => realZero) uPrev
      (twoNodeSpiralStep h uPrev).1 (twoNodeSpiralStep h uPrev).2 := by
  let st := twoNodeSpiralStep h uPrev
  let det := twoNodeSpiralDet h
  let detInv := realInvPos det (twoNodeSpiralDetPos h)
  have hDetCancel : realSub (realMul det detInv) realOne ≈ᵣ realZero :=
    _root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv (realMul_invPos_cancel det (twoNodeSpiralDetPos h))
  refine
    { stepNonneg := hh
      midpointRel := fun i =>
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun k => match k with | 0 => (st.2 i).seq n | _ => (uPrev i).seq n)
            (.add (cmoPVar 0) (cmoPVar 0))
            (.add (.sub (.add (cmoPVar 0) (cmoPVar 0)) (cmoPVar 1)) (cmoPVar 1)) rfl)
      stepKcl := fun i => ?_ }
  cases cmo_fin2_cases i with
  | inl hi0 =>
      rw [hi0]
      have hId0 :
          realSub
            (realMul realOne (realSub (st.1 cmoFin2Zero) (uPrev cmoFin2Zero)))
            (realMul h (realSub realZero
              (mnaPassiveCurrent twoNodeAutonomousSpiralNet st.2 cmoFin2Zero))) ≈ᵣ
          realMul (realMul cmoTwo (uPrev cmoFin2Zero)) (realSub (realMul det detInv) realOne) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => h.seq n | 1 => (uPrev cmoFin2Zero).seq n
              | 2 => (uPrev cmoFin2One).seq n | _ => detInv.seq n)
            cmoSpiralCramer0LhsP cmoSpiralCramer0RhsP cmoSpiralCramer0_norm_eq)
      exact _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv
        (realEquiv_trans hId0
          (realEquiv_trans (realMul_congr (realEquiv_refl _) hDetCancel)
            (realMul_zero_right _)))
  | inr hi1 =>
      rw [hi1]
      have hId1 :
          realSub
            (realMul realOne (realSub (st.1 cmoFin2One) (uPrev cmoFin2One)))
            (realMul h (realSub realZero
              (mnaPassiveCurrent twoNodeAutonomousSpiralNet st.2 cmoFin2One))) ≈ᵣ
          realMul (realMul cmoTwo (uPrev cmoFin2One)) (realSub (realMul det detInv) realOne) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun k => match k with
              | 0 => h.seq n | 1 => (uPrev cmoFin2Zero).seq n
              | 2 => (uPrev cmoFin2One).seq n | _ => detInv.seq n)
            cmoSpiralCramer1LhsP cmoSpiralCramer1RhsP cmoSpiralCramer1_norm_eq)
      exact _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv
        (realEquiv_trans hId1
          (realEquiv_trans (realMul_congr (realEquiv_refl _) hDetCancel)
            (realMul_zero_right _)))

/-- Multi-step autonomous implicit-midpoint trajectory starting at `(1, 0)`. -/
def twoNodeAutonomousMidpointGrid (h : CauchyReal) : Nat → Fin 2 → CauchyReal
  | 0 => fun i => if i.val = 0 then realOne else realZero
  | n + 1 => (twoNodeSpiralStep h (twoNodeAutonomousMidpointGrid h n)).1

def twoNodeAutonomousMidpointStage (h : CauchyReal) (n : Nat) : Fin 2 → CauchyReal :=
  (twoNodeSpiralStep h (twoNodeAutonomousMidpointGrid h n)).2

/-- **Uniform Multi-Step Autonomous Damped-Spiral `O(h^2)` Convergence Witness**:
    Produces a single `(N, h)`-independent constant `errConst ≥ᵣ 0` such that for ANY
    step count `N : Nat` and ANY positive step size `h` with `N · h ≤ᵣ 1` (for instance
    `h = 1/(N + 1)`), the autonomous (`s ≡ 0`) multi-step implicit-midpoint trajectory
    `twoNodeAutonomousMidpointGrid h N` starting from `(1, 0)` converges globally at
    uniform `O(h^2)` (`h^4` squared capacitive energy and `l^2` error) to the exact
    transcendental damped-spiral continuum trajectory `(e^{-N h} cos(N h), e^{-N h} sin(N h))`. -/
theorem twoNodeAutonomousSpiral_converges_order2 :
    ∃ errConst : CauchyReal,
      realZero ≤ᵣ errConst ∧
      ∀ (N : Nat) {h : CauchyReal}
        (_hhPos : RealPos h)
        (_hHorizon : realMul (realOfNat N) h ≤ᵣ realOne),
        let errN : Fin 2 → CauchyReal := fun i =>
          realSub (twoNodeAutonomousMidpointGrid h N i)
            (twoNodeSpiralExact i (cmoGridTime realZero h N))
        let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
        (realMul cmoTwo (cmoWeightedEnergy 2 twoNodeAutonomousSpiralNet.cap errN) ≤ᵣ
          realMul errConst hPow4) ∧
        (realMul (realMul cmoTwo twoNodeAutonomousSpiralNet.capLower) (cmoDot 2 errN errN) ≤ᵣ
          realMul errConst hPow4) := by
  obtain ⟨ω1, ω2, ω3, hC3⟩ := twoNodeAutonomousSpiral_isC3Solution
  let hOnePos : RealPos realOne := realPos_of_rat_pos (ratNatCast_pos 0)
  obtain ⟨mTruncSq, hmNn, hConvAll⟩ := itohAbe_midpoint_converges_of_c3_continuumMna
    twoNodeAutonomousSpiralNet
    hOnePos cmoUnitIntervalPos hC3
    twoNodeAutonomousSpiralNet_isLipschitz
    (fun _ => realLe_refl realOne)
  let T := realSub realOne realZero
  let errConst := realMul T (realMul (realInvPos realOne hOnePos) (realMul (realOfNat 2) mTruncSq))
  have hTNn : realZero ≤ᵣ T := realSub_nonneg_of_realLe _root_.AxiomaticCircuits.shared_754_realZero_le_one
  have hConstNn : realZero ≤ᵣ errConst :=
    realMul_nonneg hTNn
      (realMul_nonneg ((cmo_pos_and_invPos_nonneg hOnePos).2)
        (realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg 2) hmNn))
  refine ⟨errConst, hConstNn, ?_⟩
  intro N h hhPos hHorizon
  have hhNn : realZero ≤ᵣ h := (cmo_pos_and_invPos_nonneg hhPos).1
  have hGridEnd : cmoGridTime realZero h N ≤ᵣ realOne :=
    realLe_congr (realEquiv_symm (realZero_add _)) (realEquiv_refl realOne) hHorizon
  have hInit : ∀ i : Fin 2,
      twoNodeAutonomousMidpointGrid h 0 i ≈ᵣ twoNodeSpiralExact i realZero := by
    intro i
    have hExp0 : realExp (realNeg realZero) ≈ᵣ realOne :=
      realEquiv_trans (realExp_congr realNeg_zero) realExp_zero
    cases cmo_fin2_cases i with
    | inl hi0 =>
        rw [hi0]
        show realOne ≈ᵣ realMul (realExp (realNeg realZero)) (realCos realZero)
        exact realEquiv_symm
          (realEquiv_trans (realMul_congr hExp0 realCos_zero) (realOne_mul realOne))
    | inr hi1 =>
        rw [hi1]
        show realZero ≈ᵣ realMul (realExp (realNeg realZero)) (realSin realZero)
        exact realEquiv_symm
          (realEquiv_trans (realMul_congr hExp0 realSin_zero) (realMul_zero_right realOne))
  have hSteps : ∀ n : Nat, n < N →
      IsItohAbeMidpointStep twoNodeAutonomousSpiralNet h
        (cmoSampleSrcMid (fun _ _ => realZero) realZero h n)
        (twoNodeAutonomousMidpointGrid h n)
        (twoNodeAutonomousMidpointGrid h (n + 1))
        (twoNodeAutonomousMidpointStage h n) :=
    fun n _ => twoNodeSpiralStep_isMidpointStep hhNn (twoNodeAutonomousMidpointGrid h n)
  exact hConvAll N hhPos hGridEnd hInit hSteps

/-! ### Section 10: Constructive Multi-Step Banach–Picard Grid Convergence & Nonlinear Josephson-Shunted Kepler Witness -/

private theorem cmo_realSin_abs_sub_le_of_le {a b : CauchyReal} (hab : a ≤ᵣ b) :
    realAbs (realSub (realSin b) (realSin a)) ≤ᵣ realSub b a := by
  have hCosUc :=
    hasUniformDeriv_uniformlyContinuousOn_of_bound (M := 1) (hasUniformDeriv_cos a b)
      (fun t _ _ =>
        realLe_congr (realEquiv_symm (realAbs_neg (realSin t)))
          _root_.AxiomaticCircuits.shared_18_cc_one_eq_realOfNat_one (realSin_abs_le_one t))
  have hFtc := ftc_constructive hab (hasUniformDeriv_sin a b) hCosUc
  have hIntBd := constructiveIntegral_abs_le hab hCosUc (fun t _ _ => realCos_abs_le_one t)
  exact realLe_congr (realAbs_congr hFtc) (realOne_mul (realSub b a)) hIntBd

private theorem cmo_realSin_sub_split (a b c : CauchyReal) :
    realSub (realSin b) (realSin a) ≈ᵣ
      realAdd (realSub (realSin b) (realSin c)) (realNeg (realSub (realSin a) (realSin c))) :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
    cmo_poly_seq_eq
      (fun r => match r with
        | 0 => (realSin b).seq n | 1 => (realSin a).seq n | _ => (realSin c).seq n)
      (.sub (cmoPVar 0) (cmoPVar 1))
      (.add (.sub (cmoPVar 0) (cmoPVar 2)) (.neg (.sub (cmoPVar 1) (cmoPVar 2)))) rfl)

/-- **Global `1`-Lipschitz Continuity of `realSin` on `CauchyReal`**:
    Proves `|sin y - sin x| ≤ᵣ |y - x|` constructively for all `x, y : CauchyReal` via
    `ccRealMin`, `ftc_constructive`, and `realCos_abs_le_one` with zero trichotomy or LPO. -/
theorem realSin_abs_sub_le (x y : CauchyReal) :
    realAbs (realSub (realSin y) (realSin x)) ≤ᵣ realAbs (realSub y x) := by
  have hy := cmo_realSin_abs_sub_le_of_le (cc_realMin_le_right x y)
  have hx := cmo_realSin_abs_sub_le_of_le (cc_realMin_le_left x y)
  have hSplit := cmo_realSin_sub_split x y (ccRealMin x y)
  have hMinSum :
      realAdd (realSub y (ccRealMin x y)) (realSub x (ccRealMin x y)) ≈ᵣ
        realAbs (realSub y x) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n => by
      let p := x.seq n
      let q := y.seq n
      show (q - (-(ratMax (-p) (-q)))) + (p - (-(ratMax (-p) (-q)))) = ratAbs (q - p)
      unfold ratMax
      cases instDecidableLeFieldLeanRat (-p) (-q) with
      | isTrue hle =>
          rw [neg_neg, sub_self, zero_add]
          have hnn : (0 : FieldLeanRat) ≤ p - q := by
            have hp := ord_add_le_add_right hle p
            rwa [neg_add_cancel, add_comm (-q) p, ← sub_eq_add_neg] at hp
          rw [ratAbs_sub_comm, ratAbs_of_nonneg hnn]
      | isFalse hnot =>
          rw [neg_neg, sub_self, add_zero]
          have hle' : -q ≤ -p := by
            cases OrderedField.lt_trichotomy (-p) (-q) with
            | inl hlt => exact False.elim (hnot (le_of_lt hlt))
            | inr hrest =>
                cases hrest with
                | inl heq => rw [heq]; exact le_refl _
                | inr hgt => exact le_of_lt hgt
          have hnn : (0 : FieldLeanRat) ≤ q - p := by
            have hp := ord_add_le_add_right hle' q
            rwa [neg_add_cancel, add_comm (-p) q, ← sub_eq_add_neg] at hp
          rw [ratAbs_of_nonneg hnn])
  exact realLe_trans (realLe_of_equiv (realAbs_congr hSplit))
    (realLe_trans
      (realAbs_add_le (realSub (realSin y) (realSin (ccRealMin x y)))
        (realNeg (realSub (realSin x) (realSin (ccRealMin x y)))))
      (realLe_congr
        (realAdd_congr (realEquiv_refl _)
          (realEquiv_symm (realAbs_neg (realSub (realSin x) (realSin (ccRealMin x y))))))
        hMinSum
        (realAdd_le_add hy hx)))

/-- **Constructive Multi-Step Banach–Picard Implicit-Midpoint Grid Integrator**:
    Recursively iterates `solveItohAbeMidpointStep_picard` across arbitrary step counts `n : Nat`
    directly from initial state `u0` and sampled midpoint sources `cmoSampleSrcMid src t0 h n`. -/
def solveItohAbeMidpointGrid_picard {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal}
    (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hStepCond : realMul h lipF ≤ᵣ net.capLower)
    (src : Fin V → CauchyReal → CauchyReal)
    (t0 : CauchyReal)
    (u0 : Fin V → CauchyReal) : Nat → Fin V → CauchyReal
  | 0 => u0
  | n + 1 =>
      (solveItohAbeMidpointStep_picard net hCapPos hh hLip hStepCond
        (cmoSampleSrcMid src t0 h n)
        (solveItohAbeMidpointGrid_picard net hCapPos hh hLip hStepCond src t0 u0 n)).1

/-- Midpoint stage `uMid n` computed at step `n` by `solveItohAbeMidpointGrid_picard`. -/
def solveItohAbeMidpointStage_picard {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal}
    (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hStepCond : realMul h lipF ≤ᵣ net.capLower)
    (src : Fin V → CauchyReal → CauchyReal)
    (t0 : CauchyReal)
    (u0 : Fin V → CauchyReal)
    (n : Nat) : Fin V → CauchyReal :=
  (solveItohAbeMidpointStep_picard net hCapPos hh hLip hStepCond
    (cmoSampleSrcMid src t0 h n)
    (solveItohAbeMidpointGrid_picard net hCapPos hh hLip hStepCond src t0 u0 n)).2

/-- Every step of `solveItohAbeMidpointGrid_picard` satisfies `IsItohAbeMidpointStep`. -/
theorem solveItohAbeMidpointGrid_picard_step {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal}
    (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hStepCond : realMul h lipF ≤ᵣ net.capLower)
    (src : Fin V → CauchyReal → CauchyReal)
    (t0 : CauchyReal)
    (u0 : Fin V → CauchyReal)
    (n : Nat) :
    IsItohAbeMidpointStep net h
      (cmoSampleSrcMid src t0 h n)
      (solveItohAbeMidpointGrid_picard net hCapPos hh hLip hStepCond src t0 u0 n)
      (solveItohAbeMidpointGrid_picard net hCapPos hh hLip hStepCond src t0 u0 (n + 1))
      (solveItohAbeMidpointStage_picard net hCapPos hh hLip hStepCond src t0 u0 n) :=
  (solveItohAbeMidpointStep_picard_spec net hCapPos hh hLip hStepCond
    (cmoSampleSrcMid src t0 h n)
    (solveItohAbeMidpointGrid_picard net hCapPos hh hLip hStepCond src t0 u0 n)).1

/-- **End-to-End Uniform Unconditional (`g_min = 0`) Multi-Step Banach–Picard `O(h^2)` Convergence**:
    Produces a single `(N, h, u0)`-independent truncation constant `mTruncSq ≥ᵣ 0` such that
    for all `N`, `h > 0` with `h * lipF ≤ᵣ net.capLower` and `t0 + N h ≤ᵣ t1`, and any
    initial vector `u0 ≈ᵣ v(t0)`, the constructive Picard trajectory `solveItohAbeMidpointGrid_picard`
    converges globally at uniform `O(h^2)` with zero externally supplied discrete grid witnesses. -/
theorem picardMidpointGrid_converges_unconditional_of_c3 {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 lipF : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    (hCapPos : RealPos net.capLower)
    (htPos : RealPos (realSub t1 t0))
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF) :
    ∃ mTruncSq : CauchyReal,
      realZero ≤ᵣ mTruncSq ∧
      ∀ (N : Nat) {h : CauchyReal} {u0 : Fin V → CauchyReal}
        (hhPos : RealPos h)
        (hStepCond : realMul h lipF ≤ᵣ net.capLower)
        (_hGridEnd : cmoGridTime t0 h N ≤ᵣ t1)
        (_hInit : ∀ i : Fin V, u0 i ≈ᵣ v i t0),
        let uGrid := solveItohAbeMidpointGrid_picard net hCapPos
          (cmo_pos_and_invPos_nonneg hhPos).1 hLip hStepCond src t0 u0
        let T := realSub t1 t0
        let errN : Fin V → CauchyReal :=
          fun i => realSub (uGrid N i) (cmoSampleExactGrid v t0 h N i)
        let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
        let errConst : CauchyReal :=
          realMul (realMul T T)
            (realMul (realInvPos net.capLower hCapPos) (realMul (realOfNat V) mTruncSq))
        (cmoWeightedEnergy V net.cap errN ≤ᵣ realMul errConst hPow4) ∧
        (realMul net.capLower (cmoDot V errN errN) ≤ᵣ realMul errConst hPow4) := by
  obtain ⟨mTruncSq, hmNn, hConvAll⟩ :=
    itohAbe_midpoint_converges_unconditional_of_c3 net hCapPos htPos hSol hLip
  exact ⟨mTruncSq, hmNn, fun N _ u0 hhPos hStepCond hGridEnd hInit =>
    hConvAll N hhPos hGridEnd hInit (fun n _ =>
      solveItohAbeMidpointGrid_picard_step net hCapPos
        (cmo_pos_and_invPos_nonneg hhPos).1 hLip hStepCond src t0 u0 n)⟩

/-- **End-to-End Uniform Damped Linear-in-`T` Multi-Step Banach–Picard `O(h^2)` Convergence**:
    Produces a single `(N, h, u0)`-independent truncation constant `mTruncSq ≥ᵣ 0` proving
    global `O(h^4)` squared energy and `l^2` convergence uniformly across all `N`, `h > 0`
    (`h * lipF ≤ᵣ net.capLower`, `t0 + N h ≤ᵣ t1`), and `u0 ≈ᵣ v(t0)`. -/
theorem picardMidpointGrid_converges_of_c3_continuumMna {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 gMin lipF : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    (hCapPos : RealPos net.capLower)
    (hgPos : RealPos gMin)
    (htPos : RealPos (realSub t1 t0))
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hLeak : ∀ i : Fin V, gMin ≤ᵣ net.nodalLeak i) :
    ∃ mTruncSq : CauchyReal,
      realZero ≤ᵣ mTruncSq ∧
      ∀ (N : Nat) {h : CauchyReal} {u0 : Fin V → CauchyReal}
        (hhPos : RealPos h)
        (hStepCond : realMul h lipF ≤ᵣ net.capLower)
        (_hGridEnd : cmoGridTime t0 h N ≤ᵣ t1)
        (_hInit : ∀ i : Fin V, u0 i ≈ᵣ v i t0),
        let uGrid := solveItohAbeMidpointGrid_picard net hCapPos
          (cmo_pos_and_invPos_nonneg hhPos).1 hLip hStepCond src t0 u0
        let T := realSub t1 t0
        let errN : Fin V → CauchyReal :=
          fun i => realSub (uGrid N i) (cmoSampleExactGrid v t0 h N i)
        let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
        let errConst : CauchyReal :=
          realMul T (realMul (realInvPos gMin hgPos) (realMul (realOfNat V) mTruncSq))
        (realMul cmoTwo (cmoWeightedEnergy V net.cap errN) ≤ᵣ realMul errConst hPow4) ∧
        (realMul (realMul cmoTwo net.capLower) (cmoDot V errN errN) ≤ᵣ realMul errConst hPow4) := by
  obtain ⟨mTruncSq, hmNn, hConvAll⟩ :=
    itohAbe_midpoint_converges_of_c3_continuumMna net hgPos htPos hSol hLip hLeak
  exact ⟨mTruncSq, hmNn, fun N _ u0 hhPos hStepCond hGridEnd hInit =>
    hConvAll N hhPos hGridEnd hInit (fun n _ =>
      solveItohAbeMidpointGrid_picard_step net hCapPos
        (cmo_pos_and_invPos_nonneg hhPos).1 hLip hStepCond src t0 u0 n)⟩

/-! ### Witness 9C: Nonlinear Josephson-Shunted (`g(u) = u + sin u`) Multi-Step Picard `O(h^2)` Convergence -/

def cmoSix : CauchyReal := realAdd cmoFour cmoTwo

private theorem cmoSix_nonneg : realZero ≤ᵣ cmoSix :=
  realLe_congr (realZero_add realZero) (realEquiv_refl cmoSix)
    (realAdd_le_add cmoFour_nonneg cmoTwo_nonneg)

/-- Transcendental passive Josephson-shunted resistive branch law `g(u) = u + sin(u)`,
    whose implicit-midpoint KCL equation is a non-algebraic Kepler transcendental equation. -/
def josephsonShuntBranchLaw (u : CauchyReal) : CauchyReal :=
  realAdd u (realSin u)

theorem josephsonShuntBranchLaw_monotone (u w : CauchyReal) :
    realZero ≤ᵣ
      realMul (realSub u w)
        (realSub (josephsonShuntBranchLaw u) (josephsonShuntBranchLaw w)) := by
  let du := realSub u w
  let ds := realSub (realSin u) (realSin w)
  have hSinLe : realAbs ds ≤ᵣ realAbs du := realSin_abs_sub_le w u
  have hProdAbs : realAbs (realMul du ds) ≤ᵣ realMul du du := by
    have h1 : realMul (realAbs du) (realAbs ds) ≤ᵣ realMul (realAbs du) (realAbs du) :=
      realMul_le_mul_of_nonneg_left (realAbs_nonneg du) hSinLe
    have hSqEq : realMul (realAbs du) (realAbs du) ≈ᵣ realMul du du :=
      fun k => ⟨0, fun n _ => by
        let q := du.seq n
        show ratAbs ((ratAbs q * ratAbs q) - (q * q)) ≤ invSucc k
        have hqNn : (0 : FieldLeanRat) ≤ q * q :=
          (realOfRat_le_iff 0 (q * q)).mp
            (realLe_congr (realEquiv_refl realZero)
              (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => rfl))
              (realSq_nonneg (realOfRat q)))
        rw [← ratAbs_mul, ratAbs_of_nonneg hqNn, sub_self, ratAbs_zero]
        exact invSucc_nonneg k⟩
    exact realLe_trans (realLe_of_equiv (realAbs_mul du ds))
      (realLe_congr (realEquiv_refl _) hSqEq h1)
  have hNegLe : realNeg (realMul du ds) ≤ᵣ realMul du du :=
    realLe_trans
      (realLe_congr (realEquiv_refl _) (realAbs_neg (realMul du ds))
        (cmo_self_le_abs (realNeg (realMul du ds))))
      hProdAbs
  have hSumNn : realZero ≤ᵣ realAdd (realMul du du) (realMul du ds) :=
    realLe_congr (realNeg_add_cancel (realMul du ds)) (realEquiv_refl _)
      (realAdd_le_add hNegLe (realLe_refl (realMul du ds)))
  have hId :
      realAdd (realMul du du) (realMul du ds) ≈ᵣ
        realMul du (realSub (josephsonShuntBranchLaw u) (josephsonShuntBranchLaw w)) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq
        (fun r => match r with
          | 0 => u.seq n | 1 => w.seq n
          | 2 => (realSin u).seq n | _ => (realSin w).seq n)
        (.add (.mul (.sub (cmoPVar 0) (cmoPVar 1)) (.sub (cmoPVar 0) (cmoPVar 1)))
              (.mul (.sub (cmoPVar 0) (cmoPVar 1)) (.sub (cmoPVar 2) (cmoPVar 3))))
        (.mul (.sub (cmoPVar 0) (cmoPVar 1))
              (.sub (.add (cmoPVar 0) (cmoPVar 2)) (.add (cmoPVar 1) (cmoPVar 3)))) rfl)
  exact realLe_congr (realEquiv_refl realZero) hId hSumNn

theorem josephsonShuntBranchLaw_lip (u w : CauchyReal) :
    realAbs (realSub (josephsonShuntBranchLaw u) (josephsonShuntBranchLaw w)) ≤ᵣ
      realAdd (realAbs (realSub u w)) (realAbs (realSub u w)) := by
  have hId :
      realSub (josephsonShuntBranchLaw u) (josephsonShuntBranchLaw w) ≈ᵣ
        realAdd (realSub u w) (realSub (realSin u) (realSin w)) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq
        (fun r => match r with
          | 0 => u.seq n | 1 => w.seq n
          | 2 => (realSin u).seq n | _ => (realSin w).seq n)
        (.sub (.add (cmoPVar 0) (cmoPVar 2)) (.add (cmoPVar 1) (cmoPVar 3)))
        (.add (.sub (cmoPVar 0) (cmoPVar 1)) (.sub (cmoPVar 2) (cmoPVar 3))) rfl)
  exact realLe_trans (realLe_of_equiv (realAbs_congr hId))
    (realLe_trans (realAbs_add_le (realSub u w) (realSub (realSin u) (realSin w)))
      (realAdd_le_add (realLe_refl _) (realSin_abs_sub_le w u)))

/-- 2-node gyrator-coupled MNA network with nonlinear transcendental branch `g(u) = u + sin(u)`. -/
def twoNodeJosephsonPicardNet : ContinuumMnaNetwork 2 1 where
  graph := twoNodeGyratorGraph
  cap := fun _ => realOne
  capLower := realOne
  gyrator := twoNodeSkewMat
  branchLaw := fun _ u => josephsonShuntBranchLaw u
  nodalLeak := fun _ => realOne
  capLowerNonneg := _root_.AxiomaticCircuits.shared_754_realZero_le_one
  capBoundedBelow := fun _ => realLe_refl realOne
  gyratorSkew := twoNodeSkewMat_isSkew
  branchCongr := fun _ _ _ h => realAdd_congr h (realSin_congr h)
  branchMonotone := fun _ u w => josephsonShuntBranchLaw_monotone u w
  nodalLeakNonneg := fun _ => _root_.AxiomaticCircuits.shared_754_realZero_le_one

theorem twoNodeJosephsonPicardNet_isLipschitz :
    IsPassiveCurrentLInfLipschitz twoNodeJosephsonPicardNet cmoSix where
  lipNonneg := cmoSix_nonneg
  lipBound := by
    intro u w d _ huw i
    let d0 := realSub (u cmoFin2Zero) (w cmoFin2Zero)
    let d1 := realSub (u cmoFin2One) (w cmoFin2One)
    let du := realSub (u cmoFin2Zero) (u cmoFin2One)
    let dw := realSub (w cmoFin2Zero) (w cmoFin2One)
    let gu := josephsonShuntBranchLaw du
    let gw := josephsonShuntBranchLaw dw
    let dg := realSub gu gw
    have hDropEq : realSub du dw ≈ᵣ realAdd d0 (realNeg d1) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun r => match r with
            | 0 => (u cmoFin2Zero).seq n | 1 => (u cmoFin2One).seq n
            | 2 => (w cmoFin2Zero).seq n | _ => (w cmoFin2One).seq n)
          (.sub (.sub (cmoPVar 0) (cmoPVar 1)) (.sub (cmoPVar 2) (cmoPVar 3)))
          (.add (.sub (cmoPVar 0) (cmoPVar 2)) (.neg (.sub (cmoPVar 1) (cmoPVar 3)))) rfl)
    have hDropBd : realAbs (realSub du dw) ≤ᵣ realAdd d d :=
      realLe_trans (realLe_of_equiv (realAbs_congr hDropEq))
        (realLe_trans (realAbs_add_le d0 (realNeg d1))
          (realLe_congr
            (realAdd_congr (realEquiv_refl _) (realEquiv_symm (realAbs_neg d1)))
            (realEquiv_refl _)
            (realAdd_le_add (huw cmoFin2Zero) (huw cmoFin2One))))
    have hBranchBd : realAbs dg ≤ᵣ realAdd (realAdd d d) (realAdd d d) :=
      realLe_trans (josephsonShuntBranchLaw_lip du dw) (realAdd_le_add hDropBd hDropBd)
    have h6d : realAdd (realAdd d d) (realAdd (realAdd d d) (realAdd d d)) ≈ᵣ realMul cmoSix d :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun _ => d.seq n)
          (.add (.add (cmoPVar 0) (cmoPVar 0))
                (.add (.add (cmoPVar 0) (cmoPVar 0)) (.add (cmoPVar 0) (cmoPVar 0))))
          (.mul (.add cmoPFour cmoPTwo) (cmoPVar 0)) rfl)
    cases cmo_fin2_cases i with
    | inl hi0 =>
        rw [hi0]
        have hEq0 :
            realSub (mnaPassiveCurrent twoNodeJosephsonPicardNet u cmoFin2Zero)
              (mnaPassiveCurrent twoNodeJosephsonPicardNet w cmoFin2Zero) ≈ᵣ
            realAdd (realAdd d0 d1) dg :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq
              (fun k => match k with
                | 0 => (u cmoFin2Zero).seq n | 1 => (u cmoFin2One).seq n
                | 2 => (w cmoFin2Zero).seq n | 3 => (w cmoFin2One).seq n
                | 4 => gu.seq n | _ => gw.seq n)
              (.sub
                (.add (.add (.add cmoPZero (.mul cmoPZero (cmoPVar 0))) (.mul cmoPOne (cmoPVar 1)))
                      (.add (.mul cmoPOne (cmoPVar 0))
                            (.add cmoPZero (.mul (.sub cmoPOne cmoPZero) (cmoPVar 4)))))
                (.add (.add (.add cmoPZero (.mul cmoPZero (cmoPVar 2))) (.mul cmoPOne (cmoPVar 3)))
                      (.add (.mul cmoPOne (cmoPVar 2))
                            (.add cmoPZero (.mul (.sub cmoPOne cmoPZero) (cmoPVar 5))))))
              (.add (.add (.sub (cmoPVar 0) (cmoPVar 2)) (.sub (cmoPVar 1) (cmoPVar 3)))
                    (.sub (cmoPVar 4) (cmoPVar 5))) rfl)
        have hLin0 : realAbs (realAdd d0 d1) ≤ᵣ realAdd d d :=
          realLe_trans (realAbs_add_le d0 d1) (realAdd_le_add (huw cmoFin2Zero) (huw cmoFin2One))
        exact realLe_trans (realLe_of_equiv (realAbs_congr hEq0))
          (realLe_trans (realAbs_add_le (realAdd d0 d1) dg)
            (realLe_congr (realEquiv_refl _) h6d (realAdd_le_add hLin0 hBranchBd)))
    | inr hi1 =>
        rw [hi1]
        have hEq1 :
            realSub (mnaPassiveCurrent twoNodeJosephsonPicardNet u cmoFin2One)
              (mnaPassiveCurrent twoNodeJosephsonPicardNet w cmoFin2One) ≈ᵣ
            realAdd (realAdd (realNeg d0) d1) (realNeg dg) :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq
              (fun k => match k with
                | 0 => (u cmoFin2Zero).seq n | 1 => (u cmoFin2One).seq n
                | 2 => (w cmoFin2Zero).seq n | 3 => (w cmoFin2One).seq n
                | 4 => gu.seq n | _ => gw.seq n)
              (.sub
                (.add (.add (.add cmoPZero (.mul (.neg cmoPOne) (cmoPVar 0))) (.mul cmoPZero (cmoPVar 1)))
                      (.add (.mul cmoPOne (cmoPVar 1))
                            (.add cmoPZero (.mul (.sub cmoPZero cmoPOne) (cmoPVar 4)))))
                (.add (.add (.add cmoPZero (.mul (.neg cmoPOne) (cmoPVar 2))) (.mul cmoPZero (cmoPVar 3)))
                      (.add (.mul cmoPOne (cmoPVar 3))
                            (.add cmoPZero (.mul (.sub cmoPZero cmoPOne) (cmoPVar 5))))))
              (.add (.add (.neg (.sub (cmoPVar 0) (cmoPVar 2))) (.sub (cmoPVar 1) (cmoPVar 3)))
                    (.neg (.sub (cmoPVar 4) (cmoPVar 5)))) rfl)
        have hLin1 : realAbs (realAdd (realNeg d0) d1) ≤ᵣ realAdd d d :=
          realLe_trans (realAbs_add_le (realNeg d0) d1)
            (realLe_congr
              (realAdd_congr (realEquiv_symm (realAbs_neg d0)) (realEquiv_refl _))
              (realEquiv_refl _)
              (realAdd_le_add (huw cmoFin2Zero) (huw cmoFin2One)))
        exact realLe_trans (realLe_of_equiv (realAbs_congr hEq1))
          (realLe_trans (realAbs_add_le (realAdd (realNeg d0) d1) (realNeg dg))
            (realLe_congr
              (realAdd_congr (realEquiv_refl _) (realEquiv_symm (realAbs_neg dg)))
              h6d
              (realAdd_le_add hLin1 hBranchBd)))

/-- Exact `C^3` continuum trajectory `v(t) = (sin t, 0)` on `twoNodeJosephsonPicardNet`
    with non-constant branch drop `Δv(t) = sin t` and nested `sin(sin t)` branch current. -/
def twoNodeJosephsonExact (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  if i.val = 0 then realSin t else realZero

def twoNodeJosephsonD1 (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  if i.val = 0 then realCos t else realZero

def twoNodeJosephsonD2 (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  if i.val = 0 then realNeg (realSin t) else realZero

def twoNodeJosephsonD3 (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  if i.val = 0 then realNeg (realCos t) else realZero

def twoNodeJosephsonSource (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  let st := realSin t
  let nl := realAdd (realAdd st st) (realSin st)
  if i.val = 0 then realAdd (realCos t) nl
  else realNeg nl

theorem twoNodeJosephsonPicard_isC3Solution :
    ∃ (ω1 ω2 ω3 : Fin 2 → Nat → Nat),
      IsContinuumMnaC3SolutionOn
        twoNodeJosephsonPicardNet
        twoNodeJosephsonSource
        twoNodeJosephsonExact twoNodeJosephsonD1 twoNodeJosephsonD2 twoNodeJosephsonD3
        realZero realOne ω1 ω2 ω3 := by
  let ωLin : Nat → Nat := fun k => k
  refine
    ⟨fun _ => ωLin, fun _ => ωLin, fun _ => ωLin,
     { intervalOrd := _root_.AxiomaticCircuits.shared_754_realZero_le_one
       hasDeriv1 := fun i => by
         cases cmo_fin2_cases i with
         | inl hi0 => rw [hi0]; exact hasUniformDeriv_sin realZero realOne
         | inr hi1 => rw [hi1]; exact cmo_hasUniformDeriv_const_any realZero realZero realOne ωLin
       hasDeriv2 := fun i => by
         cases cmo_fin2_cases i with
         | inl hi0 => rw [hi0]; exact hasUniformDeriv_cos realZero realOne
         | inr hi1 => rw [hi1]; exact cmo_hasUniformDeriv_const_any realZero realZero realOne ωLin
       hasDeriv3 := fun i => by
         cases cmo_fin2_cases i with
         | inl hi0 => rw [hi0]; exact hasUniformDeriv_neg (hasUniformDeriv_sin realZero realOne)
         | inr hi1 => rw [hi1]; exact cmo_hasUniformDeriv_const_any realZero realZero realOne ωLin
       kclOde := fun i t _ _ => by
         let st := realSin t
         let ct := realCos t
         let sSub := realSin (realSub st realZero)
         let sPure := realSin st
         have hSinDiff : realSub sPure sSub ≈ᵣ realZero :=
           _root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv
             (realSin_congr (realEquiv_symm (realSub_zero st)))
         cases cmo_fin2_cases i with
         | inl hi0 =>
             rw [hi0]
             have hId0 :
                 realSub (realMul realOne ct)
                   (realSub (twoNodeJosephsonSource cmoFin2Zero t)
                     (mnaPassiveCurrent twoNodeJosephsonPicardNet
                       (fun k => twoNodeJosephsonExact k t) cmoFin2Zero)) ≈ᵣ
                 realNeg (realSub sPure sSub) :=
               _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
                 cmo_poly_seq_eq
                   (fun r => match r with
                     | 0 => st.seq n | 1 => ct.seq n | 2 => sPure.seq n | _ => sSub.seq n)
                   (.sub
                     (.mul cmoPOne (cmoPVar 1))
                     (.sub
                       (.add (cmoPVar 1) (.add (.add (cmoPVar 0) (cmoPVar 0)) (cmoPVar 2)))
                       (.add
                         (.add (.add cmoPZero (.mul cmoPZero (cmoPVar 0))) (.mul cmoPOne cmoPZero))
                         (.add (.mul cmoPOne (cmoPVar 0))
                               (.add cmoPZero
                                     (.mul (.sub cmoPOne cmoPZero)
                                           (.add (.sub (cmoPVar 0) cmoPZero) (cmoPVar 3))))))))
                   (.neg (.sub (cmoPVar 2) (cmoPVar 3))) rfl)
             exact _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv
               (realEquiv_trans hId0
                 (realEquiv_trans (realNeg_congr hSinDiff) realNeg_zero))
         | inr hi1 =>
             rw [hi1]
             have hId1 :
                 realSub (realMul realOne realZero)
                   (realSub (twoNodeJosephsonSource cmoFin2One t)
                     (mnaPassiveCurrent twoNodeJosephsonPicardNet
                       (fun k => twoNodeJosephsonExact k t) cmoFin2One)) ≈ᵣ
                 realSub sPure sSub :=
               _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
                 cmo_poly_seq_eq
                   (fun r => match r with
                     | 0 => st.seq n | 1 => sPure.seq n | _ => sSub.seq n)
                   (.sub
                     (.mul cmoPOne cmoPZero)
                     (.sub
                       (.neg (.add (.add (cmoPVar 0) (cmoPVar 0)) (cmoPVar 1)))
                       (.add
                         (.add (.add cmoPZero (.mul (.neg cmoPOne) (cmoPVar 0)))
                               (.mul cmoPZero cmoPZero))
                         (.add (.mul cmoPOne cmoPZero)
                               (.add cmoPZero
                                     (.mul (.sub cmoPZero cmoPOne)
                                           (.add (.sub (cmoPVar 0) cmoPZero) (cmoPVar 2))))))))
                   (.sub (cmoPVar 1) (cmoPVar 2)) rfl)
             exact _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv
               (realEquiv_trans hId1 hSinDiff) }⟩

/-- **Uniform Non-Algebraic Nonlinear Multi-Step Banach–Picard `O(h^2)` Convergence Witness**:
    Produces a single `(N, h)`-independent constant `errConst ≥ᵣ 0` such that for ANY step
    count `N : Nat` and ANY positive step size `h` with `6 · h ≤ᵣ 1` and `N · h ≤ᵣ 1`
    (for instance `h = 1/(N + 6)`), the constructive Banach–Picard `realLim` multi-step
    trajectory `solveItohAbeMidpointGrid_picard` on the transcendental Josephson-shunted
    network `twoNodeJosephsonPicardNet` (`g(u) = u + sin u`, driven by the manufactured
    smooth forcing `twoNodeJosephsonSource`, whose implicit-midpoint stage obeys a Kepler
    transcendental equation with no algebraic closed-form solution) converges globally at
    uniform `O(h^2)` (`h^4` squared capacitive energy and `l^2` error) to `(sin(N h), 0)`. -/
theorem twoNodeJosephsonPicard_converges_order2 :
    ∃ errConst : CauchyReal,
      realZero ≤ᵣ errConst ∧
      ∀ (N : Nat) {h : CauchyReal}
        (hhPos : RealPos h)
        (hStepCond : realMul h cmoSix ≤ᵣ realOne)
        (_hHorizon : realMul (realOfNat N) h ≤ᵣ realOne),
        let hOnePos : RealPos realOne := realPos_of_rat_pos (ratNatCast_pos 0)
        let uGrid := solveItohAbeMidpointGrid_picard
          twoNodeJosephsonPicardNet hOnePos
          (cmo_pos_and_invPos_nonneg hhPos).1
          twoNodeJosephsonPicardNet_isLipschitz
          hStepCond
          twoNodeJosephsonSource realZero (fun _ => realZero)
        let errN : Fin 2 → CauchyReal := fun i =>
          realSub (uGrid N i) (twoNodeJosephsonExact i (cmoGridTime realZero h N))
        let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
        (realMul cmoTwo (cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap errN) ≤ᵣ
          realMul errConst hPow4) ∧
        (realMul (realMul cmoTwo twoNodeJosephsonPicardNet.capLower) (cmoDot 2 errN errN) ≤ᵣ
          realMul errConst hPow4) := by
  obtain ⟨ω1, ω2, ω3, hC3⟩ := twoNodeJosephsonPicard_isC3Solution
  let hOnePos : RealPos realOne := realPos_of_rat_pos (ratNatCast_pos 0)
  obtain ⟨mTruncSq, hmNn, hConvAll⟩ := picardMidpointGrid_converges_of_c3_continuumMna
    twoNodeJosephsonPicardNet hOnePos hOnePos cmoUnitIntervalPos hC3
    twoNodeJosephsonPicardNet_isLipschitz
    (fun _ => realLe_refl realOne)
  let T := realSub realOne realZero
  let errConst := realMul T (realMul (realInvPos realOne hOnePos) (realMul (realOfNat 2) mTruncSq))
  have hTNn : realZero ≤ᵣ T :=
    realSub_nonneg_of_realLe _root_.AxiomaticCircuits.shared_754_realZero_le_one
  have hConstNn : realZero ≤ᵣ errConst :=
    realMul_nonneg hTNn
      (realMul_nonneg ((cmo_pos_and_invPos_nonneg hOnePos).2)
        (realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg 2) hmNn))
  refine ⟨errConst, hConstNn, ?_⟩
  intro N h hhPos hStepCond hHorizon
  have hGridEnd : cmoGridTime realZero h N ≤ᵣ realOne :=
    realLe_congr (realEquiv_symm (realZero_add _)) (realEquiv_refl realOne) hHorizon
  have hInit : ∀ i : Fin 2, (fun _ : Fin 2 => realZero) i ≈ᵣ twoNodeJosephsonExact i realZero := by
    intro i
    cases cmo_fin2_cases i with
    | inl hi0 =>
        rw [hi0]
        show realZero ≈ᵣ realSin realZero
        exact realEquiv_symm realSin_zero
    | inr hi1 =>
        rw [hi1]
        exact realEquiv_refl realZero
  exact hConvAll N hhPos hStepCond hGridEnd hInit

/-- **Kernel-`rfl` Concrete Evaluation of Dyadic Range-Reduced `ratExpFast`**:
    Evaluates `ratExpFast 1 1 3 = 6241 / 2304 ≈ 2.7088` directly inside Lean's kernel by `rfl`. -/
theorem ratExpFast_one_eval_rfl :
    ratExpFast (1 : FieldLeanRat) 1 3 = ⟨6241, 2304, Nat.succ_pos _, rfl⟩ := rfl

/-- **Kernel-`rfl` Concrete Evaluation of `cosTaylor`**:
    Evaluates `cosTaylor 1 2 = 13 / 24 ≈ 0.5417` directly inside Lean's kernel by `rfl`. -/
theorem cosTaylor_one_eval_rfl :
    cosTaylor (1 : FieldLeanRat) 2 = ⟨13, 24, Nat.succ_pos _, rfl⟩ := rfl

/-- **Kernel-`rfl` Concrete Evaluation of `sinTaylor`**:
    Evaluates `sinTaylor (1/2) 1 = 23 / 48 ≈ 0.4792` directly inside Lean's kernel by `rfl`. -/
theorem sinTaylor_half_eval_rfl :
    sinTaylor (natFrac (F := FieldLeanRat) 1 2) 1 = ⟨23, 48, Nat.succ_pos _, rfl⟩ := rfl

/-- **Kernel-`rfl` Concrete Evaluation of `CauchyReal` Multi-Step Implicit-Midpoint ODE**:
    Evaluates 1 implicit-midpoint step (`h = 1/4`) of the autonomous damped-spiral ODE
    `twoNodeAutonomousMidpointGrid` from `(1, 0)` at `.seq 0` to exact reduced rationals
    `(31/41, 8/41) ≈ (0.7561, 0.1951)` (vs. exact `e^{-1/4}(cos(1/4), sin(1/4)) ≈ (0.7548, 0.1927)`)
    directly inside Lean's kernel by pure definitional equality (`rfl`, `0` axioms). -/
theorem twoNodeAutonomousMidpointGrid_step1_eval_rfl :
    ((twoNodeAutonomousMidpointGrid (realOfRat (natFrac 1 4)) 1 cmoFin2Zero).seq 0,
     (twoNodeAutonomousMidpointGrid (realOfRat (natFrac 1 4)) 1 cmoFin2One).seq 0) =
    (⟨31, 41, Nat.succ_pos _, rfl⟩, ⟨8, 41, Nat.succ_pos _, rfl⟩) := rfl

/-! ## Section 8: Computable `Type`-Level `O(h^2)` Error Constants & Multi-Node Constructive
    Picard–Lindelöf Continuum MNA ODE Existence (`0` Axioms, `0` Manufactured Forcing)

1. **Computable `Type`-Level Error Constants (`cmoC3TruncBoundSq`, `cmoPicardDampedErrConst`,
   `cmoPicardZeroLeakErrConst`)**: Exposes the uniform `(N, h, u0)`-independent `O(h^4)` squared
   energy and `l^2` convergence constants directly as computable `CauchyReal` definitions in `Type`
   (eliminating `Prop`-level `∃` hiding of the error constant).
2. **Constructive Multi-Node Nonlinear Picard–Lindelöf Continuum ODE Existence
   (`solveContinuumMna_picard`, `continuumMna_picard_existence_and_unique`)**: For ANY
   `ContinuumMnaNetwork V E` with `RealPos net.capLower`, `IsPassiveCurrentLInfLipschitz net lipF`,
   uniformly continuous forcing `src`, and contraction horizon `2 · (t1 - t0) · lipF ≤ᵣ net.capLower`,
   constructs a computable `Type`-level trajectory `v* : Fin V → CauchyReal → CauchyReal` via
   Picard integral iteration (`indefiniteIntegral`) + uniform `realLim` + FTC Part I
   (`ftc_part1_constructive`), proving `IsContinuumMnaSolutionAutoOn`, initial condition
   `v*(t0) ≈ᵣ u0`, and IVP uniqueness (`continuumMna_contraction_and_ivp_unique_auto`).
3. **Unforced Autonomous Nonlinear Josephson-Shunted Continuum Witness
   (`twoNodeAutonomousJosephson_picard_existence_and_decay`)**: Instantiates Picard–Lindelöf
   continuum existence on `twoNodeJosephsonPicardNet` (`g(u) = u + sin u`, skew gyrator) with
   **zero forcing** (`src ≡ 0`, zero manufactured forcing!) from `u0 = (1, 0)` on `[0, 1/12]`,
   certifying existence, uniqueness, and passive Lyapunov energy bound `E_C(v*(t)) ≤ᵣ 1`.
-/

/-- Explicit computable `Type`-level maximum nodal capacitance bound. -/
def cmoC3CapMax {V E : Nat} (net : ContinuumMnaNetwork V E) : CauchyReal :=
  realOfNat (cmoFinNatMax V (fun i => realBound (net.cap i)))

/-- Explicit computable `Type`-level compact `C^3` third-derivative bound via Prop. 5.4. -/
def cmoC3Deriv3Bound {V : Nat} (v3 : Fin V → CauchyReal → CauchyReal)
    {t0 t1 : CauchyReal} (htPos : RealPos (realSub t1 t0))
    (ω3 : Fin V → Nat → Nat) : CauchyReal :=
  realOfNat (cmoFinNatMax V (fun i => ucBound (v3 i) t0 t1 (derivUniformModulus htPos (ω3 i))))

/-- Explicit computable `Type`-level compact `C^3` second-derivative bound via Prop. 5.4. -/
def cmoC3Deriv2Bound {V : Nat} (v2 v3 : Fin V → CauchyReal → CauchyReal)
    {t0 t1 : CauchyReal} (htPos : RealPos (realSub t1 t0))
    (ω3 : Fin V → Nat → Nat) : CauchyReal :=
  let b3Fn : Fin V → Nat := fun i => ucBound (v3 i) t0 t1 (derivUniformModulus htPos (ω3 i))
  realOfNat (cmoFinNatMax V (fun i =>
    ucBound (v2 i) t0 t1 (fun k => natMax (ω3 i 0) ((b3Fn i + 1) * (k + 1) - 1))))

/-- Explicit computable `Type`-level `(N, h, u0)`-independent local truncation constant `M_τ²`. -/
def cmoC3TruncBoundSq {V E : Nat} (net : ContinuumMnaNetwork V E)
    (v2 v3 : Fin V → CauchyReal → CauchyReal)
    {t0 t1 : CauchyReal} (htPos : RealPos (realSub t1 t0))
    (ω3 : Fin V → Nat → Nat) (lipF : CauchyReal) : CauchyReal :=
  let mAmp := realAdd
    (realMul (cmoC3CapMax net) (realMul cmoEighth (cmoC3Deriv3Bound v3 htPos ω3)))
    (realMul lipF (realMul cmoQuarter (cmoC3Deriv2Bound v2 v3 htPos ω3)))
  realMul mAmp mAmp

/-- Explicit computable `Type`-level global `O(h^4)` squared-error constant (zero-leakage `T²` regime). -/
def cmoPicardZeroLeakErrConst {V E : Nat} (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    (v2 v3 : Fin V → CauchyReal → CauchyReal)
    {t0 t1 : CauchyReal} (htPos : RealPos (realSub t1 t0))
    (ω3 : Fin V → Nat → Nat) (lipF : CauchyReal) : CauchyReal :=
  let T := realSub t1 t0
  realMul (realMul T T)
    (realMul (realInvPos net.capLower hCapPos)
      (realMul (realOfNat V) (cmoC3TruncBoundSq net v2 v3 htPos ω3 lipF)))

/-- Explicit computable `Type`-level global `O(h^4)` squared-error constant (damped linear-`T` regime). -/
def cmoPicardDampedErrConst {V E : Nat} (net : ContinuumMnaNetwork V E)
    {gMin : CauchyReal} (hgPos : RealPos gMin)
    (v2 v3 : Fin V → CauchyReal → CauchyReal)
    {t0 t1 : CauchyReal} (htPos : RealPos (realSub t1 t0))
    (ω3 : Fin V → Nat → Nat) (lipF : CauchyReal) : CauchyReal :=
  realMul (realSub t1 t0)
    (realMul (realInvPos gMin hgPos)
      (realMul (realOfNat V) (cmoC3TruncBoundSq net v2 v3 htPos ω3 lipF)))

private theorem cmo_c3_explicit_compact_bounds {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    (htPos : RealPos (realSub t1 t0))
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3) :
    realZero ≤ᵣ cmoC3CapMax net ∧
    realZero ≤ᵣ cmoC3Deriv2Bound v2 v3 htPos ω3 ∧
    realZero ≤ᵣ cmoC3Deriv3Bound v3 htPos ω3 ∧
    (∀ i : Fin V, realAbs (net.cap i) ≤ᵣ cmoC3CapMax net) ∧
    (∀ (i : Fin V) (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 →
      realAbs (v2 i t) ≤ᵣ cmoC3Deriv2Bound v2 v3 htPos ω3) ∧
    (∀ (i : Fin V) (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 →
      realAbs (v3 i t) ≤ᵣ cmoC3Deriv3Bound v3 htPos ω3) := by
  let b3Fn : Fin V → Nat := fun i => ucBound (v3 i) t0 t1 (derivUniformModulus htPos (ω3 i))
  let b2Fn : Fin V → Nat := fun i =>
    ucBound (v2 i) t0 t1 (fun k => natMax (ω3 i 0) ((b3Fn i + 1) * (k + 1) - 1))
  let capFn : Fin V → Nat := fun i => realBound (net.cap i)
  refine ⟨_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _,
    _root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _,
    _root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _, ?_, ?_, ?_⟩
  · intro i
    exact realLe_trans (realAbs_le_realBound (net.cap i))
      (cmo_realOfNat_le_mono (cmo_le_finNatMax V capFn i))
  · intro i t ht0 ht1
    have hUc3 : UniformlyContinuousOn (v3 i) t0 t1 (derivUniformModulus htPos (ω3 i)) :=
      hasUniformDeriv_imp_deriv_uniformlyContinuousOn htPos (hSol.hasDeriv3 i)
    have hBd3 : ∀ s, t0 ≤ᵣ s → s ≤ᵣ t1 → realAbs (v3 i s) ≤ᵣ realOfNat (b3Fn i) :=
      fun s hs0 hs1 => uniformlyContinuousOn_bounded hUc3 hs0 hs1
    have hUc2 : UniformlyContinuousOn (v2 i) t0 t1
        (fun k => natMax (ω3 i 0) ((b3Fn i + 1) * (k + 1) - 1)) :=
      hasUniformDeriv_uniformlyContinuousOn_of_bound (hSol.hasDeriv3 i) hBd3
    exact realLe_trans (uniformlyContinuousOn_bounded hUc2 ht0 ht1)
      (cmo_realOfNat_le_mono (cmo_le_finNatMax V b2Fn i))
  · intro i t ht0 ht1
    have hUc3 : UniformlyContinuousOn (v3 i) t0 t1 (derivUniformModulus htPos (ω3 i)) :=
      hasUniformDeriv_imp_deriv_uniformlyContinuousOn htPos (hSol.hasDeriv3 i)
    exact realLe_trans (uniformlyContinuousOn_bounded hUc3 ht0 ht1)
      (cmo_realOfNat_le_mono (cmo_le_finNatMax V b3Fn i))

/-- **Explicit Computable-Constant Multi-Step Banach–Picard `O(h^2)` Convergence (Zero-Leakage)**:
    Proves global `O(h^4)` squared energy and `l^2` convergence directly against the explicit
    computable `Type`-level constant `cmoPicardZeroLeakErrConst` (zero `Prop`-level `∃`). -/
theorem picardMidpointGrid_converges_unconditional_explicit_of_c3 {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 lipF : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    (hCapPos : RealPos net.capLower)
    (htPos : RealPos (realSub t1 t0))
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (N : Nat) {h : CauchyReal} {u0 : Fin V → CauchyReal}
    (hhPos : RealPos h)
    (hStepCond : realMul h lipF ≤ᵣ net.capLower)
    (hGridEnd : cmoGridTime t0 h N ≤ᵣ t1)
    (hInit : ∀ i : Fin V, u0 i ≈ᵣ v i t0) :
    let uGrid := solveItohAbeMidpointGrid_picard net hCapPos
      (cmo_pos_and_invPos_nonneg hhPos).1 hLip hStepCond src t0 u0
    let errN : Fin V → CauchyReal :=
      fun i => realSub (uGrid N i) (cmoSampleExactGrid v t0 h N i)
    let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
    let errConst := cmoPicardZeroLeakErrConst net hCapPos v2 v3 htPos ω3 lipF
    (cmoWeightedEnergy V net.cap errN ≤ᵣ realMul errConst hPow4) ∧
    (realMul net.capLower (cmoDot V errN errN) ≤ᵣ realMul errConst hPow4) := by
  intro uGrid errN hPow4 errConst
  obtain ⟨hCapNn, hB2Nn, hB3Nn, hCapBd, hB2Bd, hB3Bd⟩ :=
    cmo_c3_explicit_compact_bounds net htPos hSol
  have hRun := continuumMna_c3_induces_zeroLeakRun_of_bounds net (N := N)
    (uGrid := uGrid)
    (uMid := solveItohAbeMidpointStage_picard net hCapPos
      (cmo_pos_and_invPos_nonneg hhPos).1 hLip hStepCond src t0 u0)
    hhPos hSol hLip hCapNn hB2Nn hB3Nn hCapBd hB2Bd hB3Bd hGridEnd hInit
    (fun n _ => solveItohAbeMidpointGrid_picard_step net hCapPos
      (cmo_pos_and_invPos_nonneg hhPos).1 hLip hStepCond src t0 u0 n)
  exact itohAbe_midpoint_converges_unconditional_zero_leak net hCapPos hRun

/-- **Explicit Computable-Constant Multi-Step Banach–Picard `O(h^2)` Convergence (Damped Linear-`T`)**:
    Proves global `O(h^4)` squared energy and `l^2` convergence directly against the explicit
    computable `Type`-level constant `cmoPicardDampedErrConst` (zero `Prop`-level `∃`). -/
theorem picardMidpointGrid_converges_explicit_of_c3 {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 gMin lipF : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    (hCapPos : RealPos net.capLower)
    (hgPos : RealPos gMin)
    (htPos : RealPos (realSub t1 t0))
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hLeak : ∀ i : Fin V, gMin ≤ᵣ net.nodalLeak i)
    (N : Nat) {h : CauchyReal} {u0 : Fin V → CauchyReal}
    (hhPos : RealPos h)
    (hStepCond : realMul h lipF ≤ᵣ net.capLower)
    (hGridEnd : cmoGridTime t0 h N ≤ᵣ t1)
    (hInit : ∀ i : Fin V, u0 i ≈ᵣ v i t0) :
    let uGrid := solveItohAbeMidpointGrid_picard net hCapPos
      (cmo_pos_and_invPos_nonneg hhPos).1 hLip hStepCond src t0 u0
    let errN : Fin V → CauchyReal :=
      fun i => realSub (uGrid N i) (cmoSampleExactGrid v t0 h N i)
    let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
    let errConst := cmoPicardDampedErrConst net hgPos v2 v3 htPos ω3 lipF
    (realMul cmoTwo (cmoWeightedEnergy V net.cap errN) ≤ᵣ realMul errConst hPow4) ∧
    (realMul (realMul cmoTwo net.capLower) (cmoDot V errN errN) ≤ᵣ realMul errConst hPow4) := by
  intro uGrid errN hPow4 errConst
  obtain ⟨hCapNn, hB2Nn, hB3Nn, hCapBd, hB2Bd, hB3Bd⟩ :=
    cmo_c3_explicit_compact_bounds net htPos hSol
  have hZ := continuumMna_c3_induces_zeroLeakRun_of_bounds net (N := N)
    (uGrid := uGrid)
    (uMid := solveItohAbeMidpointStage_picard net hCapPos
      (cmo_pos_and_invPos_nonneg hhPos).1 hLip hStepCond src t0 u0)
    hhPos hSol hLip hCapNn hB2Nn hB3Nn hCapBd hB2Bd hB3Bd hGridEnd hInit
    (fun n _ => solveItohAbeMidpointGrid_picard_step net hCapPos
      (cmo_pos_and_invPos_nonneg hhPos).1 hLip hStepCond src t0 u0 n)
  exact itohAbe_midpoint_converges_to_continuumMna net hgPos
    { stepNonneg := hZ.stepNonneg
      truncNonneg := hZ.truncNonneg
      horizonBound := hZ.horizonBound
      leakCoercive := hLeak
      initMatch := hZ.initMatch
      discreteSteps := hZ.discreteSteps
      exactMidpoint := hZ.exactMidpoint
      exactConsistency := hZ.exactConsistency
      localTruncOrder2 := hZ.localTruncOrder2 }

/-! ### Part B: Constructive Multi-Node Nonlinear Picard–Lindelöf Continuum ODE Existence -/

private theorem cmo_realAbs_sub_le_of_bounds {a b M : CauchyReal}
    (h1 : realSub a b ≤ᵣ M) (h2 : realSub b a ≤ᵣ M) :
    realAbs (realSub a b) ≤ᵣ M := by
  intro j
  obtain ⟨N1, hN1⟩ := h1 j
  obtain ⟨N2, hN2⟩ := h2 j
  refine ⟨natMax N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (le_natMax_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (le_natMax_right _ _) hn)
  apply ratAbs_le_iff.mpr
  constructor
  · have hsub_eq : (b.seq n - a.seq n) = -(a.seq n - b.seq n) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, add_comm]
    have hc1 := ord_add_le_add_right hb (a.seq n - b.seq n)
    change (b.seq n - a.seq n) + (a.seq n - b.seq n) ≤ (M.seq n + invSucc j) + (a.seq n - b.seq n) at hc1
    have hl : (b.seq n - a.seq n) + (a.seq n - b.seq n) = 0 := by rw [hsub_eq, neg_add_cancel]
    rw [hl] at hc1
    have hc2 := ord_add_le_add_right hc1 (-(M.seq n + invSucc j))
    change 0 + -(M.seq n + invSucc j) ≤
      ((M.seq n + invSucc j) + (a.seq n - b.seq n)) + -(M.seq n + invSucc j) at hc2
    rw [zero_add, add_comm (M.seq n + invSucc j), add_assoc, add_neg_cancel, add_zero] at hc2
    exact hc2
  · exact ha

private theorem cmo_uc_const_mul {f : CauchyReal → CauchyReal} {c a b : CauchyReal}
    {ω : Nat → Nat} (hf : UniformlyContinuousOn f a b ω) :
    UniformlyContinuousOn (fun t => realMul c (f t)) a b
      (fun k => ω ((realBound c + 1) * (k + 1) - 1)) := by
  intro k x y hax hxb hay hyb hxy
  have hf1 := hf ((realBound c + 1) * (k + 1) - 1) x y hax hxb hay hyb hxy
  have hDiff : realSub (realMul c (f y)) (realMul c (f x)) ≈ᵣ realMul c (realSub (f y) (f x)) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with | 0 => c.seq n | 1 => (f y).seq n | _ => (f x).seq n)
        (.sub (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 0) (cmoPVar 2)))
        (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 2))) rfl)
  have hAbsEq : realAbs (realSub (realMul c (f y)) (realMul c (f x))) ≈ᵣ
      realMul (realAbs c) (realAbs (realSub (f y) (f x))) :=
    realEquiv_trans (realAbs_congr hDiff) (_root_.AxiomaticCircuits.realAbs_mul c _)
  have hcLe : realAbs c ≤ᵣ realOfNat (realBound c + 1) :=
    realLe_trans (realAbs_le_realBound c) (cmo_realOfNat_le_mono (Nat.le_succ _))
  have hProd := realLe_trans
    (realMul_le_mul_of_nonneg_right (realAbs_nonneg _) hcLe)
    (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _) hf1)
  exact realLe_congr (realEquiv_symm hAbsEq)
    (cmo_realOfNat_succ_mul_invSucc_cancel (realBound c) k) hProd

private theorem cmo_mnaPassiveCurrent_uc {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {lipF t0 t1 : CauchyReal}
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    {u : Fin V → CauchyReal → CauchyReal} {ω : Nat → Nat}
    (hu : ∀ j : Fin V, UniformlyContinuousOn (u j) t0 t1 ω)
    (i : Fin V) :
    UniformlyContinuousOn (fun t => mnaPassiveCurrent net (fun j => u j t) i) t0 t1
      (fun k => ω ((realBound lipF + 1) * (k + 1) - 1)) := by
  intro k x y hax hxb hay hyb hxy
  have hPoint : ∀ j : Fin V,
      realAbs (realSub (u j y) (u j x)) ≤ᵣ
      realOfRat (invSucc ((realBound lipF + 1) * (k + 1) - 1)) :=
    fun j => hu j ((realBound lipF + 1) * (k + 1) - 1) x y hax hxb hay hyb hxy
  have hLipBd := hLip.lipBound (fun j => u j y) (fun j => u j x)
    (realOfRat (invSucc ((realBound lipF + 1) * (k + 1) - 1)))
    (realOfRat_invSucc_nonneg _) hPoint i
  have hLipLe : lipF ≤ᵣ realOfNat (realBound lipF + 1) :=
    realLe_trans (cmo_self_le_abs lipF)
      (realLe_trans (realAbs_le_realBound lipF) (cmo_realOfNat_le_mono (Nat.le_succ _)))
  exact realLe_trans hLipBd
    (realLe_congr (realEquiv_refl _)
      (cmo_realOfNat_succ_mul_invSucc_cancel (realBound lipF) k)
      (realMul_le_mul_of_nonneg_right (realOfRat_invSucc_nonneg _) hLipLe))

/-- Right-hand side ODE vector field `C_i⁻¹ · (src_i(t) - F_i(u(t)))` for node `i`. -/
def cmoPicardRhs {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    (src u : Fin V → CauchyReal → CauchyReal)
    (i : Fin V) (t : CauchyReal) : CauchyReal :=
  realMul (realInvPos (cmoSafeCap net i) (cmoSafeCapPos net hCapPos i))
    (realSub (src i t) (mnaPassiveCurrent net (fun j => u j t) i))

private def cmoPicardRhsMod {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    (lipF : CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (ωu : Nat → Nat) (i : Fin V) (k : Nat) : Nat :=
  let cInv := realInvPos (cmoSafeCap net i) (cmoSafeCapPos net hCapPos i)
  let m := (realBound cInv + 1) * (k + 1) - 1
  natMax (ωSrc i (2 * m + 1)) (ωu ((realBound lipF + 1) * ((2 * m + 1) + 1) - 1))

private theorem cmoPicardRhs_uc {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    {src u : Fin V → CauchyReal → CauchyReal}
    {ωSrc : Fin V → Nat → Nat} {ωu : Nat → Nat}
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (hu : ∀ j : Fin V, UniformlyContinuousOn (u j) t0 t1 ωu)
    (i : Fin V) :
    UniformlyContinuousOn (cmoPicardRhs net hCapPos src u i) t0 t1
      (cmoPicardRhsMod net hCapPos lipF ωSrc ωu i) := by
  intro k x y hax hxb hay hyb hxy
  dsimp only [cmoPicardRhsMod] at hxy
  dsimp only [cmoPicardRhs]
  exact cmo_uc_const_mul (c := realInvPos (cmoSafeCap net i) (cmoSafeCapPos net hCapPos i))
    (uniformlyContinuousOn_sub (hSrc i) (cmo_mnaPassiveCurrent_uc net hLip hu i))
    k x y hax hxb hay hyb hxy

/-- Bundled uniformly continuous multi-node curve on `[t0, t1]` (`Type`-valued, `0` choice). -/
private structure CmoUcCurve (V : Nat) (t0 t1 : CauchyReal) : Type where
  val : Fin V → CauchyReal → CauchyReal
  mod : Nat → Nat
  uc : ∀ i : Fin V, UniformlyContinuousOn (val i) t0 t1 mod

private def cmoPicardCurveZero {V : Nat} (t0 t1 : CauchyReal)
    (u0 : Fin V → CauchyReal) : CmoUcCurve V t0 t1 where
  val := fun i _ => u0 i
  mod := fun _ => 0
  uc := fun i => const_uniformlyContinuousOn (u0 i) t0 t1

private def cmoPicardCurveStep {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal)
    (cur : CmoUcCurve V t0 t1) : CmoUcCurve V t0 t1 :=
  let rhsUc : ∀ i : Fin V, UniformlyContinuousOn (cmoPicardRhs net hCapPos src cur.val i) t0 t1
      (cmoPicardRhsMod net hCapPos lipF ωSrc cur.mod i) :=
    fun i => cmoPicardRhs_uc net hCapPos hLip hSrc cur.uc i
  let modFn : Fin V → Nat → Nat := fun i k =>
    let ωi := cmoPicardRhsMod net hCapPos lipF ωSrc cur.mod i
    let Mi := ucBound (cmoPicardRhs net hCapPos src cur.val i) t0 t1 ωi
    natMax (ωi 0) ((Mi + 1) * (k + 1) - 1)
  { val := fun i t =>
      realAdd (u0 i) (indefiniteIntegral (cmoPicardRhs net hCapPos src cur.val i) t0 t1 ht01 (rhsUc i) t)
    mod := fun k => cmoFinNatMax V (fun i => modFn i k)
    uc := fun i k x y hax hxb hay hyb hxy => by
      have hIntUc : UniformlyContinuousOn
          (indefiniteIntegral (cmoPicardRhs net hCapPos src cur.val i) t0 t1 ht01 (rhsUc i))
          t0 t1 (modFn i) :=
        hasUniformDeriv_uniformlyContinuousOn_of_bound
          (ftc_part1_constructive ht01 (rhsUc i))
          (fun s hs0 hs1 => uniformlyContinuousOn_bounded (rhsUc i) hs0 hs1)
      have hxyi : realAbs (realSub y x) ≤ᵣ realOfRat (invSucc (modFn i k)) :=
        realLe_trans hxy ((realOfRat_le_iff _ _).mpr (invSucc_le_invSucc (cmo_le_finNatMax V (fun j => modFn j k) i)))
      have hStep := hIntUc k x y hax hxb hay hyb hxyi
      have hDiff :
          realSub
            (realAdd (u0 i) (indefiniteIntegral (cmoPicardRhs net hCapPos src cur.val i) t0 t1 ht01 (rhsUc i) y))
            (realAdd (u0 i) (indefiniteIntegral (cmoPicardRhs net hCapPos src cur.val i) t0 t1 ht01 (rhsUc i) x)) ≈ᵣ
          realSub
            (indefiniteIntegral (cmoPicardRhs net hCapPos src cur.val i) t0 t1 ht01 (rhsUc i) y)
            (indefiniteIntegral (cmoPicardRhs net hCapPos src cur.val i) t0 t1 ht01 (rhsUc i) x) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun r => match r with
              | 0 => (u0 i).seq n
              | 1 => (indefiniteIntegral (cmoPicardRhs net hCapPos src cur.val i) t0 t1 ht01 (rhsUc i) y).seq n
              | _ => (indefiniteIntegral (cmoPicardRhs net hCapPos src cur.val i) t0 t1 ht01 (rhsUc i) x).seq n)
            (.sub (.add (cmoPVar 0) (cmoPVar 1)) (.add (cmoPVar 0) (cmoPVar 2)))
            (.sub (cmoPVar 1) (cmoPVar 2)) rfl)
      exact realLe_congr (realAbs_congr (realEquiv_symm hDiff)) (realEquiv_refl _) hStep }

private def cmoPicardCurve {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal) : Nat → CmoUcCurve V t0 t1
  | 0 => cmoPicardCurveZero t0 t1 u0
  | m + 1 =>
      cmoPicardCurveStep net hCapPos ht01 hLip src ωSrc hSrc u0
        (cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 m)

private def cmoPicardInitDispNat {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    (lipF t0 t1 : CauchyReal)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (u0 : Fin V → CauchyReal) : Nat :=
  cmoFinNatMax V (fun i =>
    ucBound (cmoPicardRhs net hCapPos src (fun j _ => u0 j) i) t0 t1
      (cmoPicardRhsMod net hCapPos lipF ωSrc (fun _ => 0) i) * realBound (realSub t1 t0))

private theorem cmoPicardCurve_step_contraction {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hContr : realMul cmoTwo (realMul (realSub t1 t0) lipF) ≤ᵣ net.capLower)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal)
    (u w : CmoUcCurve V t0 t1)
    {d : CauchyReal} (hd : realZero ≤ᵣ d)
    (huw : ∀ (j : Fin V) (s : CauchyReal), t0 ≤ᵣ s → s ≤ᵣ t1 →
      realAbs (realSub (u.val j s) (w.val j s)) ≤ᵣ d)
    (i : Fin V) (t : CauchyReal) (ht0 : t0 ≤ᵣ t) (ht1 : t ≤ᵣ t1) :
    realAbs (realSub
      ((cmoPicardCurveStep net hCapPos ht01 hLip src ωSrc hSrc u0 u).val i t)
      ((cmoPicardCurveStep net hCapPos ht01 hLip src ωSrc hSrc u0 w).val i t)) ≤ᵣ
    realMul cmoHalf d := by
  let fu := cmoPicardRhs net hCapPos src u.val i
  let fw := cmoPicardRhs net hCapPos src w.val i
  have hfu := cmoPicardRhs_uc net hCapPos hLip hSrc u.uc i
  have hfw := cmoPicardRhs_uc net hCapPos hLip hSrc w.uc i
  have hfu_t := uniformlyContinuousOn_subinterval (realLe_refl t0) ht1 hfu
  have hfw_t := uniformlyContinuousOn_subinterval (realLe_refl t0) ht1 hfw
  have hI1 := indefiniteIntegral_eq_constructiveIntegral ht01 hfu ht0 ht1
  have hI2 := indefiniteIntegral_eq_constructiveIntegral ht01 hfw ht0 ht1
  have hSubAdd :
      realSub
        (realAdd (u0 i) (indefiniteIntegral fu t0 t1 ht01 hfu t))
        (realAdd (u0 i) (indefiniteIntegral fw t0 t1 ht01 hfw t)) ≈ᵣ
      constructiveIntegral (fun s => realSub (fu s) (fw s)) t0 t ht0
        (uniformlyContinuousOn_sub hfu_t hfw_t) := by
    have h1 :
        realSub
          (realAdd (u0 i) (indefiniteIntegral fu t0 t1 ht01 hfu t))
          (realAdd (u0 i) (indefiniteIntegral fw t0 t1 ht01 hfw t)) ≈ᵣ
        realSub (indefiniteIntegral fu t0 t1 ht01 hfu t) (indefiniteIntegral fw t0 t1 ht01 hfw t) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun r => match r with
            | 0 => (u0 i).seq n
            | 1 => (indefiniteIntegral fu t0 t1 ht01 hfu t).seq n
            | _ => (indefiniteIntegral fw t0 t1 ht01 hfw t).seq n)
          (.sub (.add (cmoPVar 0) (cmoPVar 1)) (.add (cmoPVar 0) (cmoPVar 2)))
          (.sub (cmoPVar 1) (cmoPVar 2)) rfl)
    exact realEquiv_trans h1
      (realEquiv_trans (realSub_congr hI1 hI2)
        (realEquiv_symm (constructiveIntegral_sub ht0 hfu_t hfw_t (uniformlyContinuousOn_sub hfu_t hfw_t))))
  let ci := cmoSafeCap net i
  let ciPos := cmoSafeCapPos net hCapPos i
  let ciInv := realInvPos ci ciPos
  have hciInvNn : realZero ≤ᵣ ciInv := (cmo_pos_and_invPos_nonneg ciPos).2
  have hPt : ∀ s, t0 ≤ᵣ s → s ≤ᵣ t →
      realAbs (realSub (fu s) (fw s)) ≤ᵣ realMul ciInv (realMul lipF d) := by
    intro s hs0 hst
    have hs1 : s ≤ᵣ t1 := realLe_trans hst ht1
    have hDiff : realSub (fu s) (fw s) ≈ᵣ
        realMul ciInv
          (realSub (mnaPassiveCurrent net (fun j => w.val j s) i)
            (mnaPassiveCurrent net (fun j => u.val j s) i)) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun r => match r with
            | 0 => ciInv.seq n | 1 => (src i s).seq n
            | 2 => (mnaPassiveCurrent net (fun j => u.val j s) i).seq n
            | _ => (mnaPassiveCurrent net (fun j => w.val j s) i).seq n)
          (.sub (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 2)))
                (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 3))))
          (.mul (cmoPVar 0) (.sub (cmoPVar 3) (cmoPVar 2))) rfl)
    have hAbsEq : realAbs (realSub (fu s) (fw s)) ≈ᵣ
        realMul ciInv
          (realAbs (realSub (mnaPassiveCurrent net (fun j => u.val j s) i)
            (mnaPassiveCurrent net (fun j => w.val j s) i))) :=
      realEquiv_trans (realAbs_congr hDiff)
        (realEquiv_trans (_root_.AxiomaticCircuits.realAbs_mul ciInv _)
          (realMul_congr (realAbs_of_nonneg hciInvNn) (_root_.AxiomaticCircuits.realAbs_sub_comm _ _)))
    have hFLe := hLip.lipBound (fun j => u.val j s) (fun j => w.val j s) d hd
      (fun j => huw j s hs0 hs1) i
    exact realLe_congr (realEquiv_symm hAbsEq) (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_left hciInvNn hFLe)
  have hIntBd := constructiveIntegral_abs_le ht0 (uniformlyContinuousOn_sub hfu_t hfw_t) hPt
  have hdtLe : realSub t t0 ≤ᵣ realSub t1 t0 :=
    realLe_congr (realEquiv_symm (realSub_eq_add_neg t t0)) (realEquiv_symm (realSub_eq_add_neg t1 t0))
      (realAdd_le_add ht1 (realLe_refl (realNeg t0)))
  have hMn : realZero ≤ᵣ realMul ciInv (realMul lipF d) :=
    realMul_nonneg hciInvNn (realMul_nonneg hLip.lipNonneg hd)
  have h1 := realLe_trans hIntBd (realMul_le_mul_of_nonneg_left hMn hdtLe)
  -- ciInv * (lipF * d) * (t1 - t0) = (half * ciInv) * ((2 * ((t1 - t0) * lipF)) * d) ≤ half * d
  have hRearr :
      realMul (realMul ciInv (realMul lipF d)) (realSub t1 t0) ≈ᵣ
      realMul (realMul cmoHalf ciInv) (realMul (realMul cmoTwo (realMul (realSub t1 t0) lipF)) d) := by
    have hA :
        realMul (realMul cmoHalf ciInv) (realMul (realMul cmoTwo (realMul (realSub t1 t0) lipF)) d) ≈ᵣ
        realMul (realMul cmoTwo cmoHalf) (realMul (realMul ciInv (realMul lipF d)) (realSub t1 t0)) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun r => match r with
            | 0 => cmoHalf.seq n | 1 => ciInv.seq n | 2 => cmoTwo.seq n
            | 3 => (realSub t1 t0).seq n | 4 => lipF.seq n | _ => d.seq n)
          (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (.mul (cmoPVar 2) (.mul (cmoPVar 3) (cmoPVar 4))) (cmoPVar 5)))
          (.mul (.mul (cmoPVar 2) (cmoPVar 0)) (.mul (.mul (cmoPVar 1) (.mul (cmoPVar 4) (cmoPVar 5))) (cmoPVar 3))) rfl)
    exact realEquiv_symm (realEquiv_trans hA
      (realEquiv_trans (realMul_congr cmoTwo_mul_half (realEquiv_refl _)) (realOne_mul _)))
  have hContrCi : realMul cmoTwo (realMul (realSub t1 t0) lipF) ≤ᵣ ci :=
    realLe_trans hContr (cc_le_realMax_left net.capLower (net.cap i))
  have h2 :
      realMul (realMul cmoHalf ciInv) (realMul (realMul cmoTwo (realMul (realSub t1 t0) lipF)) d) ≤ᵣ
      realMul (realMul cmoHalf ciInv) (realMul ci d) :=
    realMul_le_mul_of_nonneg_left (realMul_nonneg cmoHalf_nonneg hciInvNn)
      (realMul_le_mul_of_nonneg_right hd hContrCi)
  have hRearrCi :
      realMul (realMul cmoHalf ciInv) (realMul ci d) ≈ᵣ
      realMul cmoHalf (realMul (realMul ci ciInv) d) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq
        (fun r => match r with
          | 0 => cmoHalf.seq n | 1 => ciInv.seq n | 2 => ci.seq n | _ => d.seq n)
        (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 2) (cmoPVar 3)))
        (.mul (cmoPVar 0) (.mul (.mul (cmoPVar 2) (cmoPVar 1)) (cmoPVar 3))) rfl)
  have hCancelCi : realMul (realMul cmoHalf ciInv) (realMul ci d) ≈ᵣ realMul cmoHalf d :=
    realEquiv_trans hRearrCi
      (realMul_congr (realEquiv_refl cmoHalf)
        (realEquiv_trans (realMul_congr (realMul_invPos_cancel ci ciPos) (realEquiv_refl d))
          (realOne_mul d)))
  exact realLe_congr (realAbs_congr (realEquiv_symm hSubAdd)) (realEquiv_refl _)
    (realLe_trans h1 (realLe_congr (realEquiv_symm hRearr) hCancelCi h2))

private theorem cmoPicardCurve_step_diff {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hContr : realMul cmoTwo (realMul (realSub t1 t0) lipF) ≤ᵣ net.capLower)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal) :
    ∀ (m : Nat) (i : Fin V) (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 →
      realAbs (realSub
        ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 (m + 1)).val i t)
        ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 m).val i t)) ≤ᵣ
      realMul (cmoHalfPow m) (realOfNat (cmoPicardInitDispNat net hCapPos lipF t0 t1 src ωSrc u0))
  | 0, i, t, ht0, ht1 => by
      let f0 := cmoPicardRhs net hCapPos src (fun j _ => u0 j) i
      let ω0 := cmoPicardRhsMod net hCapPos lipF ωSrc (fun _ => 0) i
      have hf0 : UniformlyContinuousOn f0 t0 t1 ω0 :=
        cmoPicardRhs_uc net hCapPos hLip hSrc (fun j => const_uniformlyContinuousOn (u0 j) t0 t1) i
      have hSub :
          realSub
            ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 1).val i t)
            ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 0).val i t) ≈ᵣ
          constructiveIntegral f0 t0 t ht0 (uniformlyContinuousOn_subinterval (realLe_refl t0) ht1 hf0) :=
        realEquiv_trans
          (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq
              (fun r => match r with
                | 0 => (u0 i).seq n
                | _ => (indefiniteIntegral f0 t0 t1 ht01 hf0 t).seq n)
              (.sub (.add (cmoPVar 0) (cmoPVar 1)) (cmoPVar 0)) (cmoPVar 1) rfl))
          (indefiniteIntegral_eq_constructiveIntegral ht01 hf0 ht0 ht1)
      have hBd := constructiveIntegral_abs_le ht0
        (uniformlyContinuousOn_subinterval (realLe_refl t0) ht1 hf0)
        (fun s hs0 hst => uniformlyContinuousOn_bounded hf0 hs0 (realLe_trans hst ht1))
      have hdtLe : realSub t t0 ≤ᵣ realOfNat (realBound (realSub t1 t0)) :=
        realLe_trans
          (realLe_congr (realEquiv_symm (realSub_eq_add_neg t t0)) (realEquiv_symm (realSub_eq_add_neg t1 t0))
            (realAdd_le_add ht1 (realLe_refl (realNeg t0))))
          (realLe_trans (cmo_self_le_abs _) (realAbs_le_realBound (realSub t1 t0)))
      have hProd :
          realMul (realOfNat (ucBound f0 t0 t1 ω0)) (realSub t t0) ≤ᵣ
          realOfNat (ucBound f0 t0 t1 ω0 * realBound (realSub t1 t0)) :=
        realLe_congr (realEquiv_refl _)
          (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => (ratNatCast_mul _ _).symm))
          (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _) hdtLe)
      have hMax :
          realOfNat (ucBound f0 t0 t1 ω0 * realBound (realSub t1 t0)) ≤ᵣ
          realOfNat (cmoPicardInitDispNat net hCapPos lipF t0 t1 src ωSrc u0) :=
        cmo_realOfNat_le_mono (cmo_le_finNatMax V (fun j =>
          ucBound (cmoPicardRhs net hCapPos src (fun r _ => u0 r) j) t0 t1
            (cmoPicardRhsMod net hCapPos lipF ωSrc (fun _ => 0) j) * realBound (realSub t1 t0)) i)
      exact realLe_congr (realAbs_congr (realEquiv_symm hSub))
        (realEquiv_symm (realOne_mul _))
        (realLe_trans hBd (realLe_trans hProd hMax))
  | m + 1, i, t, ht0, ht1 => by
      let D0 := cmoPicardInitDispNat net hCapPos lipF t0 t1 src ωSrc u0
      have hIH := cmoPicardCurve_step_diff net hCapPos ht01 hLip hContr src ωSrc hSrc u0 m
      have hC := cmoPicardCurve_step_contraction net hCapPos ht01 hLip hContr src ωSrc hSrc u0
        (cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 (m + 1))
        (cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 m)
        (realMul_nonneg (cmoHalfPow_nonneg m) (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg D0))
        hIH i t ht0 ht1
      exact realLe_congr (realEquiv_refl _)
        (realEquiv_symm (realMul_assoc cmoHalf (cmoHalfPow m) (realOfNat D0))) hC

private theorem cmoPicardCurve_telescope_diff {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hContr : realMul cmoTwo (realMul (realSub t1 t0) lipF) ≤ᵣ net.capLower)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal)
    (p : Nat) :
    ∀ (s : Nat) (i : Fin V) (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 →
      realAbs (realSub
        ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 (p + s)).val i t)
        ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 p).val i t)) ≤ᵣ
      realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s))))
        (realOfNat (cmoPicardInitDispNat net hCapPos lipF t0 t1 src ωSrc u0))
  | 0, i, t, _, _ => by
      let D0 := cmoPicardInitDispNat net hCapPos lipF t0 t1 src ωSrc u0
      have hL : realAbs (realSub
          ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 p).val i t)
          ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 p).val i t)) ≈ᵣ realZero :=
        realEquiv_trans (realAbs_congr (realSub_self _)) (realAbs_of_nonneg (realLe_refl realZero))
      have hR : realZero ≈ᵣ
          realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow p)))
            (realOfNat D0) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun r => match r with | 0 => (realMul cmoTwo (cmoHalfPow p)).seq n | _ => (realOfNat D0).seq n)
            cmoPZero (.mul (.sub (cmoPVar 0) (cmoPVar 0)) (cmoPVar 1)) rfl)
      exact realLe_of_equiv (realEquiv_trans hL hR)
  | s + 1, i, t, ht0, ht1 => by
      let D0 := cmoPicardInitDispNat net hCapPos lipF t0 t1 src ωSrc u0
      have hTri := _root_.AxiomaticCircuits.realAbs_sub_le
        ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 (p + (s + 1))).val i t)
        ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 (p + s)).val i t)
        ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 p).val i t)
      have hIH := cmoPicardCurve_telescope_diff net hCapPos ht01 hLip hContr src ωSrc hSrc u0 p s i t ht0 ht1
      have hNext := cmoPicardCurve_step_diff net hCapPos ht01 hLip hContr src ωSrc hSrc u0 (p + s) i t ht0 ht1
      let X := realMul cmoTwo (cmoHalfPow (p + (s + 1)))
      let Y := cmoHalfPow (p + s)
      let B := realMul cmoTwo (cmoHalfPow p)
      let D := realOfNat D0
      have hTwoNext : X ≈ᵣ Y := by
        show realMul cmoTwo (cmoHalfPow (p + (s + 1))) ≈ᵣ cmoHalfPow (p + s)
        rw [Nat.add_succ p s]
        exact realEquiv_trans (realEquiv_symm (realMul_assoc cmoTwo cmoHalf (cmoHalfPow (p + s))))
          (realEquiv_trans (realMul_congr cmoTwo_mul_half (realEquiv_refl _)) (realOne_mul _))
      have hTwoY : realMul cmoTwo Y ≈ᵣ realAdd X X :=
        realEquiv_trans (realEquiv_symm (cmo_double_as_two_prod Y))
          (realAdd_congr (realEquiv_symm hTwoNext) (realEquiv_symm hTwoNext))
      have hAlg :
          realAdd (realMul Y D) (realMul (realSub B (realMul cmoTwo Y)) D) ≈ᵣ
          realMul (realSub B X) D :=
        realEquiv_trans
          (realAdd_congr
            (realMul_congr (realEquiv_symm hTwoNext) (realEquiv_refl D))
            (realMul_congr (realSub_congr (realEquiv_refl B) hTwoY) (realEquiv_refl D)))
          (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq
              (fun r => match r with | 0 => X.seq n | 1 => B.seq n | _ => D.seq n)
              (.add (.mul (cmoPVar 0) (cmoPVar 2))
                    (.mul (.sub (cmoPVar 1) (.add (cmoPVar 0) (cmoPVar 0))) (cmoPVar 2)))
              (.mul (.sub (cmoPVar 1) (cmoPVar 0)) (cmoPVar 2)) rfl))
      exact realLe_trans hTri (realLe_congr (realEquiv_refl _) hAlg (realAdd_le_add hNext hIH))

private def cmoPicardUnifMod {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    (lipF t0 t1 : CauchyReal)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (u0 : Fin V → CauchyReal) (k : Nat) : Nat :=
  let D0 := cmoPicardInitDispNat net hCapPos lipF t0 t1 src ωSrc u0
  ((D0 + D0) + 1) * (k + 1) - 1

private theorem cmoPicardCurve_isCauchy {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hContr : realMul cmoTwo (realMul (realSub t1 t0) lipF) ≤ᵣ net.capLower)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal)
    (i : Fin V) (t : CauchyReal) :
    RealCauchySeq
      (fun m => (cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 m).val i (clampInterval t0 t1 t))
      (cmoPicardUnifMod net hCapPos lipF t0 t1 src ωSrc u0) := by
  let D0 := cmoPicardInitDispNat net hCapPos lipF t0 t1 src ωSrc u0
  let M := cmoPicardUnifMod net hCapPos lipF t0 t1 src ωSrc u0
  let tc := clampInterval t0 t1 t
  have htc0 : t0 ≤ᵣ tc := clampInterval_ge_left t0 t1 t
  have htc1 : tc ≤ᵣ t1 := clampInterval_le_right ht01 t
  have hTail : ∀ (k p s : Nat), M k ≤ p →
      realAbs (realSub
        ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 (p + s)).val i tc)
        ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 p).val i tc)) ≤ᵣ
      realOfRat (invSucc k) := by
    intro k p s hp
    have hTel := cmoPicardCurve_telescope_diff net hCapPos ht01 hLip hContr src ωSrc hSrc u0 p s i tc htc0 htc1
    have hDropNn : realZero ≤ᵣ realMul (realMul cmoTwo (cmoHalfPow (p + s))) (realOfNat D0) :=
      realMul_nonneg (realMul_nonneg cmoTwo_nonneg (cmoHalfPow_nonneg (p + s)))
        (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg D0)
    have hSubLe :
        realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s))))
          (realOfNat D0) ≤ᵣ
        realMul (realMul cmoTwo (cmoHalfPow p)) (realOfNat D0) := by
      have hId :
          realAdd
            (realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s))))
              (realOfNat D0))
            (realMul (realMul cmoTwo (cmoHalfPow (p + s))) (realOfNat D0)) ≈ᵣ
          realMul (realMul cmoTwo (cmoHalfPow p)) (realOfNat D0) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq
            (fun r => match r with
              | 0 => (realMul cmoTwo (cmoHalfPow p)).seq n
              | 1 => (realMul cmoTwo (cmoHalfPow (p + s))).seq n
              | _ => (realOfNat D0).seq n)
            (.add (.mul (.sub (cmoPVar 0) (cmoPVar 1)) (cmoPVar 2)) (.mul (cmoPVar 1) (cmoPVar 2)))
            (.mul (cmoPVar 0) (cmoPVar 2)) rfl)
      exact realLe_congr (realAdd_zero _) hId (realAdd_le_add (realLe_refl _) hDropNn)
    have hTwoD0 : realMul cmoTwo (realOfNat D0) ≤ᵣ realOfNat ((D0 + D0) + 1) :=
      realLe_trans
        (realLe_of_equiv (realEquiv_trans (realEquiv_symm (cmo_double_as_two_prod (realOfNat D0)))
          (_root_.AxiomaticCircuits.shared_500_cc_realOfNat_add D0 D0)))
        (cmo_realOfNat_le_mono (Nat.le_succ (D0 + D0)))
    have hRearr :
        realMul (realMul cmoTwo (cmoHalfPow p)) (realOfNat D0) ≈ᵣ
        realMul (realMul cmoTwo (realOfNat D0)) (cmoHalfPow p) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq
          (fun r => match r with | 0 => cmoTwo.seq n | 1 => (cmoHalfPow p).seq n | _ => (realOfNat D0).seq n)
          (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (cmoPVar 2))
          (.mul (.mul (cmoPVar 0) (cmoPVar 2)) (cmoPVar 1)) rfl)
    have hPowLe : cmoHalfPow p ≤ᵣ realOfRat (invSucc (M k)) :=
      realLe_trans (cmoHalfPow_le_invSucc p) ((realOfRat_le_iff _ _).mpr (invSucc_le_invSucc hp))
    have hProdLe := realLe_trans
      (realMul_le_mul_of_nonneg_right (cmoHalfPow_nonneg p) hTwoD0)
      (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _) hPowLe)
    exact realLe_trans hTel
      (realLe_trans hSubLe
        (realLe_congr (realEquiv_symm hRearr) (cmo_realOfNat_succ_mul_invSucc_cancel (D0 + D0) k) hProdLe))
  intro k p q hp hq
  cases cmo_nat_le_total_add p q with
  | inl hps =>
      obtain ⟨s, rfl⟩ := hps
      have hb := cmo_bounds_of_abs_le (hTail k p s hp)
      exact ⟨realLe_congr (cmo_neg_sub _ _) (realEquiv_refl _) hb.2, hb.1⟩
  | inr hqs =>
      obtain ⟨s, rfl⟩ := hqs
      have hb := cmo_bounds_of_abs_le (hTail k q s hq)
      exact ⟨hb.1, realLe_congr (cmo_neg_sub _ _) (realEquiv_refl _) hb.2⟩

/-- **Computable `Type`-Level Constructive Picard–Lindelöf Continuum MNA ODE Solution**:
    Constructs `v* : Fin V → CauchyReal → CauchyReal` on `[t0, t1]` via diagonal `realLim` of
    Picard integral iterates (`0` axioms, `0 noncomputable`, `0 Classical.choice`). -/
def solveContinuumMna_picard {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hContr : realMul cmoTwo (realMul (realSub t1 t0) lipF) ≤ᵣ net.capLower)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal)
    (i : Fin V) (t : CauchyReal) : CauchyReal :=
  realLim
    (fun m => (cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 m).val i (clampInterval t0 t1 t))
    (cmoPicardUnifMod net hCapPos lipF t0 t1 src ωSrc u0)
    (cmoPicardCurve_isCauchy net hCapPos ht01 hLip hContr src ωSrc hSrc u0 i t)

/-- Explicit uniform continuity modulus of `solveContinuumMna_picard` on `[t0, t1]`. -/
def solveContinuumMna_picard_ucMod {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal) (k : Nat) : Nat :=
  let M := cmoPicardUnifMod net hCapPos lipF t0 t1 src ωSrc u0
  let mk := natMax (M (4 * (3 * k + 2) + 3)) (4 * (3 * k + 2) + 3)
  (cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 mk).mod (3 * k + 2)

private theorem solveContinuumMna_picard_tendsto {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hContr : realMul cmoTwo (realMul (realSub t1 t0) lipF) ≤ᵣ net.capLower)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal)
    (k m : Nat)
    (hm : natMax (cmoPicardUnifMod net hCapPos lipF t0 t1 src ωSrc u0 (4 * k + 3)) (4 * k + 3) ≤ m)
    (i : Fin V) (t : CauchyReal) (ht0 : t0 ≤ᵣ t) (ht1 : t ≤ᵣ t1) :
    realAbs (realSub
      ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 m).val i t)
      (solveContinuumMna_picard net hCapPos ht01 hLip hContr src ωSrc hSrc u0 i t)) ≤ᵣ
    realOfRat (invSucc k) := by
  have hLim := realLim_tendsto
    (fun r => (cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 r).val i (clampInterval t0 t1 t))
    (cmoPicardUnifMod net hCapPos lipF t0 t1 src ωSrc u0)
    (cmoPicardCurve_isCauchy net hCapPos ht01 hLip hContr src ωSrc hSrc u0 i t) k m hm
  have hCl := cmo_realAbs_sub_le_of_bounds hLim.1 hLim.2
  have hClampEq :
      (cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 m).val i (clampInterval t0 t1 t) ≈ᵣ
      (cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 m).val i t :=
    uniformlyContinuousOn_eval_congr
      ((cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 m).uc i)
      (clampInterval_ge_left t0 t1 t) (clampInterval_le_right ht01 t) ht0 ht1
      (clampInterval_eq_of_mem ht0 ht1)
  exact realLe_congr (realAbs_congr (realSub_congr hClampEq (realEquiv_refl _))) (realEquiv_refl _) hCl

private theorem solveContinuumMna_picard_uc {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hContr : realMul cmoTwo (realMul (realSub t1 t0) lipF) ≤ᵣ net.capLower)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal)
    (i : Fin V) :
    UniformlyContinuousOn
      (solveContinuumMna_picard net hCapPos ht01 hLip hContr src ωSrc hSrc u0 i) t0 t1
      (solveContinuumMna_picard_ucMod net hCapPos ht01 hLip src ωSrc hSrc u0) := by
  intro k x y hax hxb hay hyb hxy
  let k3 := 3 * k + 2
  let M := cmoPicardUnifMod net hCapPos lipF t0 t1 src ωSrc u0
  let mk := natMax (M (4 * k3 + 3)) (4 * k3 + 3)
  let vm := cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 mk
  let vs := solveContinuumMna_picard net hCapPos ht01 hLip hContr src ωSrc hSrc u0
  have h1 : realAbs (realSub (vs i y) (vm.val i y)) ≤ᵣ realOfRat (invSucc k3) :=
    realLe_congr (_root_.AxiomaticCircuits.realAbs_sub_comm _ _) (realEquiv_refl _)
      (solveContinuumMna_picard_tendsto net hCapPos ht01 hLip hContr src ωSrc hSrc u0 k3 mk (Nat.le_refl _) i y hay hyb)
  have h2 : realAbs (realSub (vm.val i y) (vm.val i x)) ≤ᵣ realOfRat (invSucc k3) :=
    vm.uc i k3 x y hax hxb hay hyb hxy
  have h3 : realAbs (realSub (vm.val i x) (vs i x)) ≤ᵣ realOfRat (invSucc k3) :=
    solveContinuumMna_picard_tendsto net hCapPos ht01 hLip hContr src ωSrc hSrc u0 k3 mk (Nat.le_refl _) i x hax hxb
  have hTri1 := _root_.AxiomaticCircuits.realAbs_sub_le (vs i y) (vm.val i y) (vs i x)
  have hTri2 := _root_.AxiomaticCircuits.realAbs_sub_le (vm.val i y) (vm.val i x) (vs i x)
  have hSum3 : realAdd (realOfRat (invSucc k3)) (realAdd (realOfRat (invSucc k3)) (realOfRat (invSucc k3))) ≈ᵣ
      realOfRat (invSucc k) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
      change invSucc (3 * k + 2) + (invSucc (3 * k + 2) + invSucc (3 * k + 2)) = invSucc k
      rw [invSucc_eq_inv, invSucc_eq_inv]
      have hne : ratNatCast ((3 * k + 2) + 1) ≠ (0 : FieldLeanRat) := ratNatCast_ne_zero (3 * k + 2)
      have hne1 : ratNatCast (k + 1) ≠ (0 : FieldLeanRat) := ratNatCast_ne_zero k
      have h3k : (3 * k + 2) + 1 = 3 * (k + 1) := (Nat.mul_succ 3 k).symm
      have hprod : ratNatCast ((3 * k + 2) + 1) = ratNatCast 3 * ratNatCast (k + 1) := by
        rw [h3k, ratNatCast_mul]
      have h3eq : (1 : FieldLeanRat) + (1 + 1) = ratNatCast 3 := by
        rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_succ, ratNatCast_zero, zero_add, add_assoc]
      have hinv1 : inv (ratNatCast ((3 * k + 2) + 1)) * ratNatCast ((3 * k + 2) + 1) = (1 : FieldLeanRat) := by
        rw [mul_comm, mul_inv_cancel hne]
      have hinv2 : inv (ratNatCast (k + 1)) * ratNatCast (k + 1) = (1 : FieldLeanRat) := by
        rw [mul_comm, mul_inv_cancel hne1]
      have hmul :
          (inv (ratNatCast ((3 * k + 2) + 1)) +
            (inv (ratNatCast ((3 * k + 2) + 1)) + inv (ratNatCast ((3 * k + 2) + 1)))) *
            ratNatCast ((3 * k + 2) + 1) =
          inv (ratNatCast (k + 1)) * ratNatCast ((3 * k + 2) + 1) := by
        rw [add_mul, add_mul, hinv1, h3eq, hprod,
            mul_comm (ratNatCast 3) (ratNatCast (k + 1)), ← mul_assoc, hinv2, one_mul]
      have hres := congrArg (fun z => z * inv (ratNatCast ((3 * k + 2) + 1))) hmul
      dsimp only [] at hres
      rwa [mul_assoc, mul_assoc, mul_inv_cancel hne, mul_one, mul_one] at hres)
  exact realLe_trans hTri1
    (realLe_trans (realAdd_le_add h1 (realLe_trans hTri2 (realAdd_le_add h2 h3)))
      (realLe_of_equiv hSum3))

/-- Explicit computable derivative `dv* = C⁻¹ · (src - F(v*))` of `solveContinuumMna_picard`. -/
def solveContinuumMna_picard_deriv {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hContr : realMul cmoTwo (realMul (realSub t1 t0) lipF) ≤ᵣ net.capLower)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal) : Fin V → CauchyReal → CauchyReal :=
  cmoPicardRhs net hCapPos src
    (solveContinuumMna_picard net hCapPos ht01 hLip hContr src ωSrc hSrc u0)

/-- Explicit uniform differentiability modulus of `solveContinuumMna_picard` on `[t0, t1]`. -/
def solveContinuumMna_picard_derivMod {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal) (i : Fin V) : Nat → Nat :=
  cmoPicardRhsMod net hCapPos lipF ωSrc
    (solveContinuumMna_picard_ucMod net hCapPos ht01 hLip src ωSrc hSrc u0) i

/-- **Constructive Zero-Axiom Multi-Node Nonlinear Picard–Lindelöf Continuum MNA ODE Existence & Uniqueness**:
    For ANY `ContinuumMnaNetwork V E` with `RealPos net.capLower`, global `L^∞`-Lipschitz passive
    current `hLip`, uniformly continuous forcing `src`, and contraction horizon
    `2 · (t1 - t0) · lipF ≤ᵣ net.capLower`, the computable `Type`-level Picard limit trajectory
    `v* = solveContinuumMna_picard` satisfies:
    1. `IsContinuumMnaSolutionAutoOn net src v* dv* t0 t1 ω*` (uniformly differentiable, exact KCL ODE);
    2. Initial condition `∀ i, v* i t0 ≈ᵣ u0 i`;
    3. Uniqueness (when `RealPos (t1 - t0)`): every other `IsContinuumMnaSolutionAutoOn` matching `u0`
       at `t0` coincides identically with `v*` on `[t0, t1]`. -/
theorem continuumMna_picard_existence_and_unique {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (htPos : RealPos (realSub t1 t0))
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hContr : realMul cmoTwo (realMul (realSub t1 t0) lipF) ≤ᵣ net.capLower)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal) :
    let vStar := solveContinuumMna_picard net hCapPos ht01 hLip hContr src ωSrc hSrc u0
    let dvStar := solveContinuumMna_picard_deriv net hCapPos ht01 hLip hContr src ωSrc hSrc u0
    let ωStar := solveContinuumMna_picard_derivMod net hCapPos ht01 hLip src ωSrc hSrc u0
    IsContinuumMnaSolutionAutoOn net src vStar dvStar t0 t1 ωStar ∧
    (∀ i : Fin V, vStar i t0 ≈ᵣ u0 i) ∧
    (∀ (w dw : Fin V → CauchyReal → CauchyReal) (ωw : Fin V → Nat → Nat),
      IsContinuumMnaSolutionAutoOn net src w dw t0 t1 ωw →
      (∀ i : Fin V, w i t0 ≈ᵣ u0 i) →
      ∀ (i : Fin V) (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 → w i t ≈ᵣ vStar i t) := by
  intro vStar dvStar ωStar
  have hvUc : ∀ j : Fin V, UniformlyContinuousOn (vStar j) t0 t1
      (solveContinuumMna_picard_ucMod net hCapPos ht01 hLip src ωSrc hSrc u0) :=
    solveContinuumMna_picard_uc net hCapPos ht01 hLip hContr src ωSrc hSrc u0
  let vStarCurve : CmoUcCurve V t0 t1 :=
    { val := vStar
      mod := solveContinuumMna_picard_ucMod net hCapPos ht01 hLip src ωSrc hSrc u0
      uc := hvUc }
  have hdvUc : ∀ i : Fin V, UniformlyContinuousOn (dvStar i) t0 t1 (ωStar i) :=
    fun i => cmoPicardRhs_uc net hCapPos hLip hSrc hvUc i
  -- Fixed-point integral equation: vStar i t ≈ᵣ u0 i + ∫_{t0}^t dvStar i s ds
  have hFixed : ∀ (i : Fin V) (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 →
      realAdd (u0 i) (indefiniteIntegral (dvStar i) t0 t1 ht01 (hdvUc i) t) ≈ᵣ vStar i t := by
    intro i t ht0 ht1
    let M := cmoPicardUnifMod net hCapPos lipF t0 t1 src ωSrc u0
    refine realEquiv_of_tendsto
      (s := fun m => (cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 (m + 1)).val i t) ?_ ?_
    · intro k
      refine ⟨natMax (M (4 * k + 3)) (4 * k + 3), fun m hm => ?_⟩
      have hStep := cmoPicardCurve_step_contraction net hCapPos ht01 hLip hContr src ωSrc hSrc u0
        (cmoPicardCurve net hCapPos ht01 hLip src ωSrc hSrc u0 m) vStarCurve
        (realOfRat_invSucc_nonneg k)
        (fun j s hs0 hs1 => solveContinuumMna_picard_tendsto net hCapPos ht01 hLip hContr src ωSrc hSrc u0 k m hm j s hs0 hs1)
        i t ht0 ht1
      exact realLe_trans hStep
        (realLe_congr (realEquiv_refl _) (realOne_mul _)
          (realMul_le_mul_of_nonneg_right (realOfRat_invSucc_nonneg k) cmo_half_le_one))
    · intro k
      refine ⟨natMax (M (4 * k + 3)) (4 * k + 3), fun m hm => ?_⟩
      exact solveContinuumMna_picard_tendsto net hCapPos ht01 hLip hContr src ωSrc hSrc u0 k (m + 1)
        (Nat.le_trans hm (Nat.le_succ m)) i t ht0 ht1
  have hSol : IsContinuumMnaSolutionAutoOn net src vStar dvStar t0 t1 ωStar :=
    { intervalOrd := ht01
      hasDeriv := fun i => by
        have hFtc := ftc_part1_constructive ht01 (hdvUc i)
        have hAddD : HasUniformDeriv
            (fun t => realAdd (u0 i) (indefiniteIntegral (dvStar i) t0 t1 ht01 (hdvUc i) t))
            (dvStar i) t0 t1 (ωStar i) := by
          intro k x y hax hxb hay hyb hxy
          have hDiff :
              realSub
                (realAdd (u0 i) (indefiniteIntegral (dvStar i) t0 t1 ht01 (hdvUc i) y))
                (realAdd (u0 i) (indefiniteIntegral (dvStar i) t0 t1 ht01 (hdvUc i) x)) ≈ᵣ
              realSub
                (indefiniteIntegral (dvStar i) t0 t1 ht01 (hdvUc i) y)
                (indefiniteIntegral (dvStar i) t0 t1 ht01 (hdvUc i) x) :=
            _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
              cmo_poly_seq_eq
                (fun r => match r with
                  | 0 => (u0 i).seq n
                  | 1 => (indefiniteIntegral (dvStar i) t0 t1 ht01 (hdvUc i) y).seq n
                  | _ => (indefiniteIntegral (dvStar i) t0 t1 ht01 (hdvUc i) x).seq n)
                (.sub (.add (cmoPVar 0) (cmoPVar 1)) (.add (cmoPVar 0) (cmoPVar 2)))
                (.sub (cmoPVar 1) (cmoPVar 2)) rfl)
          exact realLe_congr
            (realAbs_congr (realSub_congr (realEquiv_symm hDiff) (realEquiv_refl _)))
            (realEquiv_refl _)
            (hFtc k x y hax hxb hay hyb hxy)
        exact hasUniformDeriv_congr (fun t ht0 ht1 => hFixed i t ht0 ht1)
          (fun _ _ _ => realEquiv_refl _) hAddD
      kclOde := fun i t _ _ => by
        let ci := cmoSafeCap net i
        let ciPos := cmoSafeCapPos net hCapPos i
        have hCapEq : net.cap i ≈ᵣ ci := realEquiv_symm (cmoSafeCap_eq_cap net i)
        exact realEquiv_trans
          (realMul_congr hCapEq (realEquiv_refl _))
          (realEquiv_trans
            (realEquiv_symm (realMul_assoc ci (realInvPos ci ciPos) _))
            (realEquiv_trans
              (realMul_congr (realMul_invPos_cancel ci ciPos) (realEquiv_refl _))
              (realOne_mul _))) }
  have hInit : ∀ i : Fin V, vStar i t0 ≈ᵣ u0 i := by
    intro i
    have hI0 : indefiniteIntegral (dvStar i) t0 t1 ht01 (hdvUc i) t0 ≈ᵣ realZero := by
      have hEq := indefiniteIntegral_eq_constructiveIntegral ht01 (hdvUc i) (realLe_refl t0) ht01
      have hBd := constructiveIntegral_abs_le (realLe_refl t0)
        (uniformlyContinuousOn_subinterval (realLe_refl t0) ht01 (hdvUc i))
        (fun s hs0 hs1 => uniformlyContinuousOn_bounded (hdvUc i) hs0 (realLe_trans hs1 ht01))
      have hZero : realMul (realOfNat (ucBound (dvStar i) t0 t1 (ωStar i))) (realSub t0 t0) ≈ᵣ realZero :=
        realEquiv_trans (realMul_congr (realEquiv_refl _) (realSub_self t0)) (realMul_zero_right _)
      exact realEquiv_trans hEq (realEquiv_of_realAbs_le_zero (realLe_congr (realEquiv_refl _) hZero hBd))
    exact realEquiv_trans (realEquiv_symm (hFixed i t0 (realLe_refl t0) ht01))
      (realEquiv_trans (realAdd_congr (realEquiv_refl (u0 i)) hI0) (realAdd_zero (u0 i)))
  refine ⟨hSol, hInit, ?_⟩
  intro w dw ωw hw hwInit i t ht0 ht1
  have hUniq := (continuumMna_contraction_and_ivp_unique_auto net htPos hw hSol).2.2 hCapPos
    (fun j => realEquiv_trans (hwInit j) (realEquiv_symm (hInit j)))
  exact hUniq t ht0 ht1 i

/-! ### Part C: Unforced Autonomous Nonlinear Josephson-Shunted Continuum Existence Witness -/

/-- Horizon `T = 1/12` for the unforced nonlinear Josephson-shunted gyrator network (`2 · (1/12) · 6 = 1`). -/
def cmoTwelfth : CauchyReal := realOfRat (invSucc 11)

/-- **Unforced Autonomous Nonlinear Josephson-Shunted Continuum Existence, Uniqueness & Energy Decay**:
    With **zero forcing** (`src ≡ 0`, zero manufactured forcing!) and non-trivial initial state
    `u0 = (1, 0)` on the transcendental nonlinear circuit `twoNodeJosephsonPicardNet`
    (`g(u) = u + sin u`, skew gyrator, `L_F = 6`, `C_min = 1`) over `[0, 1/12]`:
    1. Constructs an exact computable `Type`-level continuum solution `v*` satisfying the
       autonomous nonlinear MNA ODE `C_i v*_i'(t) ≈ᵣ -F_i(v*(t))` and `v*(0) ≈ᵣ (1, 0)`;
    2. Certifies uniqueness among all continuum solutions starting at `(1, 0)`;
    3. Certifies passive capacitive Lyapunov energy decay `E_C(v*(t)) ≤ᵣ 1` for all `t ∈ [0, 1/12]`. -/
theorem twoNodeAutonomousJosephson_picard_existence_and_decay :
    let hOnePos : RealPos realOne := realPos_of_rat_pos (ratNatCast_pos 0)
    let h012 : realZero ≤ᵣ cmoTwelfth := realOfRat_invSucc_nonneg 11
    let hContr : realMul cmoTwo (realMul (realSub cmoTwelfth realZero) cmoSix) ≤ᵣ realOne := by
      refine realLe_of_equiv ?_
      exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
        change (1 + 1) * ((invSucc 11 - 0) * ((1 + 1 + (1 + 1)) + (1 + 1))) = (1 : FieldLeanRat)
        decide)
    let src0 : Fin 2 → CauchyReal → CauchyReal := fun _ _ => realZero
    let ω0 : Fin 2 → Nat → Nat := fun _ _ => 0
    let hSrc0 : ∀ j : Fin 2, UniformlyContinuousOn (src0 j) realZero cmoTwelfth (ω0 j) :=
      fun _ => const_uniformlyContinuousOn realZero realZero cmoTwelfth
    let u0 : Fin 2 → CauchyReal := fun i => if i.val = 0 then realOne else realZero
    let vStar := solveContinuumMna_picard twoNodeJosephsonPicardNet hOnePos h012
      twoNodeJosephsonPicardNet_isLipschitz hContr src0 ω0 hSrc0 u0
    let dvStar := solveContinuumMna_picard_deriv twoNodeJosephsonPicardNet hOnePos h012
      twoNodeJosephsonPicardNet_isLipschitz hContr src0 ω0 hSrc0 u0
    let ωStar := solveContinuumMna_picard_derivMod twoNodeJosephsonPicardNet hOnePos h012
      twoNodeJosephsonPicardNet_isLipschitz src0 ω0 hSrc0 u0
    IsContinuumMnaSolutionAutoOn twoNodeJosephsonPicardNet src0 vStar dvStar realZero cmoTwelfth ωStar ∧
    (vStar cmoFin2Zero realZero ≈ᵣ realOne ∧ vStar cmoFin2One realZero ≈ᵣ realZero) ∧
    (∀ (w dw : Fin 2 → CauchyReal → CauchyReal) (ωw : Fin 2 → Nat → Nat),
      IsContinuumMnaSolutionAutoOn twoNodeJosephsonPicardNet src0 w dw realZero cmoTwelfth ωw →
      (∀ i : Fin 2, w i realZero ≈ᵣ u0 i) →
      ∀ (i : Fin 2) (t : CauchyReal), realZero ≤ᵣ t → t ≤ᵣ cmoTwelfth → w i t ≈ᵣ vStar i t) ∧
    (∀ t : CauchyReal, realZero ≤ᵣ t → t ≤ᵣ cmoTwelfth →
      cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap (fun i => vStar i t) ≤ᵣ realOne) := by
  let hOnePos : RealPos realOne := realPos_of_rat_pos (ratNatCast_pos 0)
  let h012 : realZero ≤ᵣ cmoTwelfth := realOfRat_invSucc_nonneg 11
  let htPos : RealPos (realSub cmoTwelfth realZero) :=
    ⟨11, 0, fun _ _ => by change invSucc 11 ≤ invSucc 11 - 0; rw [sub_zero]; exact le_refl _⟩
  let hContr : realMul cmoTwo (realMul (realSub cmoTwelfth realZero) cmoSix) ≤ᵣ realOne := by
    refine realLe_of_equiv ?_
    exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
      change (1 + 1) * ((invSucc 11 - 0) * ((1 + 1 + (1 + 1)) + (1 + 1))) = (1 : FieldLeanRat)
      decide)
  let src0 : Fin 2 → CauchyReal → CauchyReal := fun _ _ => realZero
  let ω0 : Fin 2 → Nat → Nat := fun _ _ => 0
  let hSrc0 : ∀ j : Fin 2, UniformlyContinuousOn (src0 j) realZero cmoTwelfth (ω0 j) :=
    fun _ => const_uniformlyContinuousOn realZero realZero cmoTwelfth
  let u0 : Fin 2 → CauchyReal := fun i => if i.val = 0 then realOne else realZero
  obtain ⟨hSol, hInit, hUniq⟩ :=
    continuumMna_picard_existence_and_unique twoNodeJosephsonPicardNet hOnePos h012 htPos
      twoNodeJosephsonPicardNet_isLipschitz hContr src0 ω0 hSrc0 u0
  refine ⟨hSol, ⟨hInit cmoFin2Zero, hInit cmoFin2One⟩, hUniq, ?_⟩
  -- Passive Lyapunov energy bound: compare vStar against the zero equilibrium solution w ≡ 0
  have hZeroSol : IsContinuumMnaSolutionAutoOn twoNodeJosephsonPicardNet src0 src0 src0
      realZero cmoTwelfth ω0 :=
    { intervalOrd := h012
      hasDeriv := fun _ => hasUniformDeriv_const realZero realZero cmoTwelfth
      kclOde := fun i _ _ _ => by
        have hSin0 : realSin (realSub realZero realZero) ≈ᵣ realZero :=
          realEquiv_trans (realSin_congr (realSub_self realZero)) realSin_zero
        cases cmo_fin2_cases i with
        | inl hi0 =>
            rw [hi0]
            have hRhs : realSub realZero (mnaPassiveCurrent twoNodeJosephsonPicardNet (fun _ => realZero) cmoFin2Zero) ≈ᵣ
                realNeg (realSin (realSub realZero realZero)) :=
              _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
                cmo_poly_seq_eq (fun _ => (realSin (realSub realZero realZero)).seq n)
                  (.sub cmoPZero
                    (.add (.add (.add cmoPZero (.mul cmoPZero cmoPZero)) (.mul cmoPOne cmoPZero))
                          (.add (.mul cmoPOne cmoPZero)
                                (.add cmoPZero (.mul (.sub cmoPOne cmoPZero) (.add (.sub cmoPZero cmoPZero) (cmoPVar 0)))))))
                  (.neg (cmoPVar 0)) rfl)
            exact realEquiv_trans (realMul_zero_right realOne)
              (realEquiv_symm (realEquiv_trans hRhs (realEquiv_trans (realNeg_congr hSin0) realNeg_zero)))
        | inr hi1 =>
            rw [hi1]
            have hRhs : realSub realZero (mnaPassiveCurrent twoNodeJosephsonPicardNet (fun _ => realZero) cmoFin2One) ≈ᵣ
                realSin (realSub realZero realZero) :=
              _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
                cmo_poly_seq_eq (fun _ => (realSin (realSub realZero realZero)).seq n)
                  (.sub cmoPZero
                    (.add (.add (.add cmoPZero (.mul (.neg cmoPOne) cmoPZero)) (.mul cmoPZero cmoPZero))
                          (.add (.mul cmoPOne cmoPZero)
                                (.add cmoPZero (.mul (.sub cmoPZero cmoPOne) (.add (.sub cmoPZero cmoPZero) (cmoPVar 0)))))))
                  (cmoPVar 0) rfl)
            exact realEquiv_trans (realMul_zero_right realOne)
              (realEquiv_symm (realEquiv_trans hRhs hSin0)) }
  have hContrE := (continuumMna_contraction_and_ivp_unique_auto twoNodeJosephsonPicardNet htPos hSol hZeroSol).2.1
  intro t ht0 ht1
  have hE := hContrE t ht0 ht1
  have hL : cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap
      (fun i => realSub
        (solveContinuumMna_picard twoNodeJosephsonPicardNet hOnePos h012
          twoNodeJosephsonPicardNet_isLipschitz hContr src0 ω0 hSrc0 u0 i t) realZero) ≈ᵣ
      cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap
        (fun i => solveContinuumMna_picard twoNodeJosephsonPicardNet hOnePos h012
          twoNodeJosephsonPicardNet_isLipschitz hContr src0 ω0 hSrc0 u0 i t) :=
    cmoFinSum_congr 2 (fun i =>
      realMul_congr (realEquiv_refl _)
        (realMul_congr (realSub_zero _) (realSub_zero _)))
  have hR : cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap
      (fun i => realSub
        (solveContinuumMna_picard twoNodeJosephsonPicardNet hOnePos h012
          twoNodeJosephsonPicardNet_isLipschitz hContr src0 ω0 hSrc0 u0 i realZero) realZero) ≈ᵣ
      realOne := by
    have h0Eq : realSub
        (solveContinuumMna_picard twoNodeJosephsonPicardNet hOnePos h012
          twoNodeJosephsonPicardNet_isLipschitz hContr src0 ω0 hSrc0 u0 cmoFin2Zero realZero) realZero ≈ᵣ
        realOne := realEquiv_trans (realSub_zero _) (hInit cmoFin2Zero)
    have h1Eq : realSub
        (solveContinuumMna_picard twoNodeJosephsonPicardNet hOnePos h012
          twoNodeJosephsonPicardNet_isLipschitz hContr src0 ω0 hSrc0 u0 cmoFin2One realZero) realZero ≈ᵣ
        realZero := realEquiv_trans (realSub_zero _) (hInit cmoFin2One)
    have hSum : cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap
        (fun i => realSub
          (solveContinuumMna_picard twoNodeJosephsonPicardNet hOnePos h012
            twoNodeJosephsonPicardNet_isLipschitz hContr src0 ω0 hSrc0 u0 i realZero) realZero) ≈ᵣ
        realAdd (realAdd realZero (realMul realOne (realMul realOne realOne)))
                (realMul realOne (realMul realZero realZero)) :=
      realAdd_congr
        (realAdd_congr (realEquiv_refl _) (realMul_congr (realEquiv_refl _) (realMul_congr h0Eq h0Eq)))
        (realMul_congr (realEquiv_refl _) (realMul_congr h1Eq h1Eq))
    exact realEquiv_trans hSum
      (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
        change (0 + 1 * (1 * 1)) + 1 * (0 * 0) = (1 : FieldLeanRat)
        decide))
  exact realLe_congr hL hR hE

/-! ### Part D: Constructive Trichotomy-Free Seam Gluing & Global Multi-Patch Picard–Lindelöf Continuation -/

private theorem cmo_realMax_abs_sub_le (x y m : CauchyReal) :
    realAbs (realSub (ccRealMax y m) (ccRealMax x m)) ≤ᵣ realAbs (realSub y x) := by
  have h1 : ∀ a b : CauchyReal,
      realSub (ccRealMax b m) (ccRealMax a m) ≤ᵣ realAbs (realSub b a) := by
    intro a b
    have hLe : ccRealMax b m ≤ᵣ realAdd (ccRealMax a m) (realAbs (realSub b a)) := by
      refine _root_.AxiomaticCircuits.shared_926_cc_realMax_le ?_ ?_
      · have hEq : b ≈ᵣ realAdd a (realSub b a) :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq (fun r => match r with | 0 => a.seq n | _ => b.seq n)
              (cmoPVar 1) (.add (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 0))) rfl)
        exact realLe_congr (realEquiv_symm hEq) (realEquiv_refl _)
          (realAdd_le_add (cc_le_realMax_left a m) (cmo_self_le_abs (realSub b a)))
      · exact realLe_congr (realAdd_zero m) (realEquiv_refl _)
          (realAdd_le_add (_root_.AxiomaticCircuits.shared_3_cc_le_realMax_right a m)
            (realAbs_nonneg (realSub b a)))
    have hSub := realAdd_le_add hLe (realLe_refl (realNeg (ccRealMax a m)))
    have hL : realAdd (ccRealMax b m) (realNeg (ccRealMax a m)) ≈ᵣ
        realSub (ccRealMax b m) (ccRealMax a m) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun r => match r with | 0 => (ccRealMax b m).seq n | _ => (ccRealMax a m).seq n)
          (.add (cmoPVar 0) (.neg (cmoPVar 1))) (.sub (cmoPVar 0) (cmoPVar 1)) rfl)
    have hR : realAdd (realAdd (ccRealMax a m) (realAbs (realSub b a))) (realNeg (ccRealMax a m)) ≈ᵣ
        realAbs (realSub b a) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun r => match r with | 0 => (ccRealMax a m).seq n | _ => (realAbs (realSub b a)).seq n)
          (.add (.add (cmoPVar 0) (cmoPVar 1)) (.neg (cmoPVar 0))) (cmoPVar 1) rfl)
    exact realLe_congr hL hR hSub
  exact cmo_realAbs_sub_le_of_bounds (h1 x y)
    (realLe_congr (realEquiv_refl _) (_root_.AxiomaticCircuits.realAbs_sub_comm x y) (h1 y x))

private theorem cmo_realMin_abs_sub_le (x y m : CauchyReal) :
    realAbs (realSub (ccRealMin y m) (ccRealMin x m)) ≤ᵣ realAbs (realSub y x) := by
  have hDiff : realSub (ccRealMin y m) (ccRealMin x m) ≈ᵣ
      realSub (ccRealMax (realNeg x) (realNeg m)) (ccRealMax (realNeg y) (realNeg m)) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with
        | 0 => (ccRealMax (realNeg y) (realNeg m)).seq n
        | _ => (ccRealMax (realNeg x) (realNeg m)).seq n)
        (.sub (.neg (cmoPVar 0)) (.neg (cmoPVar 1))) (.sub (cmoPVar 1) (cmoPVar 0)) rfl)
  have hArg : realSub (realNeg x) (realNeg y) ≈ᵣ realSub y x :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with | 0 => x.seq n | _ => y.seq n)
        (.sub (.neg (cmoPVar 0)) (.neg (cmoPVar 1))) (.sub (cmoPVar 1) (cmoPVar 0)) rfl)
  exact realLe_congr (realAbs_congr (realEquiv_symm hDiff)) (realAbs_congr hArg)
    (cmo_realMax_abs_sub_le (realNeg y) (realNeg x) (realNeg m))

/-- Constructive approximate dichotomy on `CauchyReal` (zero axioms, zero classical trichotomy):
    for any `x, y : CauchyReal` and `k : Nat`, either `x ≤ᵣ y + (k+1)⁻¹` or `y ≤ᵣ x + (k+1)⁻¹`. -/
private theorem cmo_real_le_or_le_invSucc (x y : CauchyReal) (k : Nat) :
    x ≤ᵣ realAdd y (realOfRat (invSucc k)) ∨ y ≤ᵣ realAdd x (realOfRat (invSucc k)) := by
  let N := natMax (x.mod (2 * k + 1)) (y.mod (2 * k + 1))
  have hNx : x.mod (2 * k + 1) ≤ N := le_natMax_left _ _
  have hNy : y.mod (2 * k + 1) ≤ N := le_natMax_right _ _
  have hStep : ∀ (a b : CauchyReal),
      a.mod (2 * k + 1) ≤ N → b.mod (2 * k + 1) ≤ N →
      a.seq N ≤ b.seq N →
      a ≤ᵣ realAdd b (realOfRat (invSucc k)) := by
    intro a b hNa hNb hab j
    refine ⟨N, fun n hn => ?_⟩
    have ha := (ratAbs_le_iff.mp (a.cauchy (2 * k + 1) n N (Nat.le_trans hNa hn) hNa)).2
    have hb := (ratAbs_le_iff.mp (b.cauchy (2 * k + 1) N n hNb (Nat.le_trans hNb hn))).2
    have ha1 := ord_add_le_add_right ha (a.seq N)
    change (a.seq n - a.seq N) + a.seq N ≤ invSucc (2 * k + 1) + a.seq N at ha1
    have ha_lhs : (a.seq n - a.seq N) + a.seq N = a.seq n := by
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    rw [ha_lhs] at ha1
    have hb1 := ord_add_le_add_right hb (b.seq n)
    change (b.seq N - b.seq n) + b.seq n ≤ invSucc (2 * k + 1) + b.seq n at hb1
    have hb_lhs : (b.seq N - b.seq n) + b.seq n = b.seq N := by
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    rw [hb_lhs] at hb1
    have hChain1 : a.seq n ≤ invSucc (2 * k + 1) + b.seq N :=
      _root_.AxiomaticCircuits.cdi_rat_le_trans ha1 (by
        have h := ord_add_le_add_right hab (invSucc (2 * k + 1))
        rwa [add_comm (a.seq N), add_comm (b.seq N)] at h)
    have hChain2 : a.seq n ≤ invSucc (2 * k + 1) + (invSucc (2 * k + 1) + b.seq n) :=
      _root_.AxiomaticCircuits.cdi_rat_le_trans hChain1 (by
        have h := ord_add_le_add_right hb1 (invSucc (2 * k + 1))
        rwa [add_comm (b.seq N), add_comm (invSucc (2 * k + 1) + b.seq n)] at h)
    have hRhsEq : invSucc (2 * k + 1) + (invSucc (2 * k + 1) + b.seq n) = b.seq n + invSucc k := by
      rw [← add_assoc, invSucc_add_invSucc_eq k, add_comm]
    rw [hRhsEq] at hChain2
    have hAddJ : b.seq n + invSucc k ≤ (b.seq n + invSucc k) + invSucc j := by
      have h := ord_add_le_add_right (invSucc_nonneg j) (b.seq n + invSucc k)
      change 0 + (b.seq n + invSucc k) ≤ invSucc j + (b.seq n + invSucc k) at h
      rwa [zero_add, add_comm (invSucc j)] at h
    exact _root_.AxiomaticCircuits.cdi_rat_le_trans hChain2 hAddJ
  cases OrderedField.lt_trichotomy (x.seq N) (y.seq N) with
  | inl hlt => exact Or.inl (hStep x y hNx hNy (le_of_lt hlt))
  | inr h =>
    cases h with
    | inl heq => exact Or.inl (hStep x y hNx hNy (by rw [heq]; exact le_refl _))
    | inr hgt => exact Or.inr (hStep y x hNy hNx (le_of_lt hgt))

private theorem cmo_realEquiv_of_abs_le_all {x y : CauchyReal}
    (h : ∀ k : Nat, realAbs (realSub x y) ≤ᵣ realOfRat (invSucc k)) :
    x ≈ᵣ y := by
  have hLe0 : realAbs (realSub x y) ≤ᵣ realZero := by
    intro j
    obtain ⟨N, hN⟩ := h (2 * j + 1) (2 * j + 1)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    change (realAbs (realSub x y)).seq n ≤ invSucc (2 * j + 1) + invSucc (2 * j + 1) at h1
    rw [invSucc_add_invSucc_eq j] at h1
    change (realAbs (realSub x y)).seq n ≤ 0 + invSucc j
    rwa [zero_add]
  exact _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv (realEquiv_of_realAbs_le_zero hLe0)

private theorem cmo_sub_le_self_of_nonneg (t d : CauchyReal) (hd : realZero ≤ᵣ d) :
    realSub t d ≤ᵣ t := by
  have h := realAdd_le_add (realLe_refl (realSub t d)) hd
  have hL : realAdd (realSub t d) realZero ≈ᵣ realSub t d := realAdd_zero _
  have hR : realAdd (realSub t d) d ≈ᵣ t :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with | 0 => t.seq n | _ => d.seq n)
        (.add (.sub (cmoPVar 0) (cmoPVar 1)) (cmoPVar 1)) (cmoPVar 0) rfl)
  exact realLe_congr hL hR h

private theorem cmo_sub_le_of_le_add {a b d : CauchyReal} (h : a ≤ᵣ realAdd b d) :
    realSub a b ≤ᵣ d := by
  have h1 := realAdd_le_add h (realLe_refl (realNeg b))
  have hL : realAdd a (realNeg b) ≈ᵣ realSub a b :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with | 0 => a.seq n | _ => b.seq n)
        (.add (cmoPVar 0) (.neg (cmoPVar 1))) (.sub (cmoPVar 0) (cmoPVar 1)) rfl)
  have hR : realAdd (realAdd b d) (realNeg b) ≈ᵣ d :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with | 0 => b.seq n | _ => d.seq n)
        (.add (.add (cmoPVar 0) (cmoPVar 1)) (.neg (cmoPVar 0))) (cmoPVar 1) rfl)
  exact realLe_congr hL hR h1

private theorem cmo_sub_le_of_sub_le {a b d : CauchyReal} (h : realSub a d ≤ᵣ b) :
    realSub a b ≤ᵣ d := by
  have h1 := realAdd_le_add h (realLe_refl (realSub d b))
  have hL : realAdd (realSub a d) (realSub d b) ≈ᵣ realSub a b :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with | 0 => a.seq n | 1 => b.seq n | _ => d.seq n)
        (.add (.sub (cmoPVar 0) (cmoPVar 2)) (.sub (cmoPVar 2) (cmoPVar 1)))
        (.sub (cmoPVar 0) (cmoPVar 1)) rfl)
  have hR : realAdd b (realSub d b) ≈ᵣ d :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with | 0 => b.seq n | _ => d.seq n)
        (.add (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 0))) (cmoPVar 1) rfl)
  exact realLe_congr hL hR h1

/-- Trichotomy-free constructive seam gluing of two real functions at `m`:
    `g(t) := fL(min(t, m)) + fR(max(t, m)) - fR(m)`. -/
def cmoGlueFn (fL fR : CauchyReal → CauchyReal) (m t : CauchyReal) : CauchyReal :=
  realSub (realAdd (fL (ccRealMin t m)) (fR (ccRealMax t m))) (fR m)

private theorem cmoGlueFn_uc {fL fR : CauchyReal → CauchyReal} {a m b : CauchyReal}
    {ωL ωR : Nat → Nat} (ham : a ≤ᵣ m) (hmb : m ≤ᵣ b)
    (hfL : UniformlyContinuousOn fL a m ωL) (hfR : UniformlyContinuousOn fR m b ωR) :
    UniformlyContinuousOn (cmoGlueFn fL fR m) a b
      (fun k => natMax (ωL (2 * k + 1)) (ωR (2 * k + 1))) := by
  intro k x y hax hxb hay hyb hxy
  have hxL_a : a ≤ᵣ ccRealMin x m := cc_le_realMin hax ham
  have hxL_m : ccRealMin x m ≤ᵣ m := cc_realMin_le_right x m
  have hyL_a : a ≤ᵣ ccRealMin y m := cc_le_realMin hay ham
  have hyL_m : ccRealMin y m ≤ᵣ m := cc_realMin_le_right y m
  have hxR_m : m ≤ᵣ ccRealMax x m := _root_.AxiomaticCircuits.shared_3_cc_le_realMax_right x m
  have hxR_b : ccRealMax x m ≤ᵣ b := _root_.AxiomaticCircuits.shared_926_cc_realMax_le hxb hmb
  have hyR_m : m ≤ᵣ ccRealMax y m := _root_.AxiomaticCircuits.shared_3_cc_le_realMax_right y m
  have hyR_b : ccRealMax y m ≤ᵣ b := _root_.AxiomaticCircuits.shared_926_cc_realMax_le hyb hmb
  have hxyL : realAbs (realSub (ccRealMin y m) (ccRealMin x m)) ≤ᵣ
      realOfRat (invSucc (ωL (2 * k + 1))) :=
    realLe_trans (cmo_realMin_abs_sub_le x y m)
      (realLe_trans hxy ((realOfRat_le_iff _ _).mpr (invSucc_le_invSucc (le_natMax_left _ _))))
  have hxyR : realAbs (realSub (ccRealMax y m) (ccRealMax x m)) ≤ᵣ
      realOfRat (invSucc (ωR (2 * k + 1))) :=
    realLe_trans (cmo_realMax_abs_sub_le x y m)
      (realLe_trans hxy ((realOfRat_le_iff _ _).mpr (invSucc_le_invSucc (le_natMax_right _ _))))
  have hdL := hfL (2 * k + 1) (ccRealMin x m) (ccRealMin y m) hxL_a hxL_m hyL_a hyL_m hxyL
  have hdR := hfR (2 * k + 1) (ccRealMax x m) (ccRealMax y m) hxR_m hxR_b hyR_m hyR_b hxyR
  have hSplit : realSub (cmoGlueFn fL fR m y) (cmoGlueFn fL fR m x) ≈ᵣ
      realAdd (realSub (fL (ccRealMin y m)) (fL (ccRealMin x m)))
              (realSub (fR (ccRealMax y m)) (fR (ccRealMax x m))) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with
        | 0 => (fL (ccRealMin y m)).seq n
        | 1 => (fR (ccRealMax y m)).seq n
        | 2 => (fR m).seq n
        | 3 => (fL (ccRealMin x m)).seq n
        | _ => (fR (ccRealMax x m)).seq n)
        (.sub (.sub (.add (cmoPVar 0) (cmoPVar 1)) (cmoPVar 2))
              (.sub (.add (cmoPVar 3) (cmoPVar 4)) (cmoPVar 2)))
        (.add (.sub (cmoPVar 0) (cmoPVar 3)) (.sub (cmoPVar 1) (cmoPVar 4))) rfl)
  have hSumEq : realAdd (realOfRat (invSucc (2 * k + 1))) (realOfRat (invSucc (2 * k + 1))) ≈ᵣ
      realOfRat (invSucc k) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => invSucc_add_invSucc_eq k)
  exact realLe_congr (realAbs_congr (realEquiv_symm hSplit)) hSumEq
    (realLe_trans (realAbs_add_le _ _) (realAdd_le_add hdL hdR))

private theorem cmoGlueFn_eq_left {fL fR : CauchyReal → CauchyReal} {a m b t : CauchyReal}
    {ωL ωR : Nat → Nat} (ham : a ≤ᵣ m) (hmb : m ≤ᵣ b)
    (hfL : UniformlyContinuousOn fL a m ωL) (hfR : UniformlyContinuousOn fR m b ωR)
    (hat : a ≤ᵣ t) (htm : t ≤ᵣ m) :
    cmoGlueFn fL fR m t ≈ᵣ fL t := by
  have hMin : ccRealMin t m ≈ᵣ t :=
    realLe_antisymm (cc_realMin_le_left t m) (cc_le_realMin (realLe_refl t) htm)
  have hMax : ccRealMax t m ≈ᵣ m := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right htm
  have hfL_eq : fL (ccRealMin t m) ≈ᵣ fL t :=
    uniformlyContinuousOn_eval_congr hfL (cc_le_realMin hat ham) (cc_realMin_le_right t m) hat htm hMin
  have hfR_eq : fR (ccRealMax t m) ≈ᵣ fR m :=
    uniformlyContinuousOn_eval_congr hfR
      (_root_.AxiomaticCircuits.shared_3_cc_le_realMax_right t m)
      (_root_.AxiomaticCircuits.shared_926_cc_realMax_le (realLe_trans htm hmb) hmb)
      (realLe_refl m) hmb hMax
  exact realEquiv_trans
    (realSub_congr (realAdd_congr hfL_eq hfR_eq) (realEquiv_refl (fR m)))
    (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with | 0 => (fL t).seq n | _ => (fR m).seq n)
        (.sub (.add (cmoPVar 0) (cmoPVar 1)) (cmoPVar 1)) (cmoPVar 0) rfl))

private theorem cmoGlueFn_eq_right {fL fR : CauchyReal → CauchyReal} {a m b t : CauchyReal}
    {ωL ωR : Nat → Nat} (ham : a ≤ᵣ m) (hmb : m ≤ᵣ b)
    (hfL : UniformlyContinuousOn fL a m ωL) (hfR : UniformlyContinuousOn fR m b ωR)
    (hMatch : fL m ≈ᵣ fR m)
    (hmt : m ≤ᵣ t) (htb : t ≤ᵣ b) :
    cmoGlueFn fL fR m t ≈ᵣ fR t := by
  have hMin : ccRealMin t m ≈ᵣ m :=
    realLe_antisymm (cc_realMin_le_right t m) (cc_le_realMin hmt (realLe_refl m))
  have hMax : ccRealMax t m ≈ᵣ t :=
    realLe_antisymm
      (_root_.AxiomaticCircuits.shared_926_cc_realMax_le (realLe_refl t) hmt)
      (cc_le_realMax_left t m)
  have hfL_eq : fL (ccRealMin t m) ≈ᵣ fR m :=
    realEquiv_trans
      (uniformlyContinuousOn_eval_congr hfL (cc_le_realMin (realLe_trans ham hmt) ham)
        (cc_realMin_le_right t m) ham (realLe_refl m) hMin)
      hMatch
  have hfR_eq : fR (ccRealMax t m) ≈ᵣ fR t :=
    uniformlyContinuousOn_eval_congr hfR
      (_root_.AxiomaticCircuits.shared_3_cc_le_realMax_right t m)
      (_root_.AxiomaticCircuits.shared_926_cc_realMax_le htb hmb)
      hmt htb hMax
  exact realEquiv_trans
    (realSub_congr (realAdd_congr hfL_eq hfR_eq) (realEquiv_refl (fR m)))
    (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with | 0 => (fR m).seq n | _ => (fR t).seq n)
        (.sub (.add (cmoPVar 0) (cmoPVar 1)) (cmoPVar 0)) (cmoPVar 1) rfl))

/-- **Master Trichotomy-Free Seam Equality Principle**: if two uniformly continuous functions
    `F, G` on `[a, b]` agree on `[a, m]` and agree on `[m, b]`, they agree identically on `[a, b]`. -/
private theorem cmo_uc_eq_of_pieces {F G : CauchyReal → CauchyReal} {a m b : CauchyReal}
    {ωF ωG : Nat → Nat} (ham : a ≤ᵣ m) (hmb : m ≤ᵣ b)
    (hF : UniformlyContinuousOn F a b ωF) (hG : UniformlyContinuousOn G a b ωG)
    (hL : ∀ t : CauchyReal, a ≤ᵣ t → t ≤ᵣ m → F t ≈ᵣ G t)
    (hR : ∀ t : CauchyReal, m ≤ᵣ t → t ≤ᵣ b → F t ≈ᵣ G t) :
    ∀ t : CauchyReal, a ≤ᵣ t → t ≤ᵣ b → F t ≈ᵣ G t := by
  intro t hat htb
  refine cmo_realEquiv_of_abs_le_all (fun k => ?_)
  let r := natMax (ωF (2 * k + 1)) (ωG (2 * k + 1))
  let eps := realOfRat (invSucc r)
  have hStepFromAnchor : ∀ (u : CauchyReal),
      a ≤ᵣ u → u ≤ᵣ b → F u ≈ᵣ G u →
      realAbs (realSub t u) ≤ᵣ eps →
      realAbs (realSub (F t) (G t)) ≤ᵣ realOfRat (invSucc k) := by
    intro u hau hub hFG htu
    have htuF : realAbs (realSub t u) ≤ᵣ realOfRat (invSucc (ωF (2 * k + 1))) :=
      realLe_trans htu ((realOfRat_le_iff _ _).mpr (invSucc_le_invSucc (le_natMax_left _ _)))
    have htuG : realAbs (realSub t u) ≤ᵣ realOfRat (invSucc (ωG (2 * k + 1))) :=
      realLe_trans htu ((realOfRat_le_iff _ _).mpr (invSucc_le_invSucc (le_natMax_right _ _)))
    have hdF := hF (2 * k + 1) u t hau hub hat htb htuF
    have hdG := hG (2 * k + 1) u t hau hub hat htb htuG
    have hMid0 : realSub (F u) (G u) ≈ᵣ realZero :=
      _root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv hFG
    have hTri : realSub (F t) (G t) ≈ᵣ
        realAdd (realSub (F t) (F u)) (realAdd (realSub (F u) (G u)) (realSub (G u) (G t))) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun idx => match idx with
          | 0 => (F t).seq n | 1 => (F u).seq n | 2 => (G u).seq n | _ => (G t).seq n)
          (.sub (cmoPVar 0) (cmoPVar 3))
          (.add (.sub (cmoPVar 0) (cmoPVar 1)) (.add (.sub (cmoPVar 1) (cmoPVar 2)) (.sub (cmoPVar 2) (cmoPVar 3)))) rfl)
    have hTri2 : realSub (F t) (G t) ≈ᵣ realAdd (realSub (F t) (F u)) (realSub (G u) (G t)) :=
      realEquiv_trans hTri
        (realAdd_congr (realEquiv_refl _)
          (realEquiv_trans (realAdd_congr hMid0 (realEquiv_refl _)) (realZero_add _)))
    have hSumEq : realAdd (realOfRat (invSucc (2 * k + 1))) (realOfRat (invSucc (2 * k + 1))) ≈ᵣ
        realOfRat (invSucc k) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => invSucc_add_invSucc_eq k)
    exact realLe_congr (realAbs_congr (realEquiv_symm hTri2)) hSumEq
      (realLe_trans (realAbs_add_le _ _)
        (realAdd_le_add hdF (realLe_congr (_root_.AxiomaticCircuits.realAbs_sub_comm (G t) (G u)) (realEquiv_refl _) hdG)))
  cases cmo_real_le_or_le_invSucc t m r with
  | inl htm_eps =>
      let tL := ccRealMin t m
      have htL_a : a ≤ᵣ tL := cc_le_realMin hat ham
      have htL_m : tL ≤ᵣ m := cc_realMin_le_right t m
      have htL_t : tL ≤ᵣ t := cc_realMin_le_left t m
      have hMinGe : realSub t eps ≤ᵣ tL :=
        cc_le_realMin (cmo_sub_le_self_of_nonneg t eps (realOfRat_invSucc_nonneg r))
          (cmo_sub_le_of_le_add (realLe_congr (realEquiv_refl t) (realAdd_comm m eps) htm_eps))
      have hSubLe : realSub t tL ≤ᵣ eps := cmo_sub_le_of_sub_le hMinGe
      have hDist : realAbs (realSub t tL) ≤ᵣ eps :=
        realLe_congr (realEquiv_symm (realAbs_of_nonneg (realSub_nonneg_of_realLe htL_t)))
          (realEquiv_refl eps) hSubLe
      exact hStepFromAnchor tL htL_a (realLe_trans htL_m hmb) (hL tL htL_a htL_m) hDist
  | inr hmt_eps =>
      let tR := ccRealMax t m
      have htR_m : m ≤ᵣ tR := _root_.AxiomaticCircuits.shared_3_cc_le_realMax_right t m
      have htR_b : tR ≤ᵣ b := _root_.AxiomaticCircuits.shared_926_cc_realMax_le htb hmb
      have ht_tR : t ≤ᵣ tR := cc_le_realMax_left t m
      have htR_le : tR ≤ᵣ realAdd t eps :=
        _root_.AxiomaticCircuits.shared_926_cc_realMax_le
          (realLe_congr (realAdd_zero t) (realEquiv_refl _)
            (realAdd_le_add (realLe_refl t) (realOfRat_invSucc_nonneg r)))
          hmt_eps
      have hSubLe : realSub tR t ≤ᵣ eps := cmo_sub_le_of_le_add htR_le
      have hDist : realAbs (realSub t tR) ≤ᵣ eps :=
        realLe_congr
          (realEquiv_trans (realEquiv_symm (realAbs_of_nonneg (realSub_nonneg_of_realLe ht_tR)))
            (_root_.AxiomaticCircuits.realAbs_sub_comm tR t))
          (realEquiv_refl eps) hSubLe
      exact hStepFromAnchor tR (realLe_trans ham htR_m) htR_b (hR tR htR_m htR_b) hDist

private theorem cmo_hasUniformDeriv_add_const_indef {g : CauchyReal → CauchyReal}
    {a b c : CauchyReal} {ω : Nat → Nat} (hab : a ≤ᵣ b)
    (hg : UniformlyContinuousOn g a b ω) :
    HasUniformDeriv (fun t => realAdd c (indefiniteIntegral g a b hab hg t)) g a b ω := by
  have hFtc := ftc_part1_constructive hab hg
  intro k x y hax hxb hay hyb hxy
  have hDiff :
      realSub (realAdd c (indefiniteIntegral g a b hab hg y))
              (realAdd c (indefiniteIntegral g a b hab hg x)) ≈ᵣ
      realSub (indefiniteIntegral g a b hab hg y)
              (indefiniteIntegral g a b hab hg x) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq
        (fun r => match r with
          | 0 => c.seq n
          | 1 => (indefiniteIntegral g a b hab hg y).seq n
          | _ => (indefiniteIntegral g a b hab hg x).seq n)
        (.sub (.add (cmoPVar 0) (cmoPVar 1)) (.add (cmoPVar 0) (cmoPVar 2)))
        (.sub (cmoPVar 1) (cmoPVar 2)) rfl)
  exact realLe_congr
    (realAbs_congr (realSub_congr (realEquiv_symm hDiff) (realEquiv_refl _)))
    (realEquiv_refl _)
    (hFtc k x y hax hxb hay hyb hxy)

/-- **Constructive Seam Gluing of Continuum MNA ODE Solutions**:
    Given solutions `(vL, dvL)` on `[a, m]` and `(vR, dvR)` on `[m, b]` with `vL i m ≈ᵣ vR i m`,
    the clamped-seam curve `cmoGlueFn (vL i) (vR i) m` is a certified `IsContinuumMnaSolutionAutoOn`
    on `[a, b]` with zero order trichotomy and zero axioms. -/
private theorem cmo_mnaPassiveCurrent_congr {V E : Nat}
    (net : ContinuumMnaNetwork V E) {lipF : CauchyReal}
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    {u w : Fin V → CauchyReal} (huw : ∀ j : Fin V, u j ≈ᵣ w j) (i : Fin V) :
    mnaPassiveCurrent net u i ≈ᵣ mnaPassiveCurrent net w i := by
  have hAbs0 : realAbs (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)) ≤ᵣ realZero :=
    realLe_congr (realEquiv_refl _) (realMul_zero_right lipF)
      (hLip.lipBound u w realZero (realLe_refl realZero)
        (fun j => realLe_of_equiv
          (realEquiv_trans
            (realAbs_congr (_root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv (huw j)))
            realAbs_zero)) i)
  exact _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv (realEquiv_of_realAbs_le_zero hAbs0)

private theorem cmo_glue_intId_node {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {a m b : CauchyReal} (ham : a ≤ᵣ m) (hmb : m ≤ᵣ b)
    {src : Fin V → CauchyReal → CauchyReal}
    {vL dvL vR dvR : Fin V → CauchyReal → CauchyReal}
    {ωvL ωvR : Nat → Nat} {ωdvL ωdvR : Fin V → Nat → Nat}
    (hSolL : IsContinuumMnaSolutionAutoOn net src vL dvL a m ωdvL)
    (hSolR : IsContinuumMnaSolutionAutoOn net src vR dvR m b ωdvR)
    (hvLUc : ∀ i : Fin V, UniformlyContinuousOn (vL i) a m ωvL)
    (hvRUc : ∀ i : Fin V, UniformlyContinuousOn (vR i) m b ωvR)
    (hdvLUc : ∀ i : Fin V, UniformlyContinuousOn (dvL i) a m (ωdvL i))
    (hdvRUc : ∀ i : Fin V, UniformlyContinuousOn (dvR i) m b (ωdvR i))
    (hMatchV : ∀ i : Fin V, vL i m ≈ᵣ vR i m)
    (hMatchDv : ∀ i : Fin V, dvL i m ≈ᵣ dvR i m)
    (i : Fin V) :
    let hab : a ≤ᵣ b := realLe_trans ham hmb
    let vG : CauchyReal → CauchyReal := cmoGlueFn (vL i) (vR i) m
    let dvG : CauchyReal → CauchyReal := cmoGlueFn (dvL i) (dvR i) m
    let hdvGUc := cmoGlueFn_uc ham hmb (hdvLUc i) (hdvRUc i)
    ∀ t : CauchyReal, a ≤ᵣ t → t ≤ᵣ b →
      realAdd (vL i a) (indefiniteIntegral dvG a b hab hdvGUc t) ≈ᵣ vG t := by
  intro hab vG dvG hdvGUc
  let F : CauchyReal → CauchyReal :=
    fun t => realAdd (vL i a) (indefiniteIntegral dvG a b hab hdvGUc t)
  have hFUc :=
    hasUniformDeriv_uniformlyContinuousOn_of_bound
      (cmo_hasUniformDeriv_add_const_indef (c := vL i a) hab hdvGUc)
      (fun s hs0 hs1 => uniformlyContinuousOn_bounded hdvGUc hs0 hs1)
  have hvGUc := cmoGlueFn_uc ham hmb (hvLUc i) (hvRUc i)
  refine cmo_uc_eq_of_pieces ham hmb hFUc hvGUc ?_ ?_
  · intro t hat htm
    have hEq1 := indefiniteIntegral_eq_constructiveIntegral hab hdvGUc hat (realLe_trans htm hmb)
    have hSubDvL := uniformlyContinuousOn_subinterval (realLe_refl a) htm (hdvLUc i)
    have hCongrInt := constructiveIntegral_congr hat
      (uniformlyContinuousOn_subinterval (realLe_refl a) (realLe_trans htm hmb) hdvGUc)
      hSubDvL
      (fun s hsa hst => cmoGlueFn_eq_left ham hmb (hdvLUc i) (hdvRUc i) hsa (realLe_trans hst htm))
    have hFtcL := ftc_constructive hat (hasUniformDeriv_subinterval (realLe_refl a) htm (hSolL.hasDeriv i)) hSubDvL
    have hFVal : F t ≈ᵣ vL i t :=
      realEquiv_trans
        (realAdd_congr (realEquiv_refl (vL i a)) (realEquiv_trans hEq1 (realEquiv_trans hCongrInt hFtcL)))
        (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun r => match r with | 0 => (vL i a).seq n | _ => (vL i t).seq n)
            (.add (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 0))) (cmoPVar 1) rfl))
    exact realEquiv_trans hFVal (realEquiv_symm (cmoGlueFn_eq_left ham hmb (hvLUc i) (hvRUc i) hat htm))
  · intro t hmt htb
    have hat : a ≤ᵣ t := realLe_trans ham hmt
    have hEq1 := indefiniteIntegral_eq_constructiveIntegral hab hdvGUc hat htb
    have hSubG := uniformlyContinuousOn_subinterval (realLe_refl a) htb hdvGUc
    have hChas := constructiveIntegral_chasles ham hmt hSubG
    have hIntL : constructiveIntegral dvG a m ham
        (uniformlyContinuousOn_subinterval (realLe_refl a) hmt hSubG) ≈ᵣ
        realSub (vL i m) (vL i a) :=
      realEquiv_trans
        (constructiveIntegral_congr ham
          (uniformlyContinuousOn_subinterval (realLe_refl a) hmt hSubG) (hdvLUc i)
          (fun s hsa hsm => cmoGlueFn_eq_left ham hmb (hdvLUc i) (hdvRUc i) hsa hsm))
        (ftc_constructive ham (hSolL.hasDeriv i) (hdvLUc i))
    have hSubDvR := uniformlyContinuousOn_subinterval (realLe_refl m) htb (hdvRUc i)
    have hIntR : constructiveIntegral dvG m t hmt
        (uniformlyContinuousOn_subinterval ham (realLe_refl t) hSubG) ≈ᵣ
        realSub (vR i t) (vR i m) :=
      realEquiv_trans
        (constructiveIntegral_congr hmt
          (uniformlyContinuousOn_subinterval ham (realLe_refl t) hSubG) hSubDvR
          (fun s hsm hst => cmoGlueFn_eq_right ham hmb (hdvLUc i) (hdvRUc i) (hMatchDv i) hsm (realLe_trans hst htb)))
        (ftc_constructive hmt (hasUniformDeriv_subinterval (realLe_refl m) htb (hSolR.hasDeriv i)) hSubDvR)
    have hTot : indefiniteIntegral dvG a b hab hdvGUc t ≈ᵣ
        realAdd (realSub (vL i m) (vL i a)) (realSub (vR i t) (vR i m)) :=
      realEquiv_trans hEq1 (realEquiv_trans (realEquiv_symm hChas) (realAdd_congr hIntL hIntR))
    have hTot2 : realAdd (vL i a) (indefiniteIntegral dvG a b hab hdvGUc t) ≈ᵣ vR i t :=
      realEquiv_trans
        (realAdd_congr (realEquiv_refl (vL i a))
          (realEquiv_trans hTot (realAdd_congr (realSub_congr (hMatchV i) (realEquiv_refl _)) (realEquiv_refl _))))
        (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun r => match r with
            | 0 => (vL i a).seq n | 1 => (vR i m).seq n | _ => (vR i t).seq n)
            (.add (cmoPVar 0) (.add (.sub (cmoPVar 1) (cmoPVar 0)) (.sub (cmoPVar 2) (cmoPVar 1))))
            (cmoPVar 2) rfl))
    exact realEquiv_trans hTot2
      (realEquiv_symm (cmoGlueFn_eq_right ham hmb (hvLUc i) (hvRUc i) (hMatchV i) hmt htb))

private theorem cmo_glue_kcl_node {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {lipF a m b : CauchyReal} (ham : a ≤ᵣ m) (hmb : m ≤ᵣ b)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    {src : Fin V → CauchyReal → CauchyReal}
    {ωSrc : Fin V → Nat → Nat}
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) a b (ωSrc j))
    {vL dvL vR dvR : Fin V → CauchyReal → CauchyReal}
    {ωvL ωvR : Nat → Nat} {ωdvL ωdvR : Fin V → Nat → Nat}
    (hSolL : IsContinuumMnaSolutionAutoOn net src vL dvL a m ωdvL)
    (hSolR : IsContinuumMnaSolutionAutoOn net src vR dvR m b ωdvR)
    (hvLUc : ∀ i : Fin V, UniformlyContinuousOn (vL i) a m ωvL)
    (hvRUc : ∀ i : Fin V, UniformlyContinuousOn (vR i) m b ωvR)
    (hdvLUc : ∀ i : Fin V, UniformlyContinuousOn (dvL i) a m (ωdvL i))
    (hdvRUc : ∀ i : Fin V, UniformlyContinuousOn (dvR i) m b (ωdvR i))
    (hMatchV : ∀ i : Fin V, vL i m ≈ᵣ vR i m)
    (hMatchDv : ∀ i : Fin V, dvL i m ≈ᵣ dvR i m)
    (i : Fin V) :
    ∀ t : CauchyReal, a ≤ᵣ t → t ≤ᵣ b →
      realMul (net.cap i) (cmoGlueFn (dvL i) (dvR i) m t) ≈ᵣ
        realSub (src i t) (mnaPassiveCurrent net (fun j => cmoGlueFn (vL j) (vR j) m t) i) := by
  have hvGUc : ∀ j : Fin V, UniformlyContinuousOn (cmoGlueFn (vL j) (vR j) m) a b
      (fun k => natMax (ωvL (2 * k + 1)) (ωvR (2 * k + 1))) :=
    fun j => cmoGlueFn_uc ham hmb (hvLUc j) (hvRUc j)
  have hdvGUc := cmoGlueFn_uc ham hmb (hdvLUc i) (hdvRUc i)
  have hLhsUc := cmo_uc_const_mul (c := net.cap i) hdvGUc
  have hRhsUc := uniformlyContinuousOn_sub (hSrc i) (cmo_mnaPassiveCurrent_uc net hLip hvGUc i)
  refine cmo_uc_eq_of_pieces ham hmb hLhsUc hRhsUc ?_ ?_
  · intro t hat htm
    have hDvEq := cmoGlueFn_eq_left ham hmb (hdvLUc i) (hdvRUc i) hat htm
    have hVEq : ∀ j : Fin V, cmoGlueFn (vL j) (vR j) m t ≈ᵣ vL j t :=
      fun j => cmoGlueFn_eq_left ham hmb (hvLUc j) (hvRUc j) hat htm
    exact realEquiv_trans (realMul_congr (realEquiv_refl _) hDvEq)
      (realEquiv_trans (hSolL.kclOde i t hat htm)
        (realSub_congr (realEquiv_refl _) (realEquiv_symm (cmo_mnaPassiveCurrent_congr net hLip hVEq i))))
  · intro t hmt htb
    have hDvEq := cmoGlueFn_eq_right ham hmb (hdvLUc i) (hdvRUc i) (hMatchDv i) hmt htb
    have hVEq : ∀ j : Fin V, cmoGlueFn (vL j) (vR j) m t ≈ᵣ vR j t :=
      fun j => cmoGlueFn_eq_right ham hmb (hvLUc j) (hvRUc j) (hMatchV j) hmt htb
    exact realEquiv_trans (realMul_congr (realEquiv_refl _) hDvEq)
      (realEquiv_trans (hSolR.kclOde i t hmt htb)
        (realSub_congr (realEquiv_refl _) (realEquiv_symm (cmo_mnaPassiveCurrent_congr net hLip hVEq i))))

private theorem cmo_glue_continuumMna_solution {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF a m b : CauchyReal}
    (ham : a ≤ᵣ m) (hmb : m ≤ᵣ b)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    {src : Fin V → CauchyReal → CauchyReal}
    {ωSrc : Fin V → Nat → Nat}
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) a b (ωSrc j))
    {vL dvL vR dvR : Fin V → CauchyReal → CauchyReal}
    {ωvL ωvR : Nat → Nat} {ωdvL ωdvR : Fin V → Nat → Nat}
    (hSolL : IsContinuumMnaSolutionAutoOn net src vL dvL a m ωdvL)
    (hSolR : IsContinuumMnaSolutionAutoOn net src vR dvR m b ωdvR)
    (hvLUc : ∀ i : Fin V, UniformlyContinuousOn (vL i) a m ωvL)
    (hvRUc : ∀ i : Fin V, UniformlyContinuousOn (vR i) m b ωvR)
    (hdvLUc : ∀ i : Fin V, UniformlyContinuousOn (dvL i) a m (ωdvL i))
    (hdvRUc : ∀ i : Fin V, UniformlyContinuousOn (dvR i) m b (ωdvR i))
    (hMatchV : ∀ i : Fin V, vL i m ≈ᵣ vR i m) :
    let vG : Fin V → CauchyReal → CauchyReal := fun i => cmoGlueFn (vL i) (vR i) m
    let dvG : Fin V → CauchyReal → CauchyReal := fun i => cmoGlueFn (dvL i) (dvR i) m
    let ωvG : Nat → Nat := fun k => natMax (ωvL (2 * k + 1)) (ωvR (2 * k + 1))
    let ωdvG : Fin V → Nat → Nat := fun i k => natMax (ωdvL i (2 * k + 1)) (ωdvR i (2 * k + 1))
    IsContinuumMnaSolutionAutoOn net src vG dvG a b ωdvG ∧
    (∀ i : Fin V, UniformlyContinuousOn (vG i) a b ωvG) ∧
    (∀ i : Fin V, UniformlyContinuousOn (dvG i) a b (ωdvG i)) ∧
    (∀ i : Fin V, vG i a ≈ᵣ vL i a) ∧
    (∀ i : Fin V, vG i b ≈ᵣ vR i b) := by
  intro vG dvG ωvG ωdvG
  have hab : a ≤ᵣ b := realLe_trans ham hmb
  have hvGUc : ∀ i : Fin V, UniformlyContinuousOn (vG i) a b ωvG :=
    fun i => cmoGlueFn_uc ham hmb (hvLUc i) (hvRUc i)
  have hdvGUc : ∀ i : Fin V, UniformlyContinuousOn (dvG i) a b (ωdvG i) :=
    fun i => cmoGlueFn_uc ham hmb (hdvLUc i) (hdvRUc i)
  have hMatchDv : ∀ i : Fin V, dvL i m ≈ᵣ dvR i m := by
    intro i
    have hKclL := hSolL.kclOde i m ham (realLe_refl m)
    have hKclR := hSolR.kclOde i m (realLe_refl m) hmb
    have hPassEq := cmo_mnaPassiveCurrent_congr net hLip hMatchV i
    have hProdEq : realMul (net.cap i) (dvL i m) ≈ᵣ realMul (net.cap i) (dvR i m) :=
      realEquiv_trans hKclL
        (realEquiv_trans (realSub_congr (realEquiv_refl (src i m)) hPassEq) (realEquiv_symm hKclR))
    let ci := cmoSafeCap net i
    let ciPos := cmoSafeCapPos net hCapPos i
    have hCapEq : net.cap i ≈ᵣ ci := realEquiv_symm (cmoSafeCap_eq_cap net i)
    have hMulInv := realMul_congr (realEquiv_refl (realInvPos ci ciPos))
      (realEquiv_trans (realMul_congr (realEquiv_symm hCapEq) (realEquiv_refl _))
        (realEquiv_trans hProdEq (realMul_congr hCapEq (realEquiv_refl _))))
    have hCancel : ∀ z : CauchyReal,
        realMul (realInvPos ci ciPos) (realMul ci z) ≈ᵣ z := fun z =>
      realEquiv_trans (realEquiv_symm (realMul_assoc (realInvPos ci ciPos) ci z))
        (realEquiv_trans
          (realMul_congr
            (realEquiv_trans (realMul_comm _ ci) (realMul_invPos_cancel ci ciPos))
            (realEquiv_refl z))
          (realOne_mul z))
    exact realEquiv_trans (realEquiv_symm (hCancel (dvL i m)))
      (realEquiv_trans hMulInv (hCancel (dvR i m)))
  have hSolG : IsContinuumMnaSolutionAutoOn net src vG dvG a b ωdvG :=
    { intervalOrd := hab
      hasDeriv := fun i =>
        hasUniformDeriv_congr
          (cmo_glue_intId_node net ham hmb hSolL hSolR hvLUc hvRUc hdvLUc hdvRUc hMatchV hMatchDv i)
          (fun _ _ _ => realEquiv_refl _)
          (cmo_hasUniformDeriv_add_const_indef (c := vL i a) hab (hdvGUc i))
      kclOde := fun i =>
        cmo_glue_kcl_node net ham hmb hLip hSrc hSolL hSolR hvLUc hvRUc hdvLUc hdvRUc hMatchV hMatchDv i }
  exact ⟨hSolG, hvGUc, hdvGUc,
    fun i => cmoGlueFn_eq_left ham hmb (hvLUc i) (hvRUc i) (realLe_refl a) ham,
    fun i => cmoGlueFn_eq_right ham hmb (hvLUc i) (hvRUc i) (hMatchV i) hmb (realLe_refl b)⟩

/-- Computable number of extra patches `K` (yielding `K + 1` equal subintervals) so every patch
    of width `(t1 - t0) / (K + 1)` satisfies the local Picard contraction condition
    `2 · δ · lipF ≤ᵣ net.capLower`. -/
def cmoGlobalPatchCount {V E : Nat} (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower) (lipF t0 t1 : CauchyReal) : Nat :=
  2 * realBound (realSub t1 t0) * realBound lipF * (hCapPos.idx + 1)

/-- Uniform grid time `t0 + j · ((t1 - t0) / (K + 1))` for multi-patch global Picard continuation. -/
def cmoGlobalPatchTime (t0 t1 : CauchyReal) (K j : Nat) : CauchyReal :=
  realAdd t0 (realMul (realOfNat j) (realMul (realOfRat (invSucc K)) (realSub t1 t0)))

private theorem cmoGlobalPatchTime_zero (t0 t1 : CauchyReal) (K : Nat) :
    cmoGlobalPatchTime t0 t1 K 0 ≈ᵣ t0 :=
  realEquiv_trans (realAdd_congr (realEquiv_refl t0) (realMul_zero_left _)) (realAdd_zero t0)

private theorem cmoGlobalPatchTime_end (t0 t1 : CauchyReal) (K : Nat) :
    cmoGlobalPatchTime t0 t1 K (K + 1) ≈ᵣ t1 := by
  have hOne : realMul (realOfNat (K + 1)) (realOfRat (invSucc K)) ≈ᵣ realOne :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
      change ratNatCast (K + 1) * invSucc K = 1
      rw [invSucc_eq_inv K]
      exact mul_inv_cancel (ratNatCast_ne_zero K))
  have hMul : realMul (realOfNat (K + 1)) (realMul (realOfRat (invSucc K)) (realSub t1 t0)) ≈ᵣ
      realSub t1 t0 :=
    realEquiv_trans
      (realEquiv_symm (realMul_assoc (realOfNat (K + 1)) (realOfRat (invSucc K)) (realSub t1 t0)))
      (realEquiv_trans (realMul_congr hOne (realEquiv_refl _)) (realOne_mul _))
  exact realEquiv_trans (realAdd_congr (realEquiv_refl t0) hMul)
    (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with | 0 => t0.seq n | _ => t1.seq n)
        (.add (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 0))) (cmoPVar 1) rfl))

private theorem cmoGlobalPatchTime_mono {t0 t1 : CauchyReal} (ht01 : t0 ≤ᵣ t1)
    (K : Nat) {j1 j2 : Nat} (hj : j1 ≤ j2) :
    cmoGlobalPatchTime t0 t1 K j1 ≤ᵣ cmoGlobalPatchTime t0 t1 K j2 := by
  have hSubNn : realZero ≤ᵣ realSub t1 t0 := realSub_nonneg_of_realLe ht01
  have hDeltaNn : realZero ≤ᵣ realMul (realOfRat (invSucc K)) (realSub t1 t0) :=
    realLe_congr (realMul_zero_left _) (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_right hSubNn (realOfRat_invSucc_nonneg K))
  exact realAdd_le_add (realLe_refl t0)
    (realMul_le_mul_of_nonneg_right hDeltaNn (cmo_realOfNat_le_mono hj))

private theorem cmoGlobalPatchTime_step_seq (t0 t1 : CauchyReal) (K j n : Nat) :
    (realSub (cmoGlobalPatchTime t0 t1 K (j + 1)) (cmoGlobalPatchTime t0 t1 K j)).seq n =
      (realMul (realOfRat (invSucc K)) (realSub t1 t0)).seq n := by
  change (t0.seq n + ratNatCast (j + 1) * (invSucc K * (t1.seq n - t0.seq n))) -
      (t0.seq n + ratNatCast j * (invSucc K * (t1.seq n - t0.seq n))) =
    invSucc K * (t1.seq n - t0.seq n)
  rw [ratNatCast_succ j]
  exact cmo_poly_seq_eq (fun r => match r with
    | 0 => t0.seq n | 1 => ratNatCast j | _ => invSucc K * (t1.seq n - t0.seq n))
    (.sub (.add (cmoPVar 0) (.mul (.add (cmoPVar 1) cmoPOne) (cmoPVar 2)))
          (.add (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 2))))
    (cmoPVar 2) rfl

private theorem cmoGlobalPatch_contraction {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF : CauchyReal} (t0 t1 : CauchyReal)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF) (j : Nat) :
    let K := cmoGlobalPatchCount net hCapPos lipF t0 t1
    realMul cmoTwo
      (realMul (realSub (cmoGlobalPatchTime t0 t1 K (j + 1)) (cmoGlobalPatchTime t0 t1 K j)) lipF) ≤ᵣ
      net.capLower := by
  intro K
  have hLipNn : realZero ≤ᵣ lipF := hLip.lipNonneg
  have hSubLe : realSub t1 t0 ≤ᵣ realOfNat (realBound (realSub t1 t0)) :=
    realLe_trans (cmo_self_le_abs _) (realAbs_le_realBound _)
  have hLipLe : lipF ≤ᵣ realOfNat (realBound lipF) :=
    realLe_trans (cmo_self_le_abs _) (realAbs_le_realBound _)
  have hCapFloor : realOfRat (invSucc hCapPos.idx) ≤ᵣ net.capLower := by
    intro k
    refine ⟨hCapPos.start, fun n hn => ?_⟩
    have h1 := hCapPos.bound n hn
    have h2 : net.capLower.seq n ≤ net.capLower.seq n + invSucc k := by
      have h := ord_add_le_add_right (invSucc_nonneg k) (net.capLower.seq n)
      change 0 + net.capLower.seq n ≤ invSucc k + net.capLower.seq n at h
      rwa [zero_add, add_comm (invSucc k)] at h
    exact _root_.AxiomaticCircuits.cdi_rat_le_trans h1 h2
  have hStepEq : realSub (cmoGlobalPatchTime t0 t1 K (j + 1)) (cmoGlobalPatchTime t0 t1 K j) ≈ᵣ
      realMul (realOfRat (invSucc K)) (realSub t1 t0) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (cmoGlobalPatchTime_step_seq t0 t1 K j)
  have hLhsEq : realMul cmoTwo
      (realMul (realSub (cmoGlobalPatchTime t0 t1 K (j + 1)) (cmoGlobalPatchTime t0 t1 K j)) lipF) ≈ᵣ
      realMul (realOfRat (invSucc K)) (realMul cmoTwo (realMul (realSub t1 t0) lipF)) :=
    realEquiv_trans
      (realMul_congr (realEquiv_refl cmoTwo) (realMul_congr hStepEq (realEquiv_refl lipF)))
      (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun r => match r with
          | 0 => cmoTwo.seq n | 1 => invSucc K | 2 => (realSub t1 t0).seq n | _ => lipF.seq n)
          (.mul (cmoPVar 0) (.mul (.mul (cmoPVar 1) (cmoPVar 2)) (cmoPVar 3)))
          (.mul (cmoPVar 1) (.mul (cmoPVar 0) (.mul (cmoPVar 2) (cmoPVar 3)))) rfl))
  have hTwoNn : realZero ≤ᵣ cmoTwo :=
    realLe_congr (realEquiv_refl _)
      (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
        change ratNatCast 2 = 1 + 1
        rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_zero, zero_add]))
      (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg 2)
  have hProdLe : realMul cmoTwo (realMul (realSub t1 t0) lipF) ≤ᵣ
      realOfNat (2 * realBound (realSub t1 t0) * realBound lipF) := by
    have h1 : realMul (realSub t1 t0) lipF ≤ᵣ
        realMul (realOfNat (realBound (realSub t1 t0))) (realOfNat (realBound lipF)) :=
      realLe_trans
        (realMul_le_mul_of_nonneg_right hLipNn hSubLe)
        (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _) hLipLe)
    have h2 : realMul cmoTwo (realMul (realSub t1 t0) lipF) ≤ᵣ
        realMul cmoTwo (realMul (realOfNat (realBound (realSub t1 t0))) (realOfNat (realBound lipF))) :=
      realMul_le_mul_of_nonneg_left hTwoNn h1
    have hNatEq : realMul cmoTwo (realMul (realOfNat (realBound (realSub t1 t0))) (realOfNat (realBound lipF))) ≈ᵣ
        realOfNat (2 * realBound (realSub t1 t0) * realBound lipF) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
        change (1 + 1) * (ratNatCast (realBound (realSub t1 t0)) * ratNatCast (realBound lipF)) =
          ratNatCast (2 * realBound (realSub t1 t0) * realBound lipF)
        have h2eq : (1 + 1 : FieldLeanRat) = ratNatCast 2 := by
          rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_zero, zero_add]
        rw [h2eq, ratNatCast_mul, ratNatCast_mul, mul_assoc])
    exact realLe_congr (realEquiv_refl _) hNatEq h2
  have hScaleLe : realMul (realOfRat (invSucc K)) (realOfNat (2 * realBound (realSub t1 t0) * realBound lipF)) ≤ᵣ
      realOfRat (invSucc hCapPos.idx) := by
    let M := 2 * realBound (realSub t1 t0) * realBound lipF
    have hProdRat : realMul (realOfRat (invSucc K)) (realOfNat M) ≈ᵣ
        realOfRat (invSucc K * ratNatCast M) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => rfl)
    refine realLe_congr (realEquiv_symm hProdRat) (realEquiv_refl _) ((realOfRat_le_iff _ _).mpr ?_)
    rw [invSucc_eq_inv K, invSucc_eq_inv hCapPos.idx]
    have hKInvPos : (0 : FieldLeanRat) < inv (ratNatCast (K + 1)) := inv_pos (ratNatCast_pos K)
    have hIdxInvPos : (0 : FieldLeanRat) < inv (ratNatCast (hCapPos.idx + 1)) := inv_pos (ratNatCast_pos hCapPos.idx)
    have hNatLe : M * (hCapPos.idx + 1) ≤ K + 1 := Nat.le_succ K
    have hRatLe : ratNatCast M * ratNatCast (hCapPos.idx + 1) ≤ ratNatCast (K + 1) := by
      rw [← ratNatCast_mul]
      exact ratNatCast_le_mono hNatLe
    have hStep1 := ord_mul_le_mul_of_nonneg_left hRatLe (le_of_lt hKInvPos)
    have hRhs1 : inv (ratNatCast (K + 1)) * ratNatCast (K + 1) = (1 : FieldLeanRat) := by
      rw [mul_comm, mul_inv_cancel (ratNatCast_ne_zero K)]
    rw [hRhs1] at hStep1
    have hStep2 := ord_mul_le_mul_of_nonneg_right hStep1 (le_of_lt hIdxInvPos)
    rw [mul_assoc, mul_assoc, mul_inv_cancel (ratNatCast_ne_zero hCapPos.idx),
        mul_one, one_mul] at hStep2
    exact hStep2
  exact realLe_trans
    (realLe_congr (realEquiv_symm hLhsEq) (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_left (realOfRat_invSucc_nonneg K) hProdLe))
    (realLe_trans hScaleLe hCapFloor)

/-- Recursive multi-patch Picard trajectory builder on `[t0, cmoGlobalPatchTime t0 t1 K (m + 1)]`,
    returning `(v, dv, ωv, ωdv)` explicitly in `Type` with zero choice and zero trichotomy. -/
private def cmoPicardPatchesCore {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal) :
    (m : Nat) → m ≤ cmoGlobalPatchCount net hCapPos lipF t0 t1 →
    (Fin V → CauchyReal → CauchyReal) ×
    (Fin V → CauchyReal → CauchyReal) ×
    (Nat → Nat) ×
    (Fin V → Nat → Nat)
  | 0, _ =>
      let K := cmoGlobalPatchCount net hCapPos lipF t0 t1
      let a := cmoGlobalPatchTime t0 t1 K 0
      let b := cmoGlobalPatchTime t0 t1 K 1
      have h0a : t0 ≤ᵣ a := realLe_of_equiv (realEquiv_symm (cmoGlobalPatchTime_zero t0 t1 K))
      have hb1 : b ≤ᵣ t1 :=
        realLe_trans (cmoGlobalPatchTime_mono ht01 K (Nat.succ_le_succ (Nat.zero_le K)))
          (realLe_of_equiv (cmoGlobalPatchTime_end t0 t1 K))
      have hab : a ≤ᵣ b := cmoGlobalPatchTime_mono ht01 K (Nat.le_succ 0)
      have hSrcSub : ∀ j : Fin V, UniformlyContinuousOn (src j) a b (ωSrc j) :=
        fun j => uniformlyContinuousOn_subinterval h0a hb1 (hSrc j)
      have hContr := cmoGlobalPatch_contraction net hCapPos t0 t1 hLip 0
      (solveContinuumMna_picard net hCapPos hab hLip hContr src ωSrc hSrcSub u0,
       solveContinuumMna_picard_deriv net hCapPos hab hLip hContr src ωSrc hSrcSub u0,
       solveContinuumMna_picard_ucMod net hCapPos hab hLip src ωSrc hSrcSub u0,
       solveContinuumMna_picard_derivMod net hCapPos hab hLip src ωSrc hSrcSub u0)
  | m + 1, hm =>
      let K := cmoGlobalPatchCount net hCapPos lipF t0 t1
      let prev := cmoPicardPatchesCore net hCapPos ht01 hLip src ωSrc hSrc u0 m (Nat.le_of_succ_le hm)
      let vL := prev.1
      let dvL := prev.2.1
      let ωvL := prev.2.2.1
      let ωdvL := prev.2.2.2
      let tm := cmoGlobalPatchTime t0 t1 K (m + 1)
      let tn := cmoGlobalPatchTime t0 t1 K (m + 2)
      have h0m : t0 ≤ᵣ tm :=
        realLe_trans (realLe_of_equiv (realEquiv_symm (cmoGlobalPatchTime_zero t0 t1 K)))
          (cmoGlobalPatchTime_mono ht01 K (Nat.zero_le (m + 1)))
      have hn1 : tn ≤ᵣ t1 :=
        realLe_trans (cmoGlobalPatchTime_mono ht01 K (Nat.succ_le_succ hm))
          (realLe_of_equiv (cmoGlobalPatchTime_end t0 t1 K))
      have hmn : tm ≤ᵣ tn := cmoGlobalPatchTime_mono ht01 K (Nat.le_succ (m + 1))
      have hSrcR : ∀ j : Fin V, UniformlyContinuousOn (src j) tm tn (ωSrc j) :=
        fun j => uniformlyContinuousOn_subinterval h0m hn1 (hSrc j)
      have hContr := cmoGlobalPatch_contraction net hCapPos t0 t1 hLip (m + 1)
      let uMid : Fin V → CauchyReal := fun i => vL i tm
      let vR := solveContinuumMna_picard net hCapPos hmn hLip hContr src ωSrc hSrcR uMid
      let dvR := solveContinuumMna_picard_deriv net hCapPos hmn hLip hContr src ωSrc hSrcR uMid
      let ωvR := solveContinuumMna_picard_ucMod net hCapPos hmn hLip src ωSrc hSrcR uMid
      let ωdvR := solveContinuumMna_picard_derivMod net hCapPos hmn hLip src ωSrc hSrcR uMid
      (fun i => cmoGlueFn (vL i) (vR i) tm,
       fun i => cmoGlueFn (dvL i) (dvR i) tm,
       fun k => natMax (ωvL (2 * k + 1)) (ωvR (2 * k + 1)),
       fun i k => natMax (ωdvL i (2 * k + 1)) (ωdvR i (2 * k + 1)))

private theorem cmoPicardPatchesCore_spec {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (htPos : RealPos (realSub t1 t0))
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal) :
    ∀ (m : Nat) (hm : m ≤ cmoGlobalPatchCount net hCapPos lipF t0 t1),
      let K := cmoGlobalPatchCount net hCapPos lipF t0 t1
      let a := cmoGlobalPatchTime t0 t1 K 0
      let b := cmoGlobalPatchTime t0 t1 K (m + 1)
      let res := cmoPicardPatchesCore net hCapPos ht01 hLip src ωSrc hSrc u0 m hm
      IsContinuumMnaSolutionAutoOn net src res.1 res.2.1 a b res.2.2.2 ∧
      (∀ i : Fin V, UniformlyContinuousOn (res.1 i) a b res.2.2.1) ∧
      (∀ i : Fin V, UniformlyContinuousOn (res.2.1 i) a b (res.2.2.2 i)) ∧
      (∀ i : Fin V, res.1 i a ≈ᵣ u0 i) := by
  let K := cmoGlobalPatchCount net hCapPos lipF t0 t1
  let hStepPos : ∀ j : Nat,
      RealPos (realSub (cmoGlobalPatchTime t0 t1 K (j + 1)) (cmoGlobalPatchTime t0 t1 K j)) :=
    fun j =>
      let hInvPos : RealPos (realOfRat (invSucc K)) :=
        ⟨K, 0, fun _ _ => le_refl (invSucc K)⟩
      let hProdPos : RealPos (realMul (realOfRat (invSucc K)) (realSub t1 t0)) :=
        realMul_pos hInvPos htPos
      ⟨hProdPos.idx, hProdPos.start, fun n hn => by
        rw [cmoGlobalPatchTime_step_seq t0 t1 K j n]
        exact hProdPos.bound n hn⟩
  intro m
  induction m with
  | zero =>
      intro _
      let a := cmoGlobalPatchTime t0 t1 K 0
      let b := cmoGlobalPatchTime t0 t1 K 1
      have h0a : t0 ≤ᵣ a := realLe_of_equiv (realEquiv_symm (cmoGlobalPatchTime_zero t0 t1 K))
      have hb1 : b ≤ᵣ t1 :=
        realLe_trans (cmoGlobalPatchTime_mono ht01 K (Nat.succ_le_succ (Nat.zero_le K)))
          (realLe_of_equiv (cmoGlobalPatchTime_end t0 t1 K))
      have hab : a ≤ᵣ b := cmoGlobalPatchTime_mono ht01 K (Nat.le_succ 0)
      have hSrcSub : ∀ j : Fin V, UniformlyContinuousOn (src j) a b (ωSrc j) :=
        fun j => uniformlyContinuousOn_subinterval h0a hb1 (hSrc j)
      have hContr := cmoGlobalPatch_contraction net hCapPos t0 t1 hLip 0
      obtain ⟨hSol, hInit, _⟩ :=
        continuumMna_picard_existence_and_unique net hCapPos hab (hStepPos 0) hLip hContr
          src ωSrc hSrcSub u0
      have hvUc := solveContinuumMna_picard_uc net hCapPos hab hLip hContr src ωSrc hSrcSub u0
      have hdvUc : ∀ i : Fin V,
          UniformlyContinuousOn
            (solveContinuumMna_picard_deriv net hCapPos hab hLip hContr src ωSrc hSrcSub u0 i)
            a b (solveContinuumMna_picard_derivMod net hCapPos hab hLip src ωSrc hSrcSub u0 i) :=
        fun i => cmoPicardRhs_uc net hCapPos hLip hSrcSub hvUc i
      exact ⟨hSol, hvUc, hdvUc, hInit⟩
  | succ m ih =>
      intro hm
      obtain ⟨hSolL, hvLUc, hdvLUc, hInitL⟩ := ih (Nat.le_of_succ_le hm)
      let prev := cmoPicardPatchesCore net hCapPos ht01 hLip src ωSrc hSrc u0 m (Nat.le_of_succ_le hm)
      let a := cmoGlobalPatchTime t0 t1 K 0
      let tm := cmoGlobalPatchTime t0 t1 K (m + 1)
      let tn := cmoGlobalPatchTime t0 t1 K (m + 2)
      have h0a : t0 ≤ᵣ a := realLe_of_equiv (realEquiv_symm (cmoGlobalPatchTime_zero t0 t1 K))
      have ham : a ≤ᵣ tm := cmoGlobalPatchTime_mono ht01 K (Nat.zero_le (m + 1))
      have hmn : tm ≤ᵣ tn := cmoGlobalPatchTime_mono ht01 K (Nat.le_succ (m + 1))
      have hn1 : tn ≤ᵣ t1 :=
        realLe_trans (cmoGlobalPatchTime_mono ht01 K (Nat.succ_le_succ hm))
          (realLe_of_equiv (cmoGlobalPatchTime_end t0 t1 K))
      have h0m : t0 ≤ᵣ tm := realLe_trans h0a ham
      have hSrcAll : ∀ j : Fin V, UniformlyContinuousOn (src j) a tn (ωSrc j) :=
        fun j => uniformlyContinuousOn_subinterval h0a hn1 (hSrc j)
      have hSrcR : ∀ j : Fin V, UniformlyContinuousOn (src j) tm tn (ωSrc j) :=
        fun j => uniformlyContinuousOn_subinterval h0m hn1 (hSrc j)
      have hContr := cmoGlobalPatch_contraction net hCapPos t0 t1 hLip (m + 1)
      let uMid : Fin V → CauchyReal := fun i => prev.1 i tm
      obtain ⟨hSolR, hInitR, _⟩ :=
        continuumMna_picard_existence_and_unique net hCapPos hmn (hStepPos (m + 1)) hLip hContr
          src ωSrc hSrcR uMid
      have hvRUc := solveContinuumMna_picard_uc net hCapPos hmn hLip hContr src ωSrc hSrcR uMid
      have hdvRUc : ∀ i : Fin V,
          UniformlyContinuousOn
            (solveContinuumMna_picard_deriv net hCapPos hmn hLip hContr src ωSrc hSrcR uMid i)
            tm tn (solveContinuumMna_picard_derivMod net hCapPos hmn hLip src ωSrc hSrcR uMid i) :=
        fun i => cmoPicardRhs_uc net hCapPos hLip hSrcR hvRUc i
      obtain ⟨hSolG, hvGUc, hdvGUc, hStartG, _⟩ :=
        cmo_glue_continuumMna_solution net hCapPos ham hmn hLip hSrcAll
          hSolL hSolR hvLUc hvRUc hdvLUc hdvRUc (fun i => realEquiv_symm (hInitR i))
      exact ⟨hSolG, hvGUc, hdvGUc, fun i => realEquiv_trans (hStartG i) (hInitL i)⟩

/-- **Computable `Type`-Level Global Multi-Patch Picard–Lindelöf Continuum MNA ODE Solver**
    on ANY compact horizon `[t0, t1]` (`t0 ≤ᵣ t1`), with ZERO small-horizon restriction. -/
def solveContinuumMna_picard_global {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal) : Fin V → CauchyReal → CauchyReal :=
  (cmoPicardPatchesCore net hCapPos ht01 hLip src ωSrc hSrc u0
    (cmoGlobalPatchCount net hCapPos lipF t0 t1) (Nat.le_refl _)).1

/-- Computable derivative of the global multi-patch Picard–Lindelöf trajectory. -/
def solveContinuumMna_picard_global_deriv {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal) : Fin V → CauchyReal → CauchyReal :=
  (cmoPicardPatchesCore net hCapPos ht01 hLip src ωSrc hSrc u0
    (cmoGlobalPatchCount net hCapPos lipF t0 t1) (Nat.le_refl _)).2.1

/-- Computable uniform-differentiability modulus of the global multi-patch Picard trajectory. -/
def solveContinuumMna_picard_global_derivMod {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal) : Fin V → Nat → Nat :=
  (cmoPicardPatchesCore net hCapPos ht01 hLip src ωSrc hSrc u0
    (cmoGlobalPatchCount net hCapPos lipF t0 t1) (Nat.le_refl _)).2.2.2

/-- **Global Multi-Node Nonlinear Picard–Lindelöf Continuum MNA ODE Existence & Uniqueness**
    (Zero Axioms, Zero Trichotomy, Arbitrary Compact Horizon `[t0, t1]`):
    For ANY `ContinuumMnaNetwork V E` with `RealPos net.capLower`, global `L^∞`-Lipschitz passive
    current `hLip`, uniformly continuous forcing `src` on ANY non-degenerate interval `[t0, t1]`
    (`RealPos (t1 - t0)`), and arbitrary initial state `u0`, multi-patch clamped-seam continuation
    produces a computable `Type`-level global trajectory `v* = solveContinuumMna_picard_global`
    satisfying the continuum MNA ODE identically on `[t0, t1]`, matching `u0` at `t0`, and unique
    among all continuum solutions on `[t0, t1]`. -/
theorem continuumMna_picard_global_existence_and_unique {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower)
    {lipF t0 t1 : CauchyReal}
    (ht01 : t0 ≤ᵣ t1)
    (htPos : RealPos (realSub t1 t0))
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal)
    (ωSrc : Fin V → Nat → Nat)
    (hSrc : ∀ j : Fin V, UniformlyContinuousOn (src j) t0 t1 (ωSrc j))
    (u0 : Fin V → CauchyReal) :
    let vStar := solveContinuumMna_picard_global net hCapPos ht01 hLip src ωSrc hSrc u0
    let dvStar := solveContinuumMna_picard_global_deriv net hCapPos ht01 hLip src ωSrc hSrc u0
    let ωStar := solveContinuumMna_picard_global_derivMod net hCapPos ht01 hLip src ωSrc hSrc u0
    IsContinuumMnaSolutionAutoOn net src vStar dvStar t0 t1 ωStar ∧
    (∀ i : Fin V, vStar i t0 ≈ᵣ u0 i) ∧
    (∀ (w dw : Fin V → CauchyReal → CauchyReal) (ωw : Fin V → Nat → Nat),
      IsContinuumMnaSolutionAutoOn net src w dw t0 t1 ωw →
      (∀ i : Fin V, w i t0 ≈ᵣ u0 i) →
      ∀ (i : Fin V) (t : CauchyReal), t0 ≤ᵣ t → t ≤ᵣ t1 → w i t ≈ᵣ vStar i t) := by
  intro vStar dvStar ωStar
  let K := cmoGlobalPatchCount net hCapPos lipF t0 t1
  let a := cmoGlobalPatchTime t0 t1 K 0
  let b := cmoGlobalPatchTime t0 t1 K (K + 1)
  have haEq : a ≈ᵣ t0 := cmoGlobalPatchTime_zero t0 t1 K
  have hbEq : b ≈ᵣ t1 := cmoGlobalPatchTime_end t0 t1 K
  obtain ⟨hSolAB, hvUcAB, _, hInitA⟩ :=
    cmoPicardPatchesCore_spec net hCapPos ht01 htPos hLip src ωSrc hSrc u0 K (Nat.le_refl K)
  have ha0 : a ≤ᵣ t0 := realLe_of_equiv haEq
  have h1b : t1 ≤ᵣ b := realLe_of_equiv (realEquiv_symm hbEq)
  have hSol : IsContinuumMnaSolutionAutoOn net src vStar dvStar t0 t1 ωStar :=
    { intervalOrd := ht01
      hasDeriv := fun i => hasUniformDeriv_subinterval ha0 h1b (hSolAB.hasDeriv i)
      kclOde := fun i t ht0 ht1 =>
        hSolAB.kclOde i t (realLe_trans ha0 ht0) (realLe_trans ht1 h1b) }
  have hInit : ∀ i : Fin V, vStar i t0 ≈ᵣ u0 i := fun i =>
    realEquiv_trans
      (uniformlyContinuousOn_eval_congr (hvUcAB i) ha0 (realLe_trans ht01 h1b)
        (realLe_refl a) (realLe_trans ha0 (realLe_trans ht01 h1b)) (realEquiv_symm haEq))
      (hInitA i)
  refine ⟨hSol, hInit, ?_⟩
  intro w dw ωw hw hwInit i t ht0 ht1
  have hUniq := (continuumMna_contraction_and_ivp_unique_auto net htPos hw hSol).2.2 hCapPos
    (fun j => realEquiv_trans (hwInit j) (realEquiv_symm (hInit j)))
  exact hUniq t ht0 ht1 i

/-- Exact computable `v*` on `[0, T]` for the unforced autonomous nonlinear Josephson-shunted circuit. -/
def twoNodeAutonomousJosephson_global_v (T : CauchyReal) (hTPos : RealPos T) :
    Fin 2 → CauchyReal → CauchyReal :=
  let hOnePos : RealPos realOne := realPos_of_rat_pos (ratNatCast_pos 0)
  let h0T : realZero ≤ᵣ T := (cmo_pos_and_invPos_nonneg hTPos).1
  let src0 : Fin 2 → CauchyReal → CauchyReal := fun _ _ => realZero
  let ω0 : Fin 2 → Nat → Nat := fun _ _ => 0
  let hSrc0 : ∀ j : Fin 2, UniformlyContinuousOn (src0 j) realZero T (ω0 j) :=
    fun _ => const_uniformlyContinuousOn realZero realZero T
  let u0 : Fin 2 → CauchyReal := fun i => if i.val = 0 then realOne else realZero
  solveContinuumMna_picard_global twoNodeJosephsonPicardNet hOnePos h0T
    twoNodeJosephsonPicardNet_isLipschitz src0 ω0 hSrc0 u0

/-- Exact computable `v₁ = v*'` on `[0, T]` for the unforced autonomous Josephson circuit. -/
def twoNodeAutonomousJosephson_global_v1 (T : CauchyReal) (hTPos : RealPos T) :
    Fin 2 → CauchyReal → CauchyReal :=
  let hOnePos : RealPos realOne := realPos_of_rat_pos (ratNatCast_pos 0)
  let h0T : realZero ≤ᵣ T := (cmo_pos_and_invPos_nonneg hTPos).1
  let src0 : Fin 2 → CauchyReal → CauchyReal := fun _ _ => realZero
  let ω0 : Fin 2 → Nat → Nat := fun _ _ => 0
  let hSrc0 : ∀ j : Fin 2, UniformlyContinuousOn (src0 j) realZero T (ω0 j) :=
    fun _ => const_uniformlyContinuousOn realZero realZero T
  let u0 : Fin 2 → CauchyReal := fun i => if i.val = 0 then realOne else realZero
  solveContinuumMna_picard_global_deriv twoNodeJosephsonPicardNet hOnePos h0T
    twoNodeJosephsonPicardNet_isLipschitz src0 ω0 hSrc0 u0

/-- **Arbitrary-Horizon Unforced Autonomous Nonlinear Josephson-Shunted Continuum Witness**:
    For **EVERY** positive horizon `T > 0` (`hTPos : RealPos T` — e.g. `[0, 1]`, `[0, 10]`, ...),
    with **zero forcing** (`src ≡ 0`, zero manufactured forcing!) and initial state `u0 = (1, 0)`
    on the transcendental nonlinear Josephson-shunted gyrator circuit `twoNodeJosephsonPicardNet`
    (`g(u) = u + sin u`, `L_F = 6`, `C_min = 1`):
    1. Constructs a computable global `Type`-level continuum solution `v*` on `[0, T]`;
    2. Certifies uniqueness among all continuum solutions on `[0, T]`;
    3. Certifies global passive capacitive Lyapunov energy decay `E_C(v*(t)) ≤ᵣ 1` for all `t ∈ [0, T]`. -/
theorem twoNodeAutonomousJosephson_global_picard_existence_and_decay
    (T : CauchyReal) (hTPos : RealPos T) :
    let hOnePos : RealPos realOne := realPos_of_rat_pos (ratNatCast_pos 0)
    let h0T : realZero ≤ᵣ T := (cmo_pos_and_invPos_nonneg hTPos).1
    let src0 : Fin 2 → CauchyReal → CauchyReal := fun _ _ => realZero
    let ω0 : Fin 2 → Nat → Nat := fun _ _ => 0
    let hSrc0 : ∀ j : Fin 2, UniformlyContinuousOn (src0 j) realZero T (ω0 j) :=
      fun _ => const_uniformlyContinuousOn realZero realZero T
    let u0 : Fin 2 → CauchyReal := fun i => if i.val = 0 then realOne else realZero
    let vStar := twoNodeAutonomousJosephson_global_v T hTPos
    let dvStar := twoNodeAutonomousJosephson_global_v1 T hTPos
    let ωStar := solveContinuumMna_picard_global_derivMod twoNodeJosephsonPicardNet hOnePos h0T
      twoNodeJosephsonPicardNet_isLipschitz src0 ω0 hSrc0 u0
    IsContinuumMnaSolutionAutoOn twoNodeJosephsonPicardNet src0 vStar dvStar realZero T ωStar ∧
    (vStar cmoFin2Zero realZero ≈ᵣ realOne ∧ vStar cmoFin2One realZero ≈ᵣ realZero) ∧
    (∀ (w dw : Fin 2 → CauchyReal → CauchyReal) (ωw : Fin 2 → Nat → Nat),
      IsContinuumMnaSolutionAutoOn twoNodeJosephsonPicardNet src0 w dw realZero T ωw →
      (∀ i : Fin 2, w i realZero ≈ᵣ u0 i) →
      ∀ (i : Fin 2) (t : CauchyReal), realZero ≤ᵣ t → t ≤ᵣ T → w i t ≈ᵣ vStar i t) ∧
    (∀ t : CauchyReal, realZero ≤ᵣ t → t ≤ᵣ T →
      cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap (fun i => vStar i t) ≤ᵣ realOne) := by
  let hOnePos : RealPos realOne := realPos_of_rat_pos (ratNatCast_pos 0)
  let h0T : realZero ≤ᵣ T := (cmo_pos_and_invPos_nonneg hTPos).1
  let htPos : RealPos (realSub T realZero) :=
    ⟨hTPos.idx, hTPos.start, fun n hn => by
      change invSucc hTPos.idx ≤ T.seq n - 0
      rw [sub_zero]
      exact hTPos.bound n hn⟩
  let src0 : Fin 2 → CauchyReal → CauchyReal := fun _ _ => realZero
  let ω0 : Fin 2 → Nat → Nat := fun _ _ => 0
  let hSrc0 : ∀ j : Fin 2, UniformlyContinuousOn (src0 j) realZero T (ω0 j) :=
    fun _ => const_uniformlyContinuousOn realZero realZero T
  let u0 : Fin 2 → CauchyReal := fun i => if i.val = 0 then realOne else realZero
  obtain ⟨hSol, hInit, hUniq⟩ :=
    continuumMna_picard_global_existence_and_unique twoNodeJosephsonPicardNet hOnePos h0T htPos
      twoNodeJosephsonPicardNet_isLipschitz src0 ω0 hSrc0 u0
  refine ⟨hSol, ⟨hInit cmoFin2Zero, hInit cmoFin2One⟩, hUniq, ?_⟩
  have hZeroSol : IsContinuumMnaSolutionAutoOn twoNodeJosephsonPicardNet src0 src0 src0
      realZero T ω0 :=
    { intervalOrd := h0T
      hasDeriv := fun _ => hasUniformDeriv_const realZero realZero T
      kclOde := fun i _ _ _ => by
        have hSin0 : realSin (realSub realZero realZero) ≈ᵣ realZero :=
          realEquiv_trans (realSin_congr (realSub_self realZero)) realSin_zero
        cases cmo_fin2_cases i with
        | inl hi0 =>
            rw [hi0]
            have hRhs : realSub realZero (mnaPassiveCurrent twoNodeJosephsonPicardNet (fun _ => realZero) cmoFin2Zero) ≈ᵣ
                realNeg (realSin (realSub realZero realZero)) :=
              _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
                cmo_poly_seq_eq (fun _ => (realSin (realSub realZero realZero)).seq n)
                  (.sub cmoPZero
                    (.add (.add (.add cmoPZero (.mul cmoPZero cmoPZero)) (.mul cmoPOne cmoPZero))
                          (.add (.mul cmoPOne cmoPZero)
                                (.add cmoPZero (.mul (.sub cmoPOne cmoPZero) (.add (.sub cmoPZero cmoPZero) (cmoPVar 0)))))))
                  (.neg (cmoPVar 0)) rfl)
            exact realEquiv_trans (realMul_zero_right realOne)
              (realEquiv_symm (realEquiv_trans hRhs (realEquiv_trans (realNeg_congr hSin0) realNeg_zero)))
        | inr hi1 =>
            rw [hi1]
            have hRhs : realSub realZero (mnaPassiveCurrent twoNodeJosephsonPicardNet (fun _ => realZero) cmoFin2One) ≈ᵣ
                realSin (realSub realZero realZero) :=
              _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
                cmo_poly_seq_eq (fun _ => (realSin (realSub realZero realZero)).seq n)
                  (.sub cmoPZero
                    (.add (.add (.add cmoPZero (.mul (.neg cmoPOne) cmoPZero)) (.mul cmoPZero cmoPZero))
                          (.add (.mul cmoPOne cmoPZero)
                                (.add cmoPZero (.mul (.sub cmoPZero cmoPOne) (.add (.sub cmoPZero cmoPZero) (cmoPVar 0)))))))
                  (cmoPVar 0) rfl)
            exact realEquiv_trans (realMul_zero_right realOne)
              (realEquiv_symm (realEquiv_trans hRhs hSin0)) }
  have hContrE := (continuumMna_contraction_and_ivp_unique_auto twoNodeJosephsonPicardNet htPos hSol hZeroSol).2.1
  intro t ht0 ht1
  have hE := hContrE t ht0 ht1
  have hL : cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap
      (fun i => realSub
        (solveContinuumMna_picard_global twoNodeJosephsonPicardNet hOnePos h0T
          twoNodeJosephsonPicardNet_isLipschitz src0 ω0 hSrc0 u0 i t) realZero) ≈ᵣ
      cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap
        (fun i => solveContinuumMna_picard_global twoNodeJosephsonPicardNet hOnePos h0T
          twoNodeJosephsonPicardNet_isLipschitz src0 ω0 hSrc0 u0 i t) :=
    cmoFinSum_congr 2 (fun i =>
      realMul_congr (realEquiv_refl _)
        (realMul_congr (realSub_zero _) (realSub_zero _)))
  have hR : cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap
      (fun i => realSub
        (solveContinuumMna_picard_global twoNodeJosephsonPicardNet hOnePos h0T
          twoNodeJosephsonPicardNet_isLipschitz src0 ω0 hSrc0 u0 i realZero) realZero) ≈ᵣ
      realOne := by
    have h0Eq : realSub
        (solveContinuumMna_picard_global twoNodeJosephsonPicardNet hOnePos h0T
          twoNodeJosephsonPicardNet_isLipschitz src0 ω0 hSrc0 u0 cmoFin2Zero realZero) realZero ≈ᵣ
        realOne := realEquiv_trans (realSub_zero _) (hInit cmoFin2Zero)
    have h1Eq : realSub
        (solveContinuumMna_picard_global twoNodeJosephsonPicardNet hOnePos h0T
          twoNodeJosephsonPicardNet_isLipschitz src0 ω0 hSrc0 u0 cmoFin2One realZero) realZero ≈ᵣ
        realZero := realEquiv_trans (realSub_zero _) (hInit cmoFin2One)
    have hSum : cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap
        (fun i => realSub
          (solveContinuumMna_picard_global twoNodeJosephsonPicardNet hOnePos h0T
            twoNodeJosephsonPicardNet_isLipschitz src0 ω0 hSrc0 u0 i realZero) realZero) ≈ᵣ
        realAdd (realAdd realZero (realMul realOne (realMul realOne realOne)))
                (realMul realOne (realMul realZero realZero)) :=
      realAdd_congr
        (realAdd_congr (realEquiv_refl _) (realMul_congr (realEquiv_refl _) (realMul_congr h0Eq h0Eq)))
        (realMul_congr (realEquiv_refl _) (realMul_congr h1Eq h1Eq))
    exact realEquiv_trans hSum
      (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
        change (0 + 1 * (1 * 1)) + 1 * (0 * 0) = (1 : FieldLeanRat)
        decide))
  exact realLe_congr hL hR hE

/-! ### Part E1: Unconditional Stiff Damped-Monotone Implicit-Midpoint Solver (Zero `h · L_F ≤ C_min` Ceiling) -/

private def cmoRatPow (r : FieldLeanRat) : Nat → FieldLeanRat
  | 0 => 1
  | n + 1 => r * cmoRatPow r n

private theorem cmoRatPow_nonneg {r : FieldLeanRat} (hr : (0 : FieldLeanRat) ≤ r) :
    ∀ n : Nat, (0 : FieldLeanRat) ≤ cmoRatPow r n
  | 0 => le_of_lt OrderedField.zero_lt_one
  | n + 1 => _root_.AxiomaticCircuits.cdi_rat_mul_nonneg hr (cmoRatPow_nonneg hr n)

private theorem cmoRatPow_le_one {r : FieldLeanRat}
    (hr0 : (0 : FieldLeanRat) ≤ r) (hr1 : r ≤ 1) :
    ∀ n : Nat, cmoRatPow r n ≤ 1
  | 0 => le_refl 1
  | n + 1 => by
      have h1 := ord_mul_le_mul_of_nonneg_left (cmoRatPow_le_one hr0 hr1 n) hr0
      rw [mul_one] at h1
      exact _root_.AxiomaticCircuits.cdi_rat_le_trans h1 hr1

private theorem cmoRatPow_mul (a b : FieldLeanRat) :
    ∀ n : Nat, cmoRatPow (a * b) n = cmoRatPow a n * cmoRatPow b n
  | 0 => (mul_one 1).symm
  | n + 1 => by
      change (a * b) * cmoRatPow (a * b) n = (a * cmoRatPow a n) * (b * cmoRatPow b n)
      rw [cmoRatPow_mul a b n]
      exact cmo_poly_seq_eq
        (fun k => match k with | 0 => a | 1 => b | 2 => cmoRatPow a n | _ => cmoRatPow b n)
        (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 2) (cmoPVar 3)))
        (.mul (.mul (cmoPVar 0) (cmoPVar 2)) (.mul (cmoPVar 1) (cmoPVar 3))) rfl

private theorem cmoRatPow_bernoulli {r : FieldLeanRat} (hr : (0 : FieldLeanRat) ≤ r) :
    ∀ n : Nat, 1 + ratNatCast n * r ≤ cmoRatPow (1 + r) n
  | 0 => by
      change 1 + ratNatCast 0 * r ≤ 1
      rw [ratNatCast_zero, zero_mul, add_zero]
      exact le_refl 1
  | n + 1 => by
      have h1rNn : (0 : FieldLeanRat) ≤ 1 + r :=
        _root_.AxiomaticCircuits.cdi_rat_le_trans (le_of_lt OrderedField.zero_lt_one) (by
          have h := ord_add_le_add_right hr (1 : FieldLeanRat)
          change 0 + 1 ≤ r + 1 at h
          rwa [zero_add, add_comm r 1] at h)
      have hIH := ord_mul_le_mul_of_nonneg_left (cmoRatPow_bernoulli hr n) h1rNn
      have hExp : (1 + r) * (1 + ratNatCast n * r) =
          (1 + ratNatCast (n + 1) * r) + ratNatCast n * (r * r) := by
        rw [ratNatCast_succ n]
        exact cmo_poly_seq_eq
          (fun k => match k with | 0 => r | _ => ratNatCast n)
          (.mul (.add cmoPOne (cmoPVar 0)) (.add cmoPOne (.mul (cmoPVar 1) (cmoPVar 0))))
          (.add (.add cmoPOne (.mul (.add (cmoPVar 1) cmoPOne) (cmoPVar 0)))
                (.mul (cmoPVar 1) (.mul (cmoPVar 0) (cmoPVar 0)))) rfl
      have hRemNn : (0 : FieldLeanRat) ≤ ratNatCast n * (r * r) :=
        _root_.AxiomaticCircuits.cdi_rat_mul_nonneg (ratNatCast_nonneg n)
          (_root_.AxiomaticCircuits.cdi_rat_mul_nonneg hr hr)
      have hDrop : 1 + ratNatCast (n + 1) * r ≤ (1 + r) * (1 + ratNatCast n * r) := by
        rw [hExp]
        have h := ord_add_le_add_right hRemNn (1 + ratNatCast (n + 1) * r)
        change 0 + (1 + ratNatCast (n + 1) * r) ≤
          ratNatCast n * (r * r) + (1 + ratNatCast (n + 1) * r) at h
        rwa [zero_add, add_comm (ratNatCast n * (r * r))] at h
      exact _root_.AxiomaticCircuits.cdi_rat_le_trans hDrop hIH

private theorem cmoRatPow_one_sub_inv_le_quarter (Q : Nat) :
    cmoRatPow (1 - invSucc Q) (3 * (Q + 1)) ≤ invSucc 3 := by
  let r := invSucc Q
  have hrNn : (0 : FieldLeanRat) ≤ r := invSucc_nonneg Q
  have hrLe1 : r ≤ 1 := by
    have h1 : invSucc Q ≤ invSucc 0 := invSucc_le_invSucc (Nat.zero_le Q)
    have h0 : invSucc 0 = (1 : FieldLeanRat) := by decide
    rwa [h0] at h1
  have h1mrNn : (0 : FieldLeanRat) ≤ 1 - r := by
    have h := ord_add_le_add_right hrLe1 (-r)
    change r + (-r) ≤ 1 + (-r) at h
    rwa [add_neg_cancel, ← sub_eq_add_neg] at h
  have h1prNn : (0 : FieldLeanRat) ≤ 1 + r := by
    have h := ord_add_le_add_right hrNn (1 : FieldLeanRat)
    change 0 + 1 ≤ r + 1 at h
    exact _root_.AxiomaticCircuits.cdi_rat_le_trans (le_of_lt OrderedField.zero_lt_one) (by rwa [zero_add, add_comm r 1] at h)
  have hProdNn : (0 : FieldLeanRat) ≤ (1 - r) * (1 + r) :=
    _root_.AxiomaticCircuits.cdi_rat_mul_nonneg h1mrNn h1prNn
  have hProdLe1 : (1 - r) * (1 + r) ≤ 1 := by
    have hEq : (1 - r) * (1 + r) = 1 - r * r :=
      cmo_poly_seq_eq (fun _ => r)
        (.mul (.sub cmoPOne (cmoPVar 0)) (.add cmoPOne (cmoPVar 0)))
        (.sub cmoPOne (.mul (cmoPVar 0) (cmoPVar 0))) rfl
    rw [hEq]
    have hrr := _root_.AxiomaticCircuits.cdi_rat_mul_nonneg hrNn hrNn
    have h := ord_add_le_add_right hrr (1 - r * r)
    change 0 + (1 - r * r) ≤ r * r + (1 - r * r) at h
    rw [zero_add] at h
    have hRhs : r * r + (1 - r * r) = 1 :=
      cmo_poly_seq_eq (fun _ => r)
        (.add (.mul (cmoPVar 0) (cmoPVar 0)) (.sub cmoPOne (.mul (cmoPVar 0) (cmoPVar 0))))
        cmoPOne rfl
    rwa [hRhs] at h
  have hBern := cmoRatPow_bernoulli hrNn (3 * (Q + 1))
  have hFourEq : 1 + ratNatCast (3 * (Q + 1)) * r = ratNatCast 4 := by
    show 1 + ratNatCast (3 * (Q + 1)) * invSucc Q = ratNatCast 4
    rw [ratNatCast_mul, mul_assoc, invSucc_eq_inv Q, mul_inv_cancel (ratNatCast_ne_zero Q), mul_one]
    have h3 : (1 : FieldLeanRat) + ratNatCast 3 = ratNatCast 4 := by
      rw [ratNatCast_succ 3, add_comm]
    exact h3
  rw [hFourEq] at hBern
  have hPowNn := cmoRatPow_nonneg h1mrNn (3 * (Q + 1))
  have hStep := ord_mul_le_mul_of_nonneg_left hBern hPowNn
  rw [← cmoRatPow_mul (1 - r) (1 + r) (3 * (Q + 1))] at hStep
  have hLe1 := _root_.AxiomaticCircuits.cdi_rat_le_trans hStep (cmoRatPow_le_one hProdNn hProdLe1 (3 * (Q + 1)))
  have hMulInv := ord_mul_le_mul_of_nonneg_right hLe1 (invSucc_nonneg 3)
  rw [one_mul, mul_assoc] at hMulInv
  have h4Inv : ratNatCast 4 * invSucc 3 = (1 : FieldLeanRat) := by
    rw [invSucc_eq_inv 3]
    exact mul_inv_cancel (ratNatCast_ne_zero 3)
  rwa [h4Inv, mul_one] at hMulInv

/-- Implicit-midpoint residual `G_i(w) := C_i (w_i - uPrev_i) + (h/2)(F_i(w) - I_{mid,i})`. -/
def cmoStiffResidual {V E : Nat} (net : ContinuumMnaNetwork V E)
    (h : CauchyReal) (srcMid uPrev w : Fin V → CauchyReal) (i : Fin V) : CauchyReal :=
  realAdd
    (realMul (net.cap i) (realSub (w i) (uPrev i)))
    (realMul (realMul cmoHalf h) (realSub (mnaPassiveCurrent net w i) (srcMid i)))

/-- Natural-number upper bound `M_G` on the `l^2` Lipschitz squared-gain of `cmoStiffResidual`. -/
def cmoStiffGainSqNat {V E : Nat} (net : ContinuumMnaNetwork V E)
    (h lipF : CauchyReal) : Nat :=
  let capM := cmoFinNatMax V (fun i => realBound (net.cap i))
  let hM := realBound h
  let lM := realBound lipF
  2 * capM * capM + V * hM * hM * lM * lM

/-- Denominator index `θ_den` so `θ = (θ_den + 1)⁻¹ = ((hCapPos.idx + 1) · (M_G + 1))⁻¹`. -/
def cmoStiffThetaDen {V E : Nat} (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower) (h lipF : CauchyReal) : Nat :=
  (hCapPos.idx + 1) * (cmoStiffGainSqNat net h lipF + 1) - 1

/-- Rational damping parameter `θ > 0` for globally contractive stiff implicit-midpoint stepping. -/
def cmoStiffTheta {V E : Nat} (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower) (h lipF : CauchyReal) : CauchyReal :=
  realOfRat (invSucc (cmoStiffThetaDen net hCapPos h lipF))

/-- Contraction denominator index `Q` so `1 - (Q + 1)⁻¹` bounds one damped step's `l^2` squared gain. -/
def cmoStiffQ {V E : Nat} (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower) (h lipF : CauchyReal) : Nat :=
  (hCapPos.idx + 1) * (hCapPos.idx + 1) * (cmoStiffGainSqNat net h lipF + 1) - 1

/-- Single globally contractive damped monotone-operator step `S_θ(w) = w - θ G(w)`. -/
def cmoStiffDampStep {V E : Nat} (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower) (h lipF : CauchyReal)
    (srcMid uPrev w : Fin V → CauchyReal) (i : Fin V) : CauchyReal :=
  realSub (w i) (realMul (cmoStiffTheta net hCapPos h lipF) (cmoStiffResidual net h srcMid uPrev w i))

/-- Iterated damped step `S_θ^k(w)`. -/
def cmoStiffIterS {V E : Nat} (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower) (h lipF : CauchyReal)
    (srcMid uPrev : Fin V → CauchyReal) : Nat → (Fin V → CauchyReal) → (Fin V → CauchyReal)
  | 0, w => w
  | k + 1, w => cmoStiffDampStep net hCapPos h lipF srcMid uPrev
      (cmoStiffIterS net hCapPos h lipF srcMid uPrev k w)

/-- Bernoulli macro-step `T(w) := S_θ^{3(Q+1)}(w)` achieving exact `l^2` contraction factor `1/2`
    for EVERY `h ≥ᵣ 0` with ZERO `h · lipF ≤ C_min` step-size ceiling. -/
def cmoStiffMacroStep {V E : Nat} (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower) (h lipF : CauchyReal)
    (srcMid uPrev w : Fin V → CauchyReal) : Fin V → CauchyReal :=
  cmoStiffIterS net hCapPos h lipF srcMid uPrev (3 * (cmoStiffQ net hCapPos h lipF + 1)) w

/-- Iterated macro-step `T^m(uPrev)` feeding `realLim`. -/
def cmoStiffMacroIter {V E : Nat} (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower) (h lipF : CauchyReal)
    (srcMid uPrev : Fin V → CauchyReal) : Nat → Fin V → CauchyReal
  | 0 => uPrev
  | m + 1 => cmoStiffMacroStep net hCapPos h lipF srcMid uPrev
      (cmoStiffMacroIter net hCapPos h lipF srcMid uPrev m)

private theorem cmoHalf_eq_invSucc1 : cmoHalf ≈ᵣ realOfRat (invSucc 1) := by
  have h2Inv : realMul cmoTwo (realOfRat (invSucc 1)) ≈ᵣ realOne :=
    realEquiv_trans (realMul_congr cmoTwo_eq_rat (realEquiv_refl _))
      (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
        change ratNatCast 2 * invSucc 1 = 1
        rw [invSucc_eq_inv 1]
        exact mul_inv_cancel (ratNatCast_ne_zero 1)))
  exact realEquiv_trans (realEquiv_symm (realMul_one cmoHalf))
    (realEquiv_trans (realMul_congr (realEquiv_refl cmoHalf) (realEquiv_symm h2Inv))
      (realEquiv_trans (realEquiv_symm (realMul_assoc cmoHalf cmoTwo (realOfRat (invSucc 1))))
        (realEquiv_trans (realMul_congr (realEquiv_trans (realMul_comm cmoHalf cmoTwo) cmoTwo_mul_half)
          (realEquiv_refl _)) (realOne_mul _))))

private theorem cmoQuarter_eq_invSucc3 : cmoQuarter ≈ᵣ realOfRat (invSucc 3) :=
  realEquiv_trans (realMul_congr cmoHalf_eq_invSucc1 cmoHalf_eq_invSucc1)
    (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
      change invSucc 1 * invSucc 1 = invSucc 3
      decide))

private theorem cmo_abs_sq_eq_sq (x : CauchyReal) :
    realMul (realAbs x) (realAbs x) ≈ᵣ realMul x x :=
  fun k => ⟨0, fun n _ => by
    let q := x.seq n
    show ratAbs ((ratAbs q * ratAbs q) - (q * q)) ≤ invSucc k
    have hqNn : (0 : FieldLeanRat) ≤ q * q :=
      (realOfRat_le_iff 0 (q * q)).mp
        (realLe_congr (realEquiv_refl realZero)
          (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => rfl))
          (realSq_nonneg (realOfRat q)))
    rw [← ratAbs_mul, ratAbs_of_nonneg hqNn, sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

private theorem cmo_realAbs_le_of_sq_le {a b : CauchyReal}
    (hb : realZero ≤ᵣ b) (hSq : realMul a a ≤ᵣ realMul b b) :
    realAbs a ≤ᵣ b := by
  have hPos : a ≤ᵣ b := cmo_le_of_sq_le_sq hb hSq
  have hNegSq : realMul (realNeg a) (realNeg a) ≈ᵣ realMul a a :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun _ => a.seq n)
        (.mul (.neg (cmoPVar 0)) (.neg (cmoPVar 0))) (.mul (cmoPVar 0) (cmoPVar 0)) rfl)
  have hNeg : realNeg a ≤ᵣ b := cmo_le_of_sq_le_sq hb (realLe_congr (realEquiv_symm hNegSq) (realEquiv_refl _) hSq)
  have hSubA : realSub a realZero ≤ᵣ b := realLe_congr (realEquiv_symm (realSub_zero a)) (realEquiv_refl b) hPos
  have hSubZ : realSub realZero a ≤ᵣ b :=
    realLe_congr
      (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun _ => a.seq n) (.neg (cmoPVar 0)) (.sub cmoPZero (cmoPVar 0)) rfl))
      (realEquiv_refl b) hNeg
  exact realLe_congr (realAbs_congr (realSub_zero a)) (realEquiv_refl b)
    (cmo_realAbs_sub_le_of_bounds hSubA hSubZ)

private theorem cmo_add_sq_le_two_sq (a b : CauchyReal) :
    realMul (realAdd a b) (realAdd a b) ≤ᵣ
      realAdd (realMul cmoTwo (realMul a a)) (realMul cmoTwo (realMul b b)) := by
  have hDiff : realSub (realMul (realAdd a b) (realAdd a b))
      (realAdd (realMul cmoTwo (realMul a a)) (realMul cmoTwo (realMul b b))) ≈ᵣ
      realNeg (realMul (realSub a b) (realSub a b)) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with | 0 => a.seq n | _ => b.seq n)
        (.sub (.mul (.add (cmoPVar 0) (cmoPVar 1)) (.add (cmoPVar 0) (cmoPVar 1)))
              (.add (.mul cmoPTwo (.mul (cmoPVar 0) (cmoPVar 0)))
                    (.mul cmoPTwo (.mul (cmoPVar 1) (cmoPVar 1)))))
        (.neg (.mul (.sub (cmoPVar 0) (cmoPVar 1)) (.sub (cmoPVar 0) (cmoPVar 1)))) rfl)
  exact cmo_le_of_sub_nonpos
    (realLe_congr (realEquiv_symm hDiff) realNeg_zero
      (_root_.AxiomaticCircuits.shared_776_realLe_neg_of_le (realSq_nonneg (realSub a b))))

private theorem cmoStiffResidual_strong_monotone {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h : CauchyReal} (hh : realZero ≤ᵣ h)
    (srcMid uPrev u w : Fin V → CauchyReal) :
    let d : Fin V → CauchyReal := fun i => realSub (u i) (w i)
    let dG : Fin V → CauchyReal := fun i =>
      realSub (cmoStiffResidual net h srcMid uPrev u i) (cmoStiffResidual net h srcMid uPrev w i)
    realMul (realOfRat (invSucc hCapPos.idx)) (cmoDot V d d) ≤ᵣ cmoDot V d dG := by
  intro d dG
  have hDiffNode : ∀ i : Fin V,
      dG i ≈ᵣ realAdd (realMul (net.cap i) (d i))
        (realMul (realMul cmoHalf h) (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))) := by
    intro i
    exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with
        | 0 => (net.cap i).seq n | 1 => (u i).seq n | 2 => (w i).seq n | 3 => (uPrev i).seq n
        | 4 => cmoHalf.seq n | 5 => h.seq n
        | 6 => (mnaPassiveCurrent net u i).seq n | 7 => (mnaPassiveCurrent net w i).seq n
        | _ => (srcMid i).seq n)
        (.sub
          (.add (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 3)))
                (.mul (.mul (cmoPVar 4) (cmoPVar 5)) (.sub (cmoPVar 6) (cmoPVar 8))))
          (.add (.mul (cmoPVar 0) (.sub (cmoPVar 2) (cmoPVar 3)))
                (.mul (.mul (cmoPVar 4) (cmoPVar 5)) (.sub (cmoPVar 7) (cmoPVar 8)))))
        (.add (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 2)))
              (.mul (.mul (cmoPVar 4) (cmoPVar 5)) (.sub (cmoPVar 6) (cmoPVar 7)))) rfl)
  have hDotEq : cmoDot V d dG ≈ᵣ
      realAdd (cmoWeightedEnergy V net.cap d)
        (realMul (realMul cmoHalf h)
          (cmoDot V d (fun i => realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)))) := by
    unfold cmoDot cmoWeightedEnergy
    have hNode : ∀ i : Fin V,
        realMul (d i) (dG i) ≈ᵣ
        realAdd (realMul (net.cap i) (realMul (d i) (d i)))
          (realMul (realMul cmoHalf h)
            (realMul (d i) (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)))) := by
      intro i
      have hDist :
          realMul (d i) (realAdd (realMul (net.cap i) (d i))
            (realMul (realMul cmoHalf h)
              (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)))) ≈ᵣ
          realAdd (realMul (net.cap i) (realMul (d i) (d i)))
            (realMul (realMul cmoHalf h)
              (realMul (d i) (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)))) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun r => match r with
            | 0 => (d i).seq n | 1 => (net.cap i).seq n | 2 => (realMul cmoHalf h).seq n
            | _ => (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)).seq n)
            (.mul (cmoPVar 0) (.add (.mul (cmoPVar 1) (cmoPVar 0)) (.mul (cmoPVar 2) (cmoPVar 3))))
            (.add (.mul (cmoPVar 1) (.mul (cmoPVar 0) (cmoPVar 0)))
                  (.mul (cmoPVar 2) (.mul (cmoPVar 0) (cmoPVar 3)))) rfl)
      exact realEquiv_trans (realMul_congr (realEquiv_refl (d i)) (hDiffNode i)) hDist
    have h1 := cmoFinSum_congr V hNode
    exact realEquiv_trans h1
      (realEquiv_trans (cmoFinSum_add V _ _)
        (realAdd_congr (realEquiv_refl _) (cmoFinSum_scale V _ _)))
  have hCapFloor : realOfRat (invSucc hCapPos.idx) ≤ᵣ net.capLower := fun k =>
    ⟨hCapPos.start, fun n hn => _root_.AxiomaticCircuits.cdi_rat_le_trans (hCapPos.bound n hn) (by
      have h' := ord_add_le_add_right (invSucc_nonneg k) (net.capLower.seq n)
      change 0 + net.capLower.seq n ≤ invSucc k + net.capLower.seq n at h'
      rwa [zero_add, add_comm (invSucc k)] at h')⟩
  have hTerm1 : realMul (realOfRat (invSucc hCapPos.idx)) (cmoDot V d d) ≤ᵣ
      cmoWeightedEnergy V net.cap d :=
    realLe_congr (cmoFinSum_scale V (realOfRat (invSucc hCapPos.idx)) (fun i => realMul (d i) (d i)))
      (realEquiv_refl _)
      (cmoFinSum_le V (fun i =>
        realMul_le_mul_of_nonneg_right (realSq_nonneg (d i))
          (realLe_trans hCapFloor (net.capBoundedBelow i))))
  have hPassNn : realZero ≤ᵣ
      cmoDot V d (fun i => realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)) :=
    realLe_trans
      (cmoFinSum_nonneg V (fun i => realMul_nonneg (net.nodalLeakNonneg i) (realSq_nonneg (d i))))
      (mnaPassiveCurrent_monotone_dissipation net u w)
  have hTerm2 : realZero ≤ᵣ
      realMul (realMul cmoHalf h)
        (cmoDot V d (fun i => realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))) :=
    realMul_nonneg (realMul_nonneg cmoHalf_nonneg hh) hPassNn
  exact realLe_congr (realAdd_zero _) (realEquiv_symm hDotEq) (realAdd_le_add hTerm1 hTerm2)

private theorem cmoStiffResidual_l2_lipSq {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {h lipF : CauchyReal} (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (srcMid uPrev u w : Fin V → CauchyReal) :
    let d : Fin V → CauchyReal := fun i => realSub (u i) (w i)
    let dG : Fin V → CauchyReal := fun i =>
      realSub (cmoStiffResidual net h srcMid uPrev u i) (cmoStiffResidual net h srcMid uPrev w i)
    cmoDot V dG dG ≤ᵣ realMul (realOfNat (cmoStiffGainSqNat net h lipF + 1)) (cmoDot V d d) := by
  intro d dG
  let capM := cmoFinNatMax V (fun i => realBound (net.cap i))
  let hM := realBound h
  let lM := realBound lipF
  have hDotNn : realZero ≤ᵣ cmoDot V d d := cmoFinSum_nonneg V (fun i => realSq_nonneg (d i))
  let r := realSqrt (cmoDot V d d) hDotNn
  have hrNn : realZero ≤ᵣ r := realSqrt_nonneg (cmoDot V d d) hDotNn
  have hrSq : realMul r r ≈ᵣ cmoDot V d d := realSqrt_mul_self (cmoDot V d d) hDotNn
  have hAbsLeR : ∀ j : Fin V, realAbs (d j) ≤ᵣ r := fun j =>
    cmo_realAbs_le_of_sq_le hrNn
      (realLe_congr (realEquiv_refl _) (realEquiv_symm hrSq)
        (cmoFinSum_single_le V j (fun k => realSq_nonneg (d k))))
  have hEachSq : ∀ i : Fin V,
      realMul (dG i) (dG i) ≤ᵣ
        realAdd
          (realMul (realOfNat (2 * capM * capM)) (realMul (d i) (d i)))
          (realMul (realOfNat (hM * hM * lM * lM)) (cmoDot V d d)) := by
    intro i
    let a := realMul (net.cap i) (d i)
    let b := realMul (realMul cmoHalf h) (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))
    have hDiffNode : dG i ≈ᵣ realAdd a b :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun k => match k with
          | 0 => (net.cap i).seq n | 1 => (u i).seq n | 2 => (w i).seq n | 3 => (uPrev i).seq n
          | 4 => cmoHalf.seq n | 5 => h.seq n
          | 6 => (mnaPassiveCurrent net u i).seq n | 7 => (mnaPassiveCurrent net w i).seq n
          | _ => (srcMid i).seq n)
          (.sub
            (.add (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 3)))
                  (.mul (.mul (cmoPVar 4) (cmoPVar 5)) (.sub (cmoPVar 6) (cmoPVar 8))))
            (.add (.mul (cmoPVar 0) (.sub (cmoPVar 2) (cmoPVar 3)))
                  (.mul (.mul (cmoPVar 4) (cmoPVar 5)) (.sub (cmoPVar 7) (cmoPVar 8)))))
          (.add (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 2)))
                (.mul (.mul (cmoPVar 4) (cmoPVar 5)) (.sub (cmoPVar 6) (cmoPVar 7)))) rfl)
    have hCapSq : realMul (net.cap i) (net.cap i) ≤ᵣ realMul (realOfNat capM) (realOfNat capM) := by
      have hAbsCap : realAbs (net.cap i) ≤ᵣ realOfNat capM :=
        realLe_trans (realAbs_le_realBound (net.cap i))
          (cmo_realOfNat_le_mono (cmo_le_finNatMax V (fun j => realBound (net.cap j)) i))
      exact realLe_congr (cmo_abs_sq_eq_sq (net.cap i))
        (realEquiv_refl _) (cmo_sq_le_sq_of_nonneg (realAbs_nonneg _) hAbsCap)
    have hPart1 : realMul cmoTwo (realMul a a) ≤ᵣ
        realMul (realOfNat (2 * capM * capM)) (realMul (d i) (d i)) := by
      have hA : realMul cmoTwo (realMul a a) ≈ᵣ
          realMul (realMul cmoTwo (realMul (net.cap i) (net.cap i))) (realMul (d i) (d i)) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun k => match k with
            | 0 => cmoTwo.seq n | 1 => (net.cap i).seq n | _ => (d i).seq n)
            (.mul (cmoPVar 0) (.mul (.mul (cmoPVar 1) (cmoPVar 2)) (.mul (cmoPVar 1) (cmoPVar 2))))
            (.mul (.mul (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 1))) (.mul (cmoPVar 2) (cmoPVar 2))) rfl)
      have hNat2C : realMul cmoTwo (realMul (realOfNat capM) (realOfNat capM)) ≈ᵣ
          realOfNat (2 * capM * capM) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
          change (1 + 1) * (ratNatCast capM * ratNatCast capM) = ratNatCast (2 * capM * capM)
          have h2 : (1 + 1 : FieldLeanRat) = ratNatCast 2 := by
            rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_zero, zero_add]
          rw [h2, ratNatCast_mul, ratNatCast_mul, mul_assoc])
      exact realLe_congr (realEquiv_symm hA) (realMul_congr hNat2C (realEquiv_refl _))
        (realMul_le_mul_of_nonneg_right (realSq_nonneg (d i))
          (realMul_le_mul_of_nonneg_left cmoTwo_nonneg hCapSq))
    have hFLipSq : realMul (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))
        (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)) ≤ᵣ
        realMul (realOfNat (lM * lM)) (cmoDot V d d) := by
      have hF1 := hLip.lipBound u w r hrNn hAbsLeR i
      have hF2 : realAbs (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)) ≤ᵣ
          realMul (realOfNat lM) r :=
        realLe_trans hF1 (realMul_le_mul_of_nonneg_right hrNn
          (realLe_trans (cmo_self_le_abs lipF) (realAbs_le_realBound lipF)))
      have hSq1 := cmo_sq_le_sq_of_nonneg (realAbs_nonneg _) hF2
      have hLhsEq : realMul (realAbs (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)))
          (realAbs (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))) ≈ᵣ
          realMul (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))
            (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)) :=
        cmo_abs_sq_eq_sq _
      have hSwap : realMul (realMul (realOfNat lM) r) (realMul (realOfNat lM) r) ≈ᵣ
          realMul (realMul (realOfNat lM) (realOfNat lM)) (realMul r r) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun k => match k with | 0 => ratNatCast lM | _ => r.seq n)
            (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 0) (cmoPVar 1)))
            (.mul (.mul (cmoPVar 0) (cmoPVar 0)) (.mul (cmoPVar 1) (cmoPVar 1))) rfl)
      have hRhsEq : realMul (realMul (realOfNat lM) r) (realMul (realOfNat lM) r) ≈ᵣ
          realMul (realOfNat (lM * lM)) (cmoDot V d d) :=
        realEquiv_trans hSwap
          (realMul_congr
            (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => (ratNatCast_mul lM lM).symm))
            hrSq)
      exact realLe_congr hLhsEq hRhsEq hSq1
    have hHSq : realMul h h ≤ᵣ realOfNat (hM * hM) := by
      have h1 := cmo_sq_le_sq_of_nonneg (realAbs_nonneg h) (realAbs_le_realBound h)
      exact realLe_congr (cmo_abs_sq_eq_sq h)
        (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => (ratNatCast_mul hM hM).symm)) h1
    have hPart2 : realMul cmoTwo (realMul b b) ≤ᵣ
        realMul (realOfNat (hM * hM * lM * lM)) (cmoDot V d d) := by
      have hB1 : realMul cmoTwo (realMul b b) ≈ᵣ
          realMul (realMul (realMul cmoTwo cmoHalf) cmoHalf)
            (realMul (realMul h h)
              (realMul (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))
                (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)))) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun k => match k with
            | 0 => cmoTwo.seq n | 1 => cmoHalf.seq n | 2 => h.seq n
            | _ => (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)).seq n)
            (.mul (cmoPVar 0) (.mul (.mul (.mul (cmoPVar 1) (cmoPVar 2)) (cmoPVar 3))
                                    (.mul (.mul (cmoPVar 1) (cmoPVar 2)) (cmoPVar 3))))
            (.mul (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (cmoPVar 1))
                  (.mul (.mul (cmoPVar 2) (cmoPVar 2)) (.mul (cmoPVar 3) (cmoPVar 3)))) rfl)
      have hB : realMul cmoTwo (realMul b b) ≈ᵣ
          realMul cmoHalf (realMul (realMul h h)
            (realMul (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))
              (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i)))) :=
        realEquiv_trans hB1
          (realMul_congr
            (realEquiv_trans (realMul_congr cmoTwo_mul_half (realEquiv_refl cmoHalf)) (realOne_mul cmoHalf))
            (realEquiv_refl _))
      have hHalfLe1 : cmoHalf ≤ᵣ realOne := cmo_half_le_one
      have hProd1 : realMul (realMul h h)
          (realMul (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))
            (realSub (mnaPassiveCurrent net u i) (mnaPassiveCurrent net w i))) ≤ᵣ
          realMul (realOfNat (hM * hM)) (realMul (realOfNat (lM * lM)) (cmoDot V d d)) :=
        realLe_trans
          (realMul_le_mul_of_nonneg_left (realSq_nonneg h) hFLipSq)
          (realMul_le_mul_of_nonneg_right
            (realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _) hDotNn) hHSq)
      have hProd2 : realMul cmoHalf (realMul (realOfNat (hM * hM)) (realMul (realOfNat (lM * lM)) (cmoDot V d d))) ≤ᵣ
          realMul realOne (realMul (realOfNat (hM * hM)) (realMul (realOfNat (lM * lM)) (cmoDot V d d))) :=
        realMul_le_mul_of_nonneg_right
          (realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _)
            (realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _) hDotNn)) hHalfLe1
      have hNatHL : realMul realOne (realMul (realOfNat (hM * hM)) (realMul (realOfNat (lM * lM)) (cmoDot V d d))) ≈ᵣ
          realMul (realOfNat (hM * hM * lM * lM)) (cmoDot V d d) :=
        realEquiv_trans (realOne_mul _)
          (realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
            (realMul_congr (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
              change ratNatCast (hM * hM) * ratNatCast (lM * lM) = ratNatCast (hM * hM * lM * lM)
              rw [ratNatCast_mul, ratNatCast_mul, ratNatCast_mul, ratNatCast_mul, ratNatCast_mul]
              exact cmo_poly_seq_eq (fun k => match k with | 0 => ratNatCast hM | _ => ratNatCast lM)
                (.mul (.mul (cmoPVar 0) (cmoPVar 0)) (.mul (cmoPVar 1) (cmoPVar 1)))
                (.mul (.mul (.mul (cmoPVar 0) (cmoPVar 0)) (cmoPVar 1)) (cmoPVar 1)) rfl)) (realEquiv_refl _)))
      exact realLe_congr (realEquiv_symm hB) hNatHL
        (realLe_trans (realMul_le_mul_of_nonneg_left cmoHalf_nonneg hProd1) hProd2)
    exact realLe_trans
      (realLe_congr (realMul_congr (realEquiv_symm hDiffNode) (realEquiv_symm hDiffNode)) (realEquiv_refl _)
        (cmo_add_sq_le_two_sq a b))
      (realAdd_le_add hPart1 hPart2)
  have hSum := cmoFinSum_le V hEachSq
  have hRhsSum :
      cmoFinSum V (fun i =>
        realAdd (realMul (realOfNat (2 * capM * capM)) (realMul (d i) (d i)))
          (realMul (realOfNat (hM * hM * lM * lM)) (cmoDot V d d))) ≈ᵣ
      realMul (realOfNat (cmoStiffGainSqNat net h lipF)) (cmoDot V d d) := by
    have h1 := cmoFinSum_add V
      (fun i => realMul (realOfNat (2 * capM * capM)) (realMul (d i) (d i)))
      (fun _ => realMul (realOfNat (hM * hM * lM * lM)) (cmoDot V d d))
    have h2 := cmoFinSum_scale V (realOfNat (2 * capM * capM)) (fun i => realMul (d i) (d i))
    have h3 := cmoFinSum_const V (realMul (realOfNat (hM * hM * lM * lM)) (cmoDot V d d))
    refine realEquiv_trans h1 (realEquiv_trans (realAdd_congr h2 h3) ?_)
    exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n => by
      change ratNatCast (2 * capM * capM) * (cmoDot V d d).seq n +
          ratNatCast V * (ratNatCast (hM * hM * lM * lM) * (cmoDot V d d).seq n) =
        ratNatCast (2 * capM * capM + V * hM * hM * lM * lM) * (cmoDot V d d).seq n
      rw [ratNatCast_add, ratNatCast_mul (hM * hM * lM), ratNatCast_mul (hM * hM), ratNatCast_mul hM,
          ratNatCast_mul (V * hM * hM * lM), ratNatCast_mul (V * hM * hM), ratNatCast_mul (V * hM),
          ratNatCast_mul V]
      exact cmo_poly_seq_eq (fun k => match k with
        | 0 => ratNatCast (2 * capM * capM) | 1 => ratNatCast V | 2 => ratNatCast hM
        | 3 => ratNatCast lM | _ => (cmoDot V d d).seq n)
        (.add (.mul (cmoPVar 0) (cmoPVar 4))
              (.mul (cmoPVar 1) (.mul (.mul (.mul (.mul (cmoPVar 2) (cmoPVar 2)) (cmoPVar 3)) (cmoPVar 3)) (cmoPVar 4))))
        (.mul (.add (cmoPVar 0) (.mul (.mul (.mul (.mul (cmoPVar 1) (cmoPVar 2)) (cmoPVar 2)) (cmoPVar 3)) (cmoPVar 3))) (cmoPVar 4)) rfl)
  exact realLe_trans (realLe_congr (realEquiv_refl _) hRhsSum hSum)
    (realMul_le_mul_of_nonneg_right hDotNn (cmo_realOfNat_le_mono (Nat.le_succ _)))

private theorem cmoStiffDampStep_l2_contraction {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (srcMid uPrev u w : Fin V → CauchyReal) :
    let S := cmoStiffDampStep net hCapPos h lipF srcMid uPrev
    let Q := cmoStiffQ net hCapPos h lipF
    cmoDot V (fun i => realSub (S u i) (S w i)) (fun i => realSub (S u i) (S w i)) ≤ᵣ
      realMul (realOfRat (1 - invSucc Q))
        (cmoDot V (fun i => realSub (u i) (w i)) (fun i => realSub (u i) (w i))) := by
  intro S Q
  let d : Fin V → CauchyReal := fun i => realSub (u i) (w i)
  let dG : Fin V → CauchyReal := fun i =>
    realSub (cmoStiffResidual net h srcMid uPrev u i) (cmoStiffResidual net h srcMid uPrev w i)
  let θ := cmoStiffTheta net hCapPos h lipF
  let θDen := cmoStiffThetaDen net hCapPos h lipF
  let MG := cmoStiffGainSqNat net h lipF + 1
  have hDiffS : ∀ i : Fin V, realSub (S u i) (S w i) ≈ᵣ realSub (d i) (realMul θ (dG i)) := fun i =>
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with
        | 0 => (u i).seq n | 1 => (w i).seq n | 2 => θ.seq n
        | 3 => (cmoStiffResidual net h srcMid uPrev u i).seq n
        | _ => (cmoStiffResidual net h srcMid uPrev w i).seq n)
        (.sub (.sub (cmoPVar 0) (.mul (cmoPVar 2) (cmoPVar 3)))
              (.sub (cmoPVar 1) (.mul (cmoPVar 2) (cmoPVar 4))))
        (.sub (.sub (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 2) (.sub (cmoPVar 3) (cmoPVar 4)))) rfl)
  have hExpand :
      cmoDot V (fun i => realSub (S u i) (S w i)) (fun i => realSub (S u i) (S w i)) ≈ᵣ
      realAdd
        (realSub (cmoDot V d d) (realMul (realMul cmoTwo θ) (cmoDot V d dG)))
        (realMul (realMul θ θ) (cmoDot V dG dG)) := by
    unfold cmoDot
    have hNode : ∀ i : Fin V,
        realMul (realSub (S u i) (S w i)) (realSub (S u i) (S w i)) ≈ᵣ
        realAdd
          (realSub (realMul (d i) (d i)) (realMul (realMul cmoTwo θ) (realMul (d i) (dG i))))
          (realMul (realMul θ θ) (realMul (dG i) (dG i))) := by
      intro i
      have hPoly :
          realMul (realSub (d i) (realMul θ (dG i))) (realSub (d i) (realMul θ (dG i))) ≈ᵣ
          realAdd
            (realSub (realMul (d i) (d i)) (realMul (realMul cmoTwo θ) (realMul (d i) (dG i))))
            (realMul (realMul θ θ) (realMul (dG i) (dG i))) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun r => match r with
            | 0 => (d i).seq n | 1 => θ.seq n | _ => (dG i).seq n)
            (.mul (.sub (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 2)))
                  (.sub (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 2))))
            (.add (.sub (.mul (cmoPVar 0) (cmoPVar 0))
                        (.mul (.mul cmoPTwo (cmoPVar 1)) (.mul (cmoPVar 0) (cmoPVar 2))))
                  (.mul (.mul (cmoPVar 1) (cmoPVar 1)) (.mul (cmoPVar 2) (cmoPVar 2)))) rfl)
      exact realEquiv_trans (realMul_congr (hDiffS i) (hDiffS i)) hPoly
    have h1 := cmoFinSum_congr V hNode
    refine realEquiv_trans h1 (realEquiv_trans (cmoFinSum_add V _ _) (realAdd_congr ?_ ?_))
    · refine realEquiv_trans (cmoFinSum_sub V _ _)
        (realSub_congr (realEquiv_refl _) (cmoFinSum_scale V _ _))
    · exact cmoFinSum_scale V _ _
  have hMono := cmoStiffResidual_strong_monotone net hCapPos hh srcMid uPrev u w
  have hLipSq := cmoStiffResidual_l2_lipSq net (h := h) hLip srcMid uPrev u w
  have hThetaNn : realZero ≤ᵣ θ := realOfRat_invSucc_nonneg θDen
  have h2θNn : realZero ≤ᵣ realMul cmoTwo θ := realMul_nonneg cmoTwo_nonneg hThetaNn
  have hNegTerm :
      realNeg (realMul (realMul cmoTwo θ) (cmoDot V d dG)) ≤ᵣ
      realNeg (realMul (realMul cmoTwo θ) (realMul (realOfRat (invSucc hCapPos.idx)) (cmoDot V d d))) :=
    _root_.AxiomaticCircuits.shared_776_realLe_neg_of_le (realMul_le_mul_of_nonneg_left h2θNn hMono)
  have hSubBound :
      realSub (cmoDot V d d) (realMul (realMul cmoTwo θ) (cmoDot V d dG)) ≤ᵣ
      realSub (cmoDot V d d)
        (realMul (realMul cmoTwo θ) (realMul (realOfRat (invSucc hCapPos.idx)) (cmoDot V d d))) :=
    realLe_congr (realEquiv_symm (realSub_eq_add_neg _ _)) (realEquiv_symm (realSub_eq_add_neg _ _))
      (realAdd_le_add (realLe_refl _) hNegTerm)
  have hSqBound :
      realMul (realMul θ θ) (cmoDot V dG dG) ≤ᵣ
      realMul (realMul θ θ) (realMul (realOfNat MG) (cmoDot V d d)) :=
    realMul_le_mul_of_nonneg_left (realMul_nonneg hThetaNn hThetaNn) hLipSq
  have hRatCoeff :
      realAdd
        (realSub (cmoDot V d d)
          (realMul (realMul cmoTwo θ) (realMul (realOfRat (invSucc hCapPos.idx)) (cmoDot V d d))))
        (realMul (realMul θ θ) (realMul (realOfNat MG) (cmoDot V d d))) ≈ᵣ
      realMul (realOfRat (1 - invSucc Q)) (cmoDot V d d) := by
    have hPosC : 0 < hCapPos.idx + 1 := Nat.succ_pos hCapPos.idx
    have hPosMG : 0 < MG := Nat.succ_pos _
    have hThetaDenSucc : θDen + 1 = (hCapPos.idx + 1) * MG := by
      show ((hCapPos.idx + 1) * MG - 1) + 1 = (hCapPos.idx + 1) * MG
      generalize hEqN : (hCapPos.idx + 1) * MG = n
      have hn : 0 < n := by rw [← hEqN]; exact Nat.mul_pos hPosC hPosMG
      cases n with
      | zero => nomatch hn
      | succ k => rfl
    have hQSucc : Q + 1 = (hCapPos.idx + 1) * (hCapPos.idx + 1) * MG := by
      show ((hCapPos.idx + 1) * (hCapPos.idx + 1) * MG - 1) + 1 = (hCapPos.idx + 1) * (hCapPos.idx + 1) * MG
      generalize hEqN : (hCapPos.idx + 1) * (hCapPos.idx + 1) * MG = n
      have hn : 0 < n := by rw [← hEqN]; exact Nat.mul_pos (Nat.mul_pos hPosC hPosC) hPosMG
      cases n with
      | zero => nomatch hn
      | succ k => rfl
    have hScalar :
        (1 : FieldLeanRat) - (1 + 1) * invSucc θDen * invSucc hCapPos.idx +
          (invSucc θDen * invSucc θDen) * ratNatCast MG =
        1 - invSucc Q := by
      have hneT : ratNatCast (θDen + 1) ≠ (0 : FieldLeanRat) := ratNatCast_ne_zero θDen
      have hneC : ratNatCast (hCapPos.idx + 1) ≠ (0 : FieldLeanRat) := ratNatCast_ne_zero hCapPos.idx
      have hneQ : ratNatCast (Q + 1) ≠ (0 : FieldLeanRat) := ratNatCast_ne_zero Q
      have hEq1 : invSucc θDen * invSucc hCapPos.idx = invSucc Q := by
        rw [invSucc_eq_inv θDen, invSucc_eq_inv hCapPos.idx, invSucc_eq_inv Q]
        have hRatQ1 : ratNatCast (Q + 1) = ratNatCast (θDen + 1) * ratNatCast (hCapPos.idx + 1) := by
          rw [hQSucc, hThetaDenSucc, ratNatCast_mul, ratNatCast_mul, ratNatCast_mul]
          exact cmo_poly_seq_eq (fun r => match r with
            | 0 => ratNatCast (hCapPos.idx + 1) | _ => ratNatCast MG)
            (.mul (.mul (cmoPVar 0) (cmoPVar 0)) (cmoPVar 1))
            (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (cmoPVar 0)) rfl
        have hMul : (inv (ratNatCast (θDen + 1)) * inv (ratNatCast (hCapPos.idx + 1))) *
            ratNatCast (Q + 1) = 1 := by
          rw [hRatQ1]
          calc
            (inv (ratNatCast (θDen + 1)) * inv (ratNatCast (hCapPos.idx + 1))) *
                (ratNatCast (θDen + 1) * ratNatCast (hCapPos.idx + 1))
              = (ratNatCast (θDen + 1) * inv (ratNatCast (θDen + 1))) *
                (ratNatCast (hCapPos.idx + 1) * inv (ratNatCast (hCapPos.idx + 1))) :=
                cmo_poly_seq_eq (fun r => match r with
                  | 0 => inv (ratNatCast (θDen + 1)) | 1 => inv (ratNatCast (hCapPos.idx + 1))
                  | 2 => ratNatCast (θDen + 1) | _ => ratNatCast (hCapPos.idx + 1))
                  (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 2) (cmoPVar 3)))
                  (.mul (.mul (cmoPVar 2) (cmoPVar 0)) (.mul (cmoPVar 3) (cmoPVar 1))) rfl
            _ = 1 * 1 := by rw [mul_inv_cancel hneT, mul_inv_cancel hneC]
            _ = 1 := mul_one 1
        have hRes := congrArg (fun z => z * inv (ratNatCast (Q + 1))) hMul
        dsimp only [] at hRes
        rwa [mul_assoc, mul_inv_cancel hneQ, mul_one, one_mul] at hRes
      have hEq2 : (invSucc θDen * invSucc θDen) * ratNatCast MG = invSucc Q := by
        rw [invSucc_eq_inv θDen, invSucc_eq_inv Q]
        have hMul : ((inv (ratNatCast (θDen + 1)) * inv (ratNatCast (θDen + 1))) * ratNatCast MG) *
            ratNatCast (Q + 1) = 1 := by
          have hRatQ : ratNatCast MG * ratNatCast (Q + 1) =
              ratNatCast (θDen + 1) * ratNatCast (θDen + 1) := by
            rw [hThetaDenSucc, hQSucc, ratNatCast_mul, ratNatCast_mul, ratNatCast_mul]
            exact cmo_poly_seq_eq (fun r => match r with
              | 0 => ratNatCast (hCapPos.idx + 1) | _ => ratNatCast MG)
              (.mul (cmoPVar 1) (.mul (.mul (cmoPVar 0) (cmoPVar 0)) (cmoPVar 1)))
              (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 0) (cmoPVar 1))) rfl
          calc
            ((inv (ratNatCast (θDen + 1)) * inv (ratNatCast (θDen + 1))) * ratNatCast MG) *
                ratNatCast (Q + 1)
              = (inv (ratNatCast (θDen + 1)) * inv (ratNatCast (θDen + 1))) *
                (ratNatCast MG * ratNatCast (Q + 1)) := by rw [mul_assoc]
            _ = (inv (ratNatCast (θDen + 1)) * inv (ratNatCast (θDen + 1))) *
                (ratNatCast (θDen + 1) * ratNatCast (θDen + 1)) := by rw [hRatQ]
            _ = (ratNatCast (θDen + 1) * inv (ratNatCast (θDen + 1))) *
                (ratNatCast (θDen + 1) * inv (ratNatCast (θDen + 1))) :=
                cmo_poly_seq_eq (fun r => match r with
                  | 0 => inv (ratNatCast (θDen + 1)) | _ => ratNatCast (θDen + 1))
                  (.mul (.mul (cmoPVar 0) (cmoPVar 0)) (.mul (cmoPVar 1) (cmoPVar 1)))
                  (.mul (.mul (cmoPVar 1) (cmoPVar 0)) (.mul (cmoPVar 1) (cmoPVar 0))) rfl
            _ = 1 * 1 := by rw [mul_inv_cancel hneT]
            _ = 1 := mul_one 1
        have hRes := congrArg (fun z => z * inv (ratNatCast (Q + 1))) hMul
        dsimp only [] at hRes
        rwa [mul_assoc, mul_inv_cancel hneQ, mul_one, one_mul] at hRes
      rw [mul_assoc (1 + 1 : FieldLeanRat), hEq1, hEq2]
      exact cmo_poly_seq_eq (fun _ => invSucc Q)
        (.add (.sub cmoPOne (.mul cmoPTwo (cmoPVar 0))) (cmoPVar 0))
        (.sub cmoPOne (cmoPVar 0)) rfl
    exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n => by
      change ((cmoDot V d d).seq n - ((1 + 1) * invSucc θDen) * (invSucc hCapPos.idx * (cmoDot V d d).seq n)) +
          (invSucc θDen * invSucc θDen) * (ratNatCast MG * (cmoDot V d d).seq n) =
        (1 - invSucc Q) * (cmoDot V d d).seq n
      have hFact := cmo_poly_seq_eq (fun r => match r with
        | 0 => (cmoDot V d d).seq n | 1 => invSucc θDen | 2 => invSucc hCapPos.idx | _ => ratNatCast MG)
        (.add (.sub (cmoPVar 0) (.mul (.mul cmoPTwo (cmoPVar 1)) (.mul (cmoPVar 2) (cmoPVar 0))))
              (.mul (.mul (cmoPVar 1) (cmoPVar 1)) (.mul (cmoPVar 3) (cmoPVar 0))))
        (.mul (.add (.sub cmoPOne (.mul (.mul cmoPTwo (cmoPVar 1)) (cmoPVar 2)))
                    (.mul (.mul (cmoPVar 1) (cmoPVar 1)) (cmoPVar 3))) (cmoPVar 0)) rfl
      exact Eq.trans hFact (congrArg (fun z => z * (cmoDot V d d).seq n) hScalar))
  exact realLe_congr (realEquiv_symm hExpand) hRatCoeff (realAdd_le_add hSubBound hSqBound)

private theorem cmoStiffIterS_l2_contraction {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (srcMid uPrev u w : Fin V → CauchyReal) :
    ∀ k : Nat,
      let Sk := cmoStiffIterS net hCapPos h lipF srcMid uPrev k
      let Q := cmoStiffQ net hCapPos h lipF
      cmoDot V (fun i => realSub (Sk u i) (Sk w i)) (fun i => realSub (Sk u i) (Sk w i)) ≤ᵣ
        realMul (realOfRat (cmoRatPow (1 - invSucc Q) k))
          (cmoDot V (fun i => realSub (u i) (w i)) (fun i => realSub (u i) (w i)))
  | 0 => realLe_of_equiv (realEquiv_symm (realOne_mul _))
  | k + 1 => by
      let Q := cmoStiffQ net hCapPos h lipF
      let Sk := cmoStiffIterS net hCapPos h lipF srcMid uPrev k
      have hStep := cmoStiffDampStep_l2_contraction net hCapPos hh hLip srcMid uPrev (Sk u) (Sk w)
      have hIH := cmoStiffIterS_l2_contraction net hCapPos hh hLip srcMid uPrev u w k
      have h1mrNn : (0 : FieldLeanRat) ≤ 1 - invSucc Q := by
        have h1 : invSucc Q ≤ invSucc 0 := invSucc_le_invSucc (Nat.zero_le Q)
        have h0 : invSucc 0 = (1 : FieldLeanRat) := by decide
        rw [h0] at h1
        have h' := ord_add_le_add_right h1 (-(invSucc Q))
        change invSucc Q + (-(invSucc Q)) ≤ 1 + (-(invSucc Q)) at h'
        rwa [add_neg_cancel, ← sub_eq_add_neg] at h'
      have hFacNn : realZero ≤ᵣ realOfRat (1 - invSucc Q) := (realOfRat_le_iff _ _).mpr h1mrNn
      have hChain := realLe_trans hStep (realMul_le_mul_of_nonneg_left hFacNn hIH)
      have hAssoc :
          realMul (realOfRat (1 - invSucc Q))
            (realMul (realOfRat (cmoRatPow (1 - invSucc Q) k))
              (cmoDot V (fun i => realSub (u i) (w i)) (fun i => realSub (u i) (w i)))) ≈ᵣ
          realMul (realOfRat (cmoRatPow (1 - invSucc Q) (k + 1)))
            (cmoDot V (fun i => realSub (u i) (w i)) (fun i => realSub (u i) (w i))) :=
        realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
          (realMul_congr (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => rfl))
            (realEquiv_refl _))
      exact realLe_congr (realEquiv_refl _) hAssoc hChain

private theorem cmoStiffMacroStep_quarter_contraction {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (srcMid uPrev u w : Fin V → CauchyReal) :
    let T := cmoStiffMacroStep net hCapPos h lipF srcMid uPrev
    cmoDot V (fun i => realSub (T u i) (T w i)) (fun i => realSub (T u i) (T w i)) ≤ᵣ
      realMul cmoQuarter
        (cmoDot V (fun i => realSub (u i) (w i)) (fun i => realSub (u i) (w i))) := by
  intro T
  let Q := cmoStiffQ net hCapPos h lipF
  have h1 := cmoStiffIterS_l2_contraction net hCapPos hh hLip srcMid uPrev u w (3 * (Q + 1))
  have hDotNn : realZero ≤ᵣ cmoDot V (fun i => realSub (u i) (w i)) (fun i => realSub (u i) (w i)) :=
    cmoFinSum_nonneg V (fun i => realSq_nonneg _)
  have hQtrLe : realOfRat (cmoRatPow (1 - invSucc Q) (3 * (Q + 1))) ≤ᵣ cmoQuarter :=
    realLe_congr (realEquiv_refl _) (realEquiv_symm cmoQuarter_eq_invSucc3)
      ((realOfRat_le_iff _ _).mpr (cmoRatPow_one_sub_inv_le_quarter Q))
  exact realLe_trans h1 (realMul_le_mul_of_nonneg_right hDotNn hQtrLe)

private theorem cmoStiffIterS_comm_step {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    (h lipF : CauchyReal) (srcMid uPrev : Fin V → CauchyReal) :
    ∀ (k : Nat) (w : Fin V → CauchyReal),
      cmoStiffIterS net hCapPos h lipF srcMid uPrev k
        (cmoStiffDampStep net hCapPos h lipF srcMid uPrev w) =
      cmoStiffDampStep net hCapPos h lipF srcMid uPrev
        (cmoStiffIterS net hCapPos h lipF srcMid uPrev k w)
  | 0, _ => rfl
  | k + 1, w =>
      congrArg (cmoStiffDampStep net hCapPos h lipF srcMid uPrev)
        (cmoStiffIterS_comm_step net hCapPos h lipF srcMid uPrev k w)

/-- Initial `l^2` macro-step displacement bound `D0 ≥ 1` (`‖T(uPrev) - uPrev‖₂² ≤ D0 ≤ D0²`). -/
def cmoStiffInitDispBound {V E : Nat} (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower) (h lipF : CauchyReal)
    (srcMid uPrev : Fin V → CauchyReal) : Nat :=
  let u1 := cmoStiffMacroStep net hCapPos h lipF srcMid uPrev uPrev
  realBound (cmoDot V (fun i => realSub (u1 i) (uPrev i)) (fun i => realSub (u1 i) (uPrev i))) + 1

/-- Explicit Cauchy modulus for `cmoStiffMacroIter` feeding `realLim`. -/
def cmoStiffCauchyModulus {V E : Nat} (net : ContinuumMnaNetwork V E)
    (hCapPos : RealPos net.capLower) (h lipF : CauchyReal)
    (srcMid uPrev : Fin V → CauchyReal) (k : Nat) : Nat :=
  let D0 := cmoStiffInitDispBound net hCapPos h lipF srcMid uPrev
  (D0 + D0 + 1) * (k + 1) - 1

private theorem cmoStiffMacroIter_step_sq_le {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (srcMid uPrev : Fin V → CauchyReal) :
    ∀ m : Nat,
      let xm := cmoStiffMacroIter net hCapPos h lipF srcMid uPrev m
      let xm1 := cmoStiffMacroIter net hCapPos h lipF srcMid uPrev (m + 1)
      let D0 := cmoStiffInitDispBound net hCapPos h lipF srcMid uPrev
      let B := realMul (cmoHalfPow m) (realOfNat D0)
      cmoDot V (fun i => realSub (xm1 i) (xm i)) (fun i => realSub (xm1 i) (xm i)) ≤ᵣ
        realMul B B
  | 0 => by
      let u1 := cmoStiffMacroStep net hCapPos h lipF srcMid uPrev uPrev
      let D0 := cmoStiffInitDispBound net hCapPos h lipF srcMid uPrev
      have hDotLe :
          cmoDot V (fun i => realSub (u1 i) (uPrev i)) (fun i => realSub (u1 i) (uPrev i)) ≤ᵣ
          realOfNat D0 :=
        realLe_trans
          (realLe_trans (cmo_self_le_abs _) (realAbs_le_realBound _))
          (cmo_realOfNat_le_mono (Nat.le_succ _))
      have hD0LeSq : realOfNat D0 ≤ᵣ realMul (realMul realOne (realOfNat D0)) (realMul realOne (realOfNat D0)) := by
        have hNat : D0 ≤ D0 * D0 := by
          have h1 : 1 ≤ D0 := Nat.succ_le_succ (Nat.zero_le _)
          have h2 := Nat.mul_le_mul_left D0 h1
          rwa [Nat.mul_one] at h2
        have hEq : realMul (realMul realOne (realOfNat D0)) (realMul realOne (realOfNat D0)) ≈ᵣ
            realOfNat (D0 * D0) :=
          realEquiv_trans (realMul_congr (realOne_mul _) (realOne_mul _))
            (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => (ratNatCast_mul D0 D0).symm))
        exact realLe_congr (realEquiv_refl _) (realEquiv_symm hEq) (cmo_realOfNat_le_mono hNat)
      exact realLe_trans hDotLe hD0LeSq
  | m + 1 => by
      let D0 := cmoStiffInitDispBound net hCapPos h lipF srcMid uPrev
      let xm := cmoStiffMacroIter net hCapPos h lipF srcMid uPrev m
      let xm1 := cmoStiffMacroIter net hCapPos h lipF srcMid uPrev (m + 1)
      have hContr := cmoStiffMacroStep_quarter_contraction net hCapPos hh hLip srcMid uPrev xm1 xm
      have hIH := cmoStiffMacroIter_step_sq_le net hCapPos hh hLip srcMid uPrev m
      have hQtrNn : realZero ≤ᵣ cmoQuarter := cmoQuarter_nonneg
      have hStep := realLe_trans hContr (realMul_le_mul_of_nonneg_left hQtrNn hIH)
      have hQtrEq :
          realMul cmoQuarter (realMul (realMul (cmoHalfPow m) (realOfNat D0))
            (realMul (cmoHalfPow m) (realOfNat D0))) ≈ᵣ
          realMul (realMul (cmoHalfPow (m + 1)) (realOfNat D0))
            (realMul (cmoHalfPow (m + 1)) (realOfNat D0)) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun r => match r with
            | 0 => cmoHalf.seq n | 1 => (cmoHalfPow m).seq n | _ => ratNatCast D0)
            (.mul (.mul (cmoPVar 0) (cmoPVar 0))
                  (.mul (.mul (cmoPVar 1) (cmoPVar 2)) (.mul (cmoPVar 1) (cmoPVar 2))))
            (.mul (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (cmoPVar 2))
                  (.mul (.mul (cmoPVar 0) (cmoPVar 1)) (cmoPVar 2))) rfl)
      exact realLe_congr (realEquiv_refl _) hQtrEq hStep

private theorem cmoStiffMacroIter_step_abs_le {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (srcMid uPrev : Fin V → CauchyReal) (m : Nat) (i : Fin V) :
    let xm := cmoStiffMacroIter net hCapPos h lipF srcMid uPrev m
    let xm1 := cmoStiffMacroIter net hCapPos h lipF srcMid uPrev (m + 1)
    let D0 := cmoStiffInitDispBound net hCapPos h lipF srcMid uPrev
    realAbs (realSub (xm1 i) (xm i)) ≤ᵣ realMul (cmoHalfPow m) (realOfNat D0) := by
  intro xm xm1 D0
  have hBNn : realZero ≤ᵣ realMul (cmoHalfPow m) (realOfNat D0) :=
    realMul_nonneg (cmoHalfPow_nonneg m) (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg D0)
  have hTermLe := cmoFinSum_single_le V i
    (f := fun k => realMul (realSub (xm1 k) (xm k)) (realSub (xm1 k) (xm k)))
    (fun k => realSq_nonneg _)
  exact cmo_realAbs_le_of_sq_le hBNn
    (realLe_trans hTermLe (cmoStiffMacroIter_step_sq_le net hCapPos hh hLip srcMid uPrev m))

private theorem cmoStiffMacroIter_telescope_diff {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (srcMid uPrev : Fin V → CauchyReal) (p : Nat) :
    ∀ (s : Nat) (i : Fin V),
      let D0 := cmoStiffInitDispBound net hCapPos h lipF srcMid uPrev
      realAbs (realSub
        (cmoStiffMacroIter net hCapPos h lipF srcMid uPrev (p + s) i)
        (cmoStiffMacroIter net hCapPos h lipF srcMid uPrev p i)) ≤ᵣ
      realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s))))
        (realOfNat D0)
  | 0, i => by
      let D0 := cmoStiffInitDispBound net hCapPos h lipF srcMid uPrev
      have hL : realAbs (realSub
          (cmoStiffMacroIter net hCapPos h lipF srcMid uPrev p i)
          (cmoStiffMacroIter net hCapPos h lipF srcMid uPrev p i)) ≈ᵣ realZero :=
        realEquiv_trans (realAbs_congr (realSub_self _)) realAbs_zero
      have hR : realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow p)))
          (realOfNat D0) ≈ᵣ realZero :=
        realEquiv_trans (realMul_congr (realSub_self _) (realEquiv_refl _)) (realMul_zero_left _)
      exact realLe_of_equiv (realEquiv_trans hL (realEquiv_symm hR))
  | s + 1, i => by
      let D0 := cmoStiffInitDispBound net hCapPos h lipF srcMid uPrev
      let xp := cmoStiffMacroIter net hCapPos h lipF srcMid uPrev p i
      let xps := cmoStiffMacroIter net hCapPos h lipF srcMid uPrev (p + s) i
      let xps1 := cmoStiffMacroIter net hCapPos h lipF srcMid uPrev (p + s + 1) i
      have hIH := cmoStiffMacroIter_telescope_diff net hCapPos hh hLip srcMid uPrev p s i
      have hStep := cmoStiffMacroIter_step_abs_le net hCapPos hh hLip srcMid uPrev (p + s) i
      have hSplit : realSub xps1 xp ≈ᵣ realAdd (realSub xps1 xps) (realSub xps xp) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun r => match r with | 0 => xp.seq n | 1 => xps.seq n | _ => xps1.seq n)
            (.sub (cmoPVar 2) (cmoPVar 0))
            (.add (.sub (cmoPVar 2) (cmoPVar 1)) (.sub (cmoPVar 1) (cmoPVar 0))) rfl)
      have hTri : realAbs (realSub xps1 xp) ≤ᵣ
          realAdd (realMul (cmoHalfPow (p + s)) (realOfNat D0))
            (realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s))))
              (realOfNat D0)) :=
        realLe_trans (realLe_of_equiv (realAbs_congr hSplit))
          (realLe_trans (realAbs_add_le _ _) (realAdd_le_add hStep hIH))
      have hTwoHalf : realMul cmoTwo (cmoHalfPow (p + s + 1)) ≈ᵣ cmoHalfPow (p + s) :=
        realEquiv_trans (realEquiv_symm (realMul_assoc cmoTwo cmoHalf (cmoHalfPow (p + s))))
          (realEquiv_trans (realMul_congr cmoTwo_mul_half (realEquiv_refl _)) (realOne_mul _))
      have hColl :
          realAdd (realMul (cmoHalfPow (p + s)) (realOfNat D0))
            (realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s))))
              (realOfNat D0)) ≈ᵣ
          realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (cmoHalfPow (p + s))) (realOfNat D0) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun r => match r with
            | 0 => (realMul cmoTwo (cmoHalfPow p)).seq n
            | 1 => (cmoHalfPow (p + s)).seq n
            | _ => (realOfNat D0).seq n)
            (.add (.mul (cmoPVar 1) (cmoPVar 2))
                  (.mul (.sub (cmoPVar 0) (.mul cmoPTwo (cmoPVar 1))) (cmoPVar 2)))
            (.mul (.sub (cmoPVar 0) (cmoPVar 1)) (cmoPVar 2)) rfl)
      have hRhsEq2 :
          realAdd (realMul (cmoHalfPow (p + s)) (realOfNat D0))
            (realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s))))
              (realOfNat D0)) ≈ᵣ
          realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s + 1))))
            (realOfNat D0) :=
        realEquiv_trans hColl
          (realMul_congr (realSub_congr (realEquiv_refl _) (realEquiv_symm hTwoHalf)) (realEquiv_refl _))
      exact realLe_congr (realEquiv_refl _) hRhsEq2 hTri

private theorem cmoStiffMacroIter_isCauchy {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (srcMid uPrev : Fin V → CauchyReal) (i : Fin V) :
    RealCauchySeq
      (fun m => cmoStiffMacroIter net hCapPos h lipF srcMid uPrev m i)
      (cmoStiffCauchyModulus net hCapPos h lipF srcMid uPrev) := by
  let D0 := cmoStiffInitDispBound net hCapPos h lipF srcMid uPrev
  let M := cmoStiffCauchyModulus net hCapPos h lipF srcMid uPrev
  have hTail : ∀ (k p s : Nat), M k ≤ p →
      realAbs (realSub
        (cmoStiffMacroIter net hCapPos h lipF srcMid uPrev (p + s) i)
        (cmoStiffMacroIter net hCapPos h lipF srcMid uPrev p i)) ≤ᵣ
      realOfRat (invSucc k) := by
    intro k p s hp
    have hTel := cmoStiffMacroIter_telescope_diff net hCapPos hh hLip srcMid uPrev p s i
    have hDropNn : realZero ≤ᵣ realMul (realMul cmoTwo (cmoHalfPow (p + s))) (realOfNat D0) :=
      realMul_nonneg (realMul_nonneg cmoTwo_nonneg (cmoHalfPow_nonneg (p + s)))
        (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg D0)
    have hSubLe :
        realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s)))) (realOfNat D0) ≤ᵣ
        realMul (realMul cmoTwo (realOfNat D0)) (cmoHalfPow p) := by
      have hAdd := realAdd_le_add
        (realLe_refl (realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s)))) (realOfNat D0)))
        hDropNn
      have hR :
          realAdd
            (realMul (realSub (realMul cmoTwo (cmoHalfPow p)) (realMul cmoTwo (cmoHalfPow (p + s)))) (realOfNat D0))
            (realMul (realMul cmoTwo (cmoHalfPow (p + s))) (realOfNat D0)) ≈ᵣ
          realMul (realMul cmoTwo (realOfNat D0)) (cmoHalfPow p) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun r => match r with
            | 0 => cmoTwo.seq n | 1 => (cmoHalfPow p).seq n
            | 2 => (cmoHalfPow (p + s)).seq n | _ => (realOfNat D0).seq n)
            (.add (.mul (.sub (.mul (cmoPVar 0) (cmoPVar 1)) (.mul (cmoPVar 0) (cmoPVar 2))) (cmoPVar 3))
                  (.mul (.mul (cmoPVar 0) (cmoPVar 2)) (cmoPVar 3)))
            (.mul (.mul (cmoPVar 0) (cmoPVar 3)) (cmoPVar 1)) rfl)
      exact realLe_congr (realAdd_zero _) hR hAdd
    have hTwoD0 : realMul cmoTwo (realOfNat D0) ≤ᵣ realOfNat ((D0 + D0) + 1) :=
      realLe_trans
        (realLe_of_equiv (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
          change (1 + 1) * ratNatCast D0 = ratNatCast (D0 + D0)
          rw [add_mul, one_mul, ← ratNatCast_add])))
        (cmo_realOfNat_le_mono (Nat.le_succ (D0 + D0)))
    have hPowLe : cmoHalfPow p ≤ᵣ realOfRat (invSucc (M k)) :=
      realLe_trans (cmoHalfPow_le_invSucc p) ((realOfRat_le_iff _ _).mpr (invSucc_le_invSucc hp))
    have hProdLe :
        realMul (realMul cmoTwo (realOfNat D0)) (cmoHalfPow p) ≤ᵣ
        realMul (realOfNat ((D0 + D0) + 1)) (realOfRat (invSucc (M k))) :=
      realLe_trans
        (realMul_le_mul_of_nonneg_right (cmoHalfPow_nonneg p) hTwoD0)
        (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _) hPowLe)
    exact realLe_trans hTel
      (realLe_trans hSubLe
        (realLe_congr (realEquiv_refl _) (cmo_realOfNat_succ_mul_invSucc_cancel (D0 + D0) k) hProdLe))
  intro k p q hp hq
  cases cmo_nat_le_total_add p q with
  | inl hps =>
      obtain ⟨s, rfl⟩ := hps
      have hb := cmo_bounds_of_abs_le (hTail k p s hp)
      exact ⟨realLe_congr (cmo_neg_sub _ _) (realEquiv_refl _) hb.2, hb.1⟩
  | inr hqs =>
      obtain ⟨s, rfl⟩ := hqs
      have hb := cmo_bounds_of_abs_le (hTail k q s hq)
      exact ⟨hb.1, realLe_congr (cmo_neg_sub _ _) (realEquiv_refl _) hb.2⟩

/-- Midpoint limit `uMid` computed directly via `realLim` of `cmoStiffMacroIter`. -/
private def cmoStiffMidLim {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (srcMid uPrev : Fin V → CauchyReal) (i : Fin V) : CauchyReal :=
  realLim
    (fun m => cmoStiffMacroIter net hCapPos h lipF srcMid uPrev m i)
    (cmoStiffCauchyModulus net hCapPos h lipF srcMid uPrev)
    (cmoStiffMacroIter_isCauchy net hCapPos hh hLip srcMid uPrev i)

/-- **Unconditional Constructive Stiff Damped-Monotone Implicit-Midpoint Step Solver**:
    Computes `(uNext, uMid)` directly via `realLim` for **EVERY `h ≥ᵣ 0`** — with ZERO
    `h · lipF ≤ C_min` step-size restriction (full unconditional A-stability!). -/
def solveItohAbeMidpointStep_stiff {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (srcMid uPrev : Fin V → CauchyReal) :
    (Fin V → CauchyReal) × (Fin V → CauchyReal) :=
  let uMid := cmoStiffMidLim net hCapPos hh hLip srcMid uPrev
  let uNext : Fin V → CauchyReal := fun i =>
    realSub (realAdd (uMid i) (uMid i)) (uPrev i)
  (uNext, uMid)

/-- **Unconditional Existence & Uniqueness Specification for `solveItohAbeMidpointStep_stiff`**:
    Certifies that for EVERY `h ≥ᵣ 0` (arbitrarily stiff `h · lipF ≫ C_min`!), the damped
    monotone-operator limit `(uNext, uMid)` satisfies `IsItohAbeMidpointStep` identically and
    is unique among all midpoint solutions. -/
theorem solveItohAbeMidpointStep_stiff_spec {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (srcMid uPrev : Fin V → CauchyReal) :
    let sol := solveItohAbeMidpointStep_stiff net hCapPos hh hLip srcMid uPrev
    IsItohAbeMidpointStep net h srcMid uPrev sol.1 sol.2 ∧
    (∀ uNext' uMid' : Fin V → CauchyReal,
      IsItohAbeMidpointStep net h srcMid uPrev uNext' uMid' →
      (∀ i : Fin V, uNext' i ≈ᵣ sol.1 i) ∧ (∀ i : Fin V, uMid' i ≈ᵣ sol.2 i)) := by
  intro sol
  let uMid := cmoStiffMidLim net hCapPos hh hLip srcMid uPrev
  let uNext := sol.1
  let T := cmoStiffMacroStep net hCapPos h lipF srcMid uPrev
  let S := cmoStiffDampStep net hCapPos h lipF srcMid uPrev
  let M := cmoStiffCauchyModulus net hCapPos h lipF srcMid uPrev
  -- Step 1: uMid is a fixed point of the Bernoulli macro-step T (‖uMid - T uMid‖₂² ≤ 0)
  have hTFixedDot :
      cmoDot V (fun i => realSub (uMid i) (T uMid i)) (fun i => realSub (uMid i) (T uMid i)) ≤ᵣ
        realZero := by
    apply cmo_le_zero_of_forall_invSucc
    intro m
    let k := (4 * V + 1) * (m + 1) - 1
    let p := natMax (M (4 * k + 3)) (4 * k + 3)
    have hp : natMax (M (4 * k + 3)) (4 * k + 3) ≤ p := Nat.le_refl p
    have hp1 : natMax (M (4 * k + 3)) (4 * k + 3) ≤ p + 1 := Nat.le_succ p
    let xp := cmoStiffMacroIter net hCapPos h lipF srcMid uPrev p
    let xp1 := cmoStiffMacroIter net hCapPos h lipF srcMid uPrev (p + 1)
    have hConvP : ∀ j : Fin V, realAbs (realSub (xp j) (uMid j)) ≤ᵣ realOfRat (invSucc k) := fun j =>
      let hT := realLim_tendsto (fun n => cmoStiffMacroIter net hCapPos h lipF srcMid uPrev n j)
        M (cmoStiffMacroIter_isCauchy net hCapPos hh hLip srcMid uPrev j) k p hp
      cmo_realAbs_sub_le_of_bounds hT.1 hT.2
    have hConvP1 : ∀ j : Fin V, realAbs (realSub (uMid j) (xp1 j)) ≤ᵣ realOfRat (invSucc k) := fun j =>
      let hT := realLim_tendsto (fun n => cmoStiffMacroIter net hCapPos h lipF srcMid uPrev n j)
        M (cmoStiffMacroIter_isCauchy net hCapPos hh hLip srcMid uPrev j) k (p + 1) hp1
      cmo_realAbs_sub_le_of_bounds hT.2 hT.1
    have hDotP : cmoDot V (fun j => realSub (xp j) (uMid j)) (fun j => realSub (xp j) (uMid j)) ≤ᵣ
        realMul (realOfNat V) (realMul (realOfRat (invSucc k)) (realOfRat (invSucc k))) :=
      realLe_congr (realEquiv_refl _) (cmoFinSum_const V _)
        (cmoFinSum_le V (fun j =>
          realLe_congr (cmo_abs_sq_eq_sq _)
            (realEquiv_refl _) (cmo_sq_le_sq_of_nonneg (realAbs_nonneg _) (hConvP j))))
    have hDotP1 : cmoDot V (fun j => realSub (uMid j) (xp1 j)) (fun j => realSub (uMid j) (xp1 j)) ≤ᵣ
        realMul (realOfNat V) (realMul (realOfRat (invSucc k)) (realOfRat (invSucc k))) :=
      realLe_congr (realEquiv_refl _) (cmoFinSum_const V _)
        (cmoFinSum_le V (fun j =>
          realLe_congr (cmo_abs_sq_eq_sq _)
            (realEquiv_refl _) (cmo_sq_le_sq_of_nonneg (realAbs_nonneg _) (hConvP1 j))))
    have hSplitDot :
        cmoDot V (fun j => realSub (uMid j) (T uMid j)) (fun j => realSub (uMid j) (T uMid j)) ≤ᵣ
        realAdd
          (realMul cmoTwo (cmoDot V (fun j => realSub (uMid j) (xp1 j)) (fun j => realSub (uMid j) (xp1 j))))
          (realMul cmoTwo (cmoDot V (fun j => realSub (xp1 j) (T uMid j)) (fun j => realSub (xp1 j) (T uMid j)))) := by
      have hNode : ∀ j : Fin V,
          realMul (realSub (uMid j) (T uMid j)) (realSub (uMid j) (T uMid j)) ≤ᵣ
          realAdd
            (realMul cmoTwo (realMul (realSub (uMid j) (xp1 j)) (realSub (uMid j) (xp1 j))))
            (realMul cmoTwo (realMul (realSub (xp1 j) (T uMid j)) (realSub (xp1 j) (T uMid j)))) := fun j =>
        have hEq : realSub (uMid j) (T uMid j) ≈ᵣ realAdd (realSub (uMid j) (xp1 j)) (realSub (xp1 j) (T uMid j)) :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq (fun r => match r with | 0 => (uMid j).seq n | 1 => (xp1 j).seq n | _ => (T uMid j).seq n)
              (.sub (cmoPVar 0) (cmoPVar 2))
              (.add (.sub (cmoPVar 0) (cmoPVar 1)) (.sub (cmoPVar 1) (cmoPVar 2))) rfl)
        realLe_congr (realMul_congr (realEquiv_symm hEq) (realEquiv_symm hEq)) (realEquiv_refl _)
          (cmo_add_sq_le_two_sq _ _)
      exact realLe_congr (realEquiv_refl _)
        (realEquiv_trans (cmoFinSum_add V _ _)
          (realAdd_congr (cmoFinSum_scale V cmoTwo _) (cmoFinSum_scale V cmoTwo _)))
        (cmoFinSum_le V hNode)
    have hContrT := cmoStiffMacroStep_quarter_contraction net hCapPos hh hLip srcMid uPrev xp uMid
    have hQtrLe1 : cmoQuarter ≤ᵣ realOne :=
      realLe_congr (realEquiv_symm cmoQuarter_eq_invSucc3) (realEquiv_refl _)
        ((realOfRat_le_iff _ _).mpr (by
          rw [← show invSucc 0 = (1 : FieldLeanRat) by decide]
          exact invSucc_le_invSucc (Nat.zero_le 3)))
    have hDotTX :
        cmoDot V (fun j => realSub (xp1 j) (T uMid j)) (fun j => realSub (xp1 j) (T uMid j)) ≤ᵣ
        realMul (realOfNat V) (realMul (realOfRat (invSucc k)) (realOfRat (invSucc k))) :=
      realLe_trans hContrT
        (realLe_trans
          (realMul_le_mul_of_nonneg_right (cmoFinSum_nonneg V (fun j => realSq_nonneg _)) hQtrLe1)
          (realLe_congr (realEquiv_symm (realOne_mul _)) (realEquiv_refl _) hDotP))
    have hInvSqLe : realMul (realOfRat (invSucc k)) (realOfRat (invSucc k)) ≤ᵣ realOfRat (invSucc k) := by
      have hLe1 : realOfRat (invSucc k) ≤ᵣ realOne :=
        (realOfRat_le_iff _ _).mpr (by
          rw [← show invSucc 0 = (1 : FieldLeanRat) by decide]
          exact invSucc_le_invSucc (Nat.zero_le k))
      exact realLe_congr (realEquiv_refl _) (realMul_one _)
        (realMul_le_mul_of_nonneg_left (realOfRat_invSucc_nonneg k) hLe1)
    have hBoth := realAdd_le_add
      (realMul_le_mul_of_nonneg_left cmoTwo_nonneg hDotP1)
      (realMul_le_mul_of_nonneg_left cmoTwo_nonneg hDotTX)
    have hCollapse :
        realAdd
          (realMul cmoTwo (realMul (realOfNat V) (realMul (realOfRat (invSucc k)) (realOfRat (invSucc k)))))
          (realMul cmoTwo (realMul (realOfNat V) (realMul (realOfRat (invSucc k)) (realOfRat (invSucc k))))) ≈ᵣ
        realMul (realOfNat (4 * V)) (realMul (realOfRat (invSucc k)) (realOfRat (invSucc k))) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => by
        change (1 + 1) * (ratNatCast V * (invSucc k * invSucc k)) +
            (1 + 1) * (ratNatCast V * (invSucc k * invSucc k)) =
          ratNatCast (4 * V) * (invSucc k * invSucc k)
        have h4 : ((1 + 1) + (1 + 1) : FieldLeanRat) = ratNatCast 4 := by decide
        rw [← add_mul, ← mul_assoc, h4, ← ratNatCast_mul])
    have h4VLe :
        realMul (realOfNat (4 * V)) (realMul (realOfRat (invSucc k)) (realOfRat (invSucc k))) ≤ᵣ
        realMul (realOfNat (4 * V + 1)) (realOfRat (invSucc k)) :=
      realLe_trans
        (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg _) hInvSqLe)
        (realMul_le_mul_of_nonneg_right (realOfRat_invSucc_nonneg k) (cmo_realOfNat_le_mono (Nat.le_succ _)))
    exact realLe_trans hSplitDot
      (realLe_trans hBoth
        (realLe_congr (realEquiv_symm hCollapse) (cmo_realOfNat_succ_mul_invSucc_cancel (4 * V) m) h4VLe))
  -- Step 2: Pointwise fixed-point of T: T uMid i ≈ᵣ uMid i
  have hTFixedNode : ∀ i : Fin V, uMid i ≈ᵣ T uMid i := fun i =>
    have hSq0 : realMul (realSub (uMid i) (T uMid i)) (realSub (uMid i) (T uMid i)) ≤ᵣ realZero :=
      realLe_trans
        (cmoFinSum_single_le V i (f := fun j => realMul (realSub (uMid j) (T uMid j)) (realSub (uMid j) (T uMid j)))
          (fun j => realSq_nonneg _))
        hTFixedDot
    have hAbs0 : realAbs (realSub (uMid i) (T uMid i)) ≤ᵣ realZero :=
      cmo_realAbs_le_of_sq_le (realLe_refl realZero)
        (realLe_congr (realEquiv_refl _) (realEquiv_symm (realMul_zero_left realZero)) hSq0)
    _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv (realEquiv_of_realAbs_le_zero hAbs0)
  -- Step 3: Congruence of S and commutation T (S uMid) = S (T uMid) ≈ᵣ S uMid
  have hSCongr : ∀ {a b : Fin V → CauchyReal}, (∀ j : Fin V, a j ≈ᵣ b j) →
      ∀ i : Fin V, S a i ≈ᵣ S b i := fun {a b} hab i =>
    realSub_congr (hab i) (realMul_congr (realEquiv_refl _)
      (realAdd_congr
        (realMul_congr (realEquiv_refl _) (realSub_congr (hab i) (realEquiv_refl _)))
        (realMul_congr (realEquiv_refl _)
          (realSub_congr (cmo_mnaPassiveCurrent_congr net hLip hab i) (realEquiv_refl _)))))
  have hTSuEqSu : ∀ i : Fin V, T (S uMid) i ≈ᵣ S uMid i := fun i => by
    have hComm : T (S uMid) = S (T uMid) :=
      cmoStiffIterS_comm_step net hCapPos h lipF srcMid uPrev (3 * (cmoStiffQ net hCapPos h lipF + 1)) uMid
    rw [hComm]
    exact hSCongr (fun j => realEquiv_symm (hTFixedNode j)) i
  -- Step 4: By 1/4-contraction of T, ‖S uMid - uMid‖₂² ≤ (1/4) ‖S uMid - uMid‖₂² ⟹ S uMid ≈ᵣ uMid!
  let DSu := cmoDot V (fun i => realSub (S uMid i) (uMid i)) (fun i => realSub (S uMid i) (uMid i))
  have hContrSu := cmoStiffMacroStep_quarter_contraction net hCapPos hh hLip srcMid uPrev (S uMid) uMid
  have hLhsSu :
      cmoDot V (fun i => realSub (T (S uMid) i) (T uMid i)) (fun i => realSub (T (S uMid) i) (T uMid i)) ≈ᵣ
      DSu :=
    cmoFinSum_congr V (fun i =>
      realMul_congr
        (realSub_congr (hTSuEqSu i) (realEquiv_symm (hTFixedNode i)))
        (realSub_congr (hTSuEqSu i) (realEquiv_symm (hTFixedNode i))))
  have hDSuLeQtr : DSu ≤ᵣ realMul (realOfRat (invSucc 3)) DSu :=
    realLe_congr hLhsSu (realMul_congr cmoQuarter_eq_invSucc3 (realEquiv_refl _)) hContrSu
  have hDSuLe0 : DSu ≤ᵣ realZero := by
    have hSub : realSub DSu (realMul (realOfRat (invSucc 3)) DSu) ≤ᵣ realZero :=
      realLe_congr (realEquiv_refl _) (realSub_self (realMul (realOfRat (invSucc 3)) DSu))
        (realAdd_le_add hDSuLeQtr (realLe_refl (realNeg (realMul (realOfRat (invSucc 3)) DSu))))
    have h34Eq : realMul (realOfRat (ratNatCast 3 * invSucc 3)) DSu ≈ᵣ
        realSub DSu (realMul (realOfRat (invSucc 3)) DSu) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n => by
        change (ratNatCast 3 * invSucc 3) * DSu.seq n = DSu.seq n - invSucc 3 * DSu.seq n
        have h34 : ratNatCast 3 * invSucc 3 = (1 : FieldLeanRat) - invSucc 3 := by decide
        rw [h34, sub_mul, one_mul])
    have hMul43 := realMul_le_mul_of_nonneg_left
      ((realOfRat_le_iff _ _).mpr (_root_.AxiomaticCircuits.cdi_rat_mul_nonneg (ratNatCast_nonneg 4) (invSucc_nonneg 2)))
      (realLe_congr (realEquiv_symm h34Eq) (realEquiv_refl _) hSub)
    have hCancel43 :
        realMul (realOfRat (ratNatCast 4 * invSucc 2))
          (realMul (realOfRat (ratNatCast 3 * invSucc 3)) DSu) ≈ᵣ DSu :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n => by
        change (ratNatCast 4 * invSucc 2) * ((ratNatCast 3 * invSucc 3) * DSu.seq n) = DSu.seq n
        have h1 : (ratNatCast 4 * invSucc 2) * (ratNatCast 3 * invSucc 3) = (1 : FieldLeanRat) := by decide
        rw [← mul_assoc, h1, one_mul])
    exact realLe_congr hCancel43 (realMul_zero_right _) hMul43
  have hSFixed : ∀ i : Fin V, S uMid i ≈ᵣ uMid i := fun i =>
    have hSq0 : realMul (realSub (S uMid i) (uMid i)) (realSub (S uMid i) (uMid i)) ≤ᵣ realZero :=
      realLe_trans
        (cmoFinSum_single_le V i (f := fun j => realMul (realSub (S uMid j) (uMid j)) (realSub (S uMid j) (uMid j)))
          (fun j => realSq_nonneg _))
        hDSuLe0
    have hAbs0 : realAbs (realSub (S uMid i) (uMid i)) ≤ᵣ realZero :=
      cmo_realAbs_le_of_sq_le (realLe_refl realZero)
        (realLe_congr (realEquiv_refl _) (realEquiv_symm (realMul_zero_left realZero)) hSq0)
    _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv (realEquiv_of_realAbs_le_zero hAbs0)
  -- Step 5: S uMid ≈ᵣ uMid ⟹ θ · G(uMid) ≈ᵣ 0 ⟹ G(uMid) ≈ᵣ 0 ⟹ IsItohAbeMidpointStep!
  have hResZero : ∀ i : Fin V, cmoStiffResidual net h srcMid uPrev uMid i ≈ᵣ realZero := by
    intro i
    let θ := cmoStiffTheta net hCapPos h lipF
    let θDen := cmoStiffThetaDen net hCapPos h lipF
    let G := cmoStiffResidual net h srcMid uPrev uMid i
    have hθG1 : realMul θ G ≈ᵣ realSub (uMid i) (S uMid i) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun r => match r with | 0 => (uMid i).seq n | 1 => θ.seq n | _ => G.seq n)
          (.mul (cmoPVar 1) (cmoPVar 2))
          (.sub (cmoPVar 0) (.sub (cmoPVar 0) (.mul (cmoPVar 1) (cmoPVar 2)))) rfl)
    have hθG : realMul θ G ≈ᵣ realZero :=
      realEquiv_trans hθG1
        (realEquiv_trans
          (realSub_congr (realEquiv_refl (uMid i)) (hSFixed i))
          (realSub_self (uMid i)))
    have hMulDen := realMul_congr (realEquiv_refl (realOfNat (θDen + 1))) hθG
    have hCancel : realMul (realOfNat (θDen + 1)) (realMul θ G) ≈ᵣ G :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n => by
        change ratNatCast (θDen + 1) * (invSucc θDen * G.seq n) = G.seq n
        rw [← mul_assoc, invSucc_eq_inv θDen, mul_inv_cancel (ratNatCast_ne_zero θDen), one_mul])
    exact realEquiv_trans (realEquiv_symm hCancel) (realEquiv_trans hMulDen (realMul_zero_right _))
  have hStep : IsItohAbeMidpointStep net h srcMid uPrev uNext uMid :=
    { stepNonneg := hh
      midpointRel := fun i =>
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun r => match r with | 0 => (uMid i).seq n | _ => (uPrev i).seq n)
            (.add (cmoPVar 0) (cmoPVar 0))
            (.add (.sub (.add (cmoPVar 0) (cmoPVar 0)) (cmoPVar 1)) (cmoPVar 1)) rfl)
      stepKcl := fun i => by
        have h2G := realMul_congr (realEquiv_refl cmoTwo) (hResZero i)
        have hLhs1 :
            realSub (realMul cmoTwo (cmoStiffResidual net h srcMid uPrev uMid i))
              (realMul h (realSub (mnaPassiveCurrent net uMid i) (srcMid i))) ≈ᵣ
            realAdd
              (realMul (net.cap i) (realSub (uNext i) (uPrev i)))
              (realMul (realSub (realMul cmoTwo cmoHalf) realOne)
                (realMul h (realSub (mnaPassiveCurrent net uMid i) (srcMid i)))) :=
          _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
            cmo_poly_seq_eq (fun r => match r with
              | 0 => (net.cap i).seq n | 1 => (uMid i).seq n | 2 => (uPrev i).seq n
              | 3 => h.seq n | 4 => (mnaPassiveCurrent net uMid i).seq n | 5 => (srcMid i).seq n
              | _ => cmoHalf.seq n)
              (.sub (.mul cmoPTwo (.add (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 2)))
                                        (.mul (.mul (cmoPVar 6) (cmoPVar 3)) (.sub (cmoPVar 4) (cmoPVar 5)))))
                    (.mul (cmoPVar 3) (.sub (cmoPVar 4) (cmoPVar 5))))
              (.add (.mul (cmoPVar 0) (.sub (.sub (.add (cmoPVar 1) (cmoPVar 1)) (cmoPVar 2)) (cmoPVar 2)))
                    (.mul (.sub (.mul cmoPTwo (cmoPVar 6)) cmoPOne) (.mul (cmoPVar 3) (.sub (cmoPVar 4) (cmoPVar 5))))) rfl)
        have hLhs : realMul (net.cap i) (realSub (uNext i) (uPrev i)) ≈ᵣ
            realSub (realMul cmoTwo (cmoStiffResidual net h srcMid uPrev uMid i))
              (realMul h (realSub (mnaPassiveCurrent net uMid i) (srcMid i))) :=
          realEquiv_symm (realEquiv_trans hLhs1
            (realEquiv_trans
              (realAdd_congr (realEquiv_refl _)
                (realEquiv_trans
                  (realMul_congr (realEquiv_trans (realSub_congr cmoTwo_mul_half (realEquiv_refl realOne)) (realSub_self realOne))
                    (realEquiv_refl _))
                  (realMul_zero_left _)))
              (realAdd_zero _)))
        refine realEquiv_trans hLhs
          (realEquiv_trans
            (realSub_congr (realEquiv_trans h2G (realMul_zero_right cmoTwo)) (realEquiv_refl _)) ?_)
        exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
          cmo_poly_seq_eq (fun r => match r with
            | 0 => h.seq n | 1 => (srcMid i).seq n | _ => (mnaPassiveCurrent net uMid i).seq n)
            (.sub cmoPZero (.mul (cmoPVar 0) (.sub (cmoPVar 2) (cmoPVar 1))))
            (.mul (cmoPVar 0) (.sub (cmoPVar 1) (cmoPVar 2))) rfl) }
  exact ⟨hStep, fun uNext' uMid' hStep' => itohAbe_midpoint_step_unique net hCapPos hStep' hStep⟩

/-- **Unconditional Multi-Step Stiff Damped-Monotone Implicit-Midpoint Grid Integrator**:
    Works for EVERY `h ≥ᵣ 0` with ZERO `h · lipF ≤ C_min` step-size ceiling! -/
def solveItohAbeMidpointGrid_stiff {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal) (t0 : CauchyReal)
    (u0 : Fin V → CauchyReal) : Nat → Fin V → CauchyReal
  | 0 => u0
  | n + 1 =>
      (solveItohAbeMidpointStep_stiff net hCapPos hh hLip
        (cmoSampleSrcMid src t0 h n)
        (solveItohAbeMidpointGrid_stiff net hCapPos hh hLip src t0 u0 n)).1

/-- Midpoint stage `uMid n` computed at step `n` by `solveItohAbeMidpointGrid_stiff`. -/
def solveItohAbeMidpointStage_stiff {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal) (t0 : CauchyReal)
    (u0 : Fin V → CauchyReal) (n : Nat) : Fin V → CauchyReal :=
  (solveItohAbeMidpointStep_stiff net hCapPos hh hLip
    (cmoSampleSrcMid src t0 h n)
    (solveItohAbeMidpointGrid_stiff net hCapPos hh hLip src t0 u0 n)).2

theorem solveItohAbeMidpointGrid_stiff_step {V E : Nat}
    (net : ContinuumMnaNetwork V E) (hCapPos : RealPos net.capLower)
    {h lipF : CauchyReal} (hh : realZero ≤ᵣ h)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (src : Fin V → CauchyReal → CauchyReal) (t0 : CauchyReal)
    (u0 : Fin V → CauchyReal) (n : Nat) :
    IsItohAbeMidpointStep net h
      (cmoSampleSrcMid src t0 h n)
      (solveItohAbeMidpointGrid_stiff net hCapPos hh hLip src t0 u0 n)
      (solveItohAbeMidpointGrid_stiff net hCapPos hh hLip src t0 u0 (n + 1))
      (solveItohAbeMidpointStage_stiff net hCapPos hh hLip src t0 u0 n) :=
  (solveItohAbeMidpointStep_stiff_spec net hCapPos hh hLip
    (cmoSampleSrcMid src t0 h n)
    (solveItohAbeMidpointGrid_stiff net hCapPos hh hLip src t0 u0 n)).1

/-- **Unconditional Stiff Explicit-Constant Global `O(h^2)` Convergence (Zero-Leakage, Any `h > 0`)**:
    Completely eliminates the `h · lipF ≤ C_min` ceiling from the computable `Type`-level solver! -/
theorem stiffMidpointGrid_converges_unconditional_explicit_of_c3 {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 lipF : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    (hCapPos : RealPos net.capLower)
    (htPos : RealPos (realSub t1 t0))
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (N : Nat) {h : CauchyReal} {u0 : Fin V → CauchyReal}
    (hhPos : RealPos h)
    (hGridEnd : cmoGridTime t0 h N ≤ᵣ t1)
    (hInit : ∀ i : Fin V, u0 i ≈ᵣ v i t0) :
    let uGrid := solveItohAbeMidpointGrid_stiff net hCapPos
      (cmo_pos_and_invPos_nonneg hhPos).1 hLip src t0 u0
    let errN : Fin V → CauchyReal :=
      fun i => realSub (uGrid N i) (cmoSampleExactGrid v t0 h N i)
    let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
    let errConst := cmoPicardZeroLeakErrConst net hCapPos v2 v3 htPos ω3 lipF
    (cmoWeightedEnergy V net.cap errN ≤ᵣ realMul errConst hPow4) ∧
    (realMul net.capLower (cmoDot V errN errN) ≤ᵣ realMul errConst hPow4) := by
  intro uGrid errN hPow4 errConst
  obtain ⟨hCapNn, hB2Nn, hB3Nn, hCapBd, hB2Bd, hB3Bd⟩ :=
    cmo_c3_explicit_compact_bounds net htPos hSol
  have hRun := continuumMna_c3_induces_zeroLeakRun_of_bounds net (N := N)
    (uGrid := uGrid)
    (uMid := solveItohAbeMidpointStage_stiff net hCapPos
      (cmo_pos_and_invPos_nonneg hhPos).1 hLip src t0 u0)
    hhPos hSol hLip hCapNn hB2Nn hB3Nn hCapBd hB2Bd hB3Bd hGridEnd hInit
    (fun n _ => solveItohAbeMidpointGrid_stiff_step net hCapPos
      (cmo_pos_and_invPos_nonneg hhPos).1 hLip src t0 u0 n)
  exact itohAbe_midpoint_converges_unconditional_zero_leak net hCapPos hRun

/-- **Unconditional Stiff Explicit-Constant Global `O(h^2)` Convergence (Damped Linear-`T`, Any `h > 0`)**:
    Completely eliminates the `h · lipF ≤ C_min` ceiling from the computable `Type`-level solver! -/
theorem stiffMidpointGrid_converges_explicit_of_c3 {V E : Nat}
    (net : ContinuumMnaNetwork V E)
    {src v v1 v2 v3 : Fin V → CauchyReal → CauchyReal}
    {t0 t1 gMin lipF : CauchyReal}
    {ω1 ω2 ω3 : Fin V → Nat → Nat}
    (hCapPos : RealPos net.capLower)
    (hgPos : RealPos gMin)
    (htPos : RealPos (realSub t1 t0))
    (hSol : IsContinuumMnaC3SolutionOn net src v v1 v2 v3 t0 t1 ω1 ω2 ω3)
    (hLip : IsPassiveCurrentLInfLipschitz net lipF)
    (hLeak : ∀ i : Fin V, gMin ≤ᵣ net.nodalLeak i)
    (N : Nat) {h : CauchyReal} {u0 : Fin V → CauchyReal}
    (hhPos : RealPos h)
    (hGridEnd : cmoGridTime t0 h N ≤ᵣ t1)
    (hInit : ∀ i : Fin V, u0 i ≈ᵣ v i t0) :
    let uGrid := solveItohAbeMidpointGrid_stiff net hCapPos
      (cmo_pos_and_invPos_nonneg hhPos).1 hLip src t0 u0
    let errN : Fin V → CauchyReal :=
      fun i => realSub (uGrid N i) (cmoSampleExactGrid v t0 h N i)
    let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
    let errConst := cmoPicardDampedErrConst net hgPos v2 v3 htPos ω3 lipF
    (realMul cmoTwo (cmoWeightedEnergy V net.cap errN) ≤ᵣ realMul errConst hPow4) ∧
    (realMul (realMul cmoTwo net.capLower) (cmoDot V errN errN) ≤ᵣ realMul errConst hPow4) := by
  intro uGrid errN hPow4 errConst
  obtain ⟨hCapNn, hB2Nn, hB3Nn, hCapBd, hB2Bd, hB3Bd⟩ :=
    cmo_c3_explicit_compact_bounds net htPos hSol
  have hZ := continuumMna_c3_induces_zeroLeakRun_of_bounds net (N := N)
    (uGrid := uGrid)
    (uMid := solveItohAbeMidpointStage_stiff net hCapPos
      (cmo_pos_and_invPos_nonneg hhPos).1 hLip src t0 u0)
    hhPos hSol hLip hCapNn hB2Nn hB3Nn hCapBd hB2Bd hB3Bd hGridEnd hInit
    (fun n _ => solveItohAbeMidpointGrid_stiff_step net hCapPos
      (cmo_pos_and_invPos_nonneg hhPos).1 hLip src t0 u0 n)
  exact itohAbe_midpoint_converges_to_continuumMna net hgPos
    { stepNonneg := hZ.stepNonneg
      truncNonneg := hZ.truncNonneg
      horizonBound := hZ.horizonBound
      leakCoercive := hLeak
      initMatch := hZ.initMatch
      discreteSteps := hZ.discreteSteps
      exactMidpoint := hZ.exactMidpoint
      exactConsistency := hZ.exactConsistency
      localTruncOrder2 := hZ.localTruncOrder2 }

/-! ### Part E2: Constructive `C¹ → C³` Regularity Bootstrapping & Unforced Autonomous Nonlinear Josephson `O(h²)` Capstone -/

/-- Bootstrapped computable second derivative `v₂ = v*''` on `[0, T]`. -/
def twoNodeAutonomousJosephson_global_v2 (T : CauchyReal) (hTPos : RealPos T)
    (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  let v := twoNodeAutonomousJosephson_global_v T hTPos
  let v1 := twoNodeAutonomousJosephson_global_v1 T hTPos
  let w := realSub (v cmoFin2Zero t) (v cmoFin2One t)
  let w1 := realSub (v1 cmoFin2Zero t) (v1 cmoFin2One t)
  let dSin := realMul (realCos w) w1
  if i.val = 0 then
    realSub (realNeg (realAdd (v1 cmoFin2Zero t) (v1 cmoFin2Zero t))) dSin
  else
    realAdd (realSub (realAdd (v1 cmoFin2Zero t) (v1 cmoFin2Zero t))
      (realAdd (v1 cmoFin2One t) (v1 cmoFin2One t))) dSin

/-- Bootstrapped computable third derivative `v₃ = v*'''` on `[0, T]`. -/
def twoNodeAutonomousJosephson_global_v3 (T : CauchyReal) (hTPos : RealPos T)
    (i : Fin 2) (t : CauchyReal) : CauchyReal :=
  let v := twoNodeAutonomousJosephson_global_v T hTPos
  let v1 := twoNodeAutonomousJosephson_global_v1 T hTPos
  let v2 := twoNodeAutonomousJosephson_global_v2 T hTPos
  let w := realSub (v cmoFin2Zero t) (v cmoFin2One t)
  let w1 := realSub (v1 cmoFin2Zero t) (v1 cmoFin2One t)
  let w2 := realSub (v2 cmoFin2Zero t) (v2 cmoFin2One t)
  let ddSin := realAdd
    (realMul (realMul (realNeg (realSin w)) w1) w1)
    (realMul (realCos w) w2)
  if i.val = 0 then
    realSub (realNeg (realAdd (v2 cmoFin2Zero t) (v2 cmoFin2Zero t))) ddSin
  else
    realAdd (realSub (realAdd (v2 cmoFin2Zero t) (v2 cmoFin2Zero t))
      (realAdd (v2 cmoFin2One t) (v2 cmoFin2One t))) ddSin

/-- **Constructive `C¹ → C² → C³` Regularity Bootstrapping & Unforced Autonomous Nonlinear
    Josephson Global Unconditional Stiff `O(h²)` Convergence Capstone**:
    For **EVERY** positive horizon `T > 0` (`hTPos : RealPos T`), with **ZERO forcing**
    (`src ≡ 0`, zero manufactured forcing!), **ZERO closed-form formula**, **ZERO assumed `C³`
    regularity**, and **ZERO `h · L_F ≤ C_min` step-size ceiling**:
    1. Bootstraps the global `C¹` Picard trajectory `v*` on `[0, T]` constructively to a full
       `IsContinuumMnaC3SolutionOn` witness using Bishop–Bridges Prop. 5.4 chain & product rules;
    2. Synthesizes an explicit `(N, h)`-independent `Type`-level error constant `errConst ≥ᵣ 0`
       such that for **ALL** `N : Nat` and **ALL** step sizes `h > 0` (`RealPos h`, arbitrarily stiff!)
       satisfying `N · h ≤ᵣ T`, the computable damped-monotone implicit-midpoint trajectory
       `solveItohAbeMidpointGrid_stiff` starting from `u0 = (1, 0)` satisfies global `O(h²)`
       energy and `l²` convergence `2 E_C(e_N) ≤ᵣ errConst · h⁴` and `2 ‖e_N‖₂² ≤ᵣ errConst · h⁴`. -/
theorem twoNodeAutonomousJosephson_global_c3_and_unconditional_stiff_order2
    (T : CauchyReal) (hTPos : RealPos T) :
    let hOnePos : RealPos realOne := realPos_of_rat_pos (ratNatCast_pos 0)
    let src0 : Fin 2 → CauchyReal → CauchyReal := fun _ _ => realZero
    let u0 : Fin 2 → CauchyReal := fun i => if i.val = 0 then realOne else realZero
    let v := twoNodeAutonomousJosephson_global_v T hTPos
    let v1 := twoNodeAutonomousJosephson_global_v1 T hTPos
    let v2 := twoNodeAutonomousJosephson_global_v2 T hTPos
    let v3 := twoNodeAutonomousJosephson_global_v3 T hTPos
    (∃ (ω1 ω2 ω3 : Fin 2 → Nat → Nat),
      IsContinuumMnaC3SolutionOn twoNodeJosephsonPicardNet src0 v v1 v2 v3 realZero T ω1 ω2 ω3) ∧
    (∃ errConst : CauchyReal, realZero ≤ᵣ errConst ∧
      ∀ (N : Nat) {h : CauchyReal} (hhPos : RealPos h),
        cmoGridTime realZero h N ≤ᵣ T →
        let uGrid := solveItohAbeMidpointGrid_stiff twoNodeJosephsonPicardNet hOnePos
          (cmo_pos_and_invPos_nonneg hhPos).1 twoNodeJosephsonPicardNet_isLipschitz src0 realZero u0
        let errN : Fin 2 → CauchyReal :=
          fun i => realSub (uGrid N i) (cmoSampleExactGrid v realZero h N i)
        let hPow4 : CauchyReal := realMul (realMul h h) (realMul h h)
        (realMul cmoTwo (cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap errN) ≤ᵣ
          realMul errConst hPow4) ∧
        (realMul (realMul cmoTwo twoNodeJosephsonPicardNet.capLower) (cmoDot 2 errN errN) ≤ᵣ
          realMul errConst hPow4)) := by
  let hOnePos : RealPos realOne := realPos_of_rat_pos (ratNatCast_pos 0)
  let h0T : realZero ≤ᵣ T := (cmo_pos_and_invPos_nonneg hTPos).1
  let htPos : RealPos (realSub T realZero) :=
    ⟨hTPos.idx, hTPos.start, fun n hn => by
      change invSucc hTPos.idx ≤ T.seq n - 0
      rw [sub_zero]
      exact hTPos.bound n hn⟩
  let src0 : Fin 2 → CauchyReal → CauchyReal := fun _ _ => realZero
  let u0 : Fin 2 → CauchyReal := fun i => if i.val = 0 then realOne else realZero
  let v := twoNodeAutonomousJosephson_global_v T hTPos
  let v1 := twoNodeAutonomousJosephson_global_v1 T hTPos
  let v2 := twoNodeAutonomousJosephson_global_v2 T hTPos
  let v3 := twoNodeAutonomousJosephson_global_v3 T hTPos
  obtain ⟨hSol1, hInitPair, _, hDecay⟩ :=
    twoNodeAutonomousJosephson_global_picard_existence_and_decay T hTPos
  -- Step 1: Bound w(t) = v_0(t) - v_1(t) ∈ [-2, 2] directly from global Lyapunov decay E_C(v(t)) ≤ 1!
  let w : CauchyReal → CauchyReal := fun t => realSub (v cmoFin2Zero t) (v cmoFin2One t)
  let w1 : CauchyReal → CauchyReal := fun t => realSub (v1 cmoFin2Zero t) (v1 cmoFin2One t)
  let w2 : CauchyReal → CauchyReal := fun t => realSub (v2 cmoFin2Zero t) (v2 cmoFin2One t)
  have hWRange : ∀ t : CauchyReal, realZero ≤ᵣ t → t ≤ᵣ T →
      realNeg cmoTwo ≤ᵣ w t ∧ w t ≤ᵣ cmoTwo := by
    intro t ht0 ht1
    have hE := hDecay t ht0 ht1
    have hEExpand :
        cmoWeightedEnergy 2 twoNodeJosephsonPicardNet.cap (fun i => v i t) ≈ᵣ
        realAdd (realMul (v cmoFin2Zero t) (v cmoFin2Zero t))
                (realMul (v cmoFin2One t) (v cmoFin2One t)) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
        cmo_poly_seq_eq (fun r => match r with | 0 => (v cmoFin2Zero t).seq n | _ => (v cmoFin2One t).seq n)
          (.add (.add cmoPZero (.mul cmoPOne (.mul (cmoPVar 0) (cmoPVar 0))))
                (.mul cmoPOne (.mul (cmoPVar 1) (cmoPVar 1))))
          (.add (.mul (cmoPVar 0) (cmoPVar 0)) (.mul (cmoPVar 1) (cmoPVar 1))) rfl)
    have hSumSq : realAdd (realMul (v cmoFin2Zero t) (v cmoFin2Zero t))
        (realMul (v cmoFin2One t) (v cmoFin2One t)) ≤ᵣ realOne :=
      realLe_congr hEExpand (realEquiv_refl _) hE
    have hv0Sq : realMul (v cmoFin2Zero t) (v cmoFin2Zero t) ≤ᵣ realMul realOne realOne :=
      realLe_trans
        (realLe_congr (realAdd_zero _) (realEquiv_refl _)
          (realAdd_le_add (realLe_refl _) (realSq_nonneg (v cmoFin2One t))))
        (realLe_congr (realEquiv_refl _) (realEquiv_symm (realOne_mul realOne)) hSumSq)
    have hv1Sq : realMul (v cmoFin2One t) (v cmoFin2One t) ≤ᵣ realMul realOne realOne :=
      realLe_trans
        (realLe_congr (realZero_add _) (realEquiv_refl _)
          (realAdd_le_add (realSq_nonneg (v cmoFin2Zero t)) (realLe_refl _)))
        (realLe_congr (realEquiv_refl _) (realEquiv_symm (realOne_mul realOne)) hSumSq)
    have hv0Abs : realAbs (v cmoFin2Zero t) ≤ᵣ realOne :=
      cmo_realAbs_le_of_sq_le _root_.AxiomaticCircuits.shared_754_realZero_le_one hv0Sq
    have hv1Abs : realAbs (v cmoFin2One t) ≤ᵣ realOne :=
      cmo_realAbs_le_of_sq_le _root_.AxiomaticCircuits.shared_754_realZero_le_one hv1Sq
    have hwAbs : realAbs (w t) ≤ᵣ cmoTwo :=
      realLe_trans
        (realLe_congr (realAbs_congr (realSub_eq_add_neg _ _)) (realEquiv_refl _) (realAbs_add_le _ _))
        (realLe_congr (realAdd_congr (realEquiv_refl _) (realEquiv_symm (realAbs_neg _))) (realEquiv_refl _)
          (realAdd_le_add hv0Abs hv1Abs))
    exact ⟨realLe_congr (realEquiv_refl _) (realNeg_neg (w t))
        (_root_.AxiomaticCircuits.shared_776_realLe_neg_of_le (cmo_bounds_of_abs_le hwAbs).2),
      (cmo_bounds_of_abs_le hwAbs).1⟩
  have hFourPos : RealPos (realSub cmoTwo (realNeg cmoTwo)) := by
    refine ⟨0, 0, fun _ _ => ?_⟩
    show invSucc 0 ≤ (1 + 1) - (-(1 + 1))
    have h1 : invSucc 0 = (1 : FieldLeanRat) := by decide
    have h4 : (1 + 1 : FieldLeanRat) - (-(1 + 1)) = ratNatCast 4 := by
      rw [ratNatCast_succ 3, ratNatCast_succ 2, ratNatCast_succ 1, ratNatCast_succ 0, ratNatCast_zero]
      exact cmo_poly_seq_eq (fun _ => (0 : FieldLeanRat))
        (.sub (.add cmoPOne cmoPOne) (.neg (.add cmoPOne cmoPOne)))
        (.add (.add (.add (.add cmoPZero cmoPOne) cmoPOne) cmoPOne) cmoPOne) rfl
    rw [h1, h4]
    have h14 : ratNatCast 1 ≤ ratNatCast 4 :=
      (realOfRat_le_iff _ _).mp (cmo_realOfNat_le_mono (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))))
    rwa [ratNatCast_one] at h14
  -- Step 2: Explicit algebraic KCL identities for v₁ = (v₁_0, v₁_1)
  have hKcl0 : ∀ t : CauchyReal, realZero ≤ᵣ t → t ≤ᵣ T →
      v1 cmoFin2Zero t ≈ᵣ realSub (realNeg (realAdd (v cmoFin2Zero t) (v cmoFin2Zero t))) (realSin (w t)) := by
    intro t ht0 ht1
    have hK := hSol1.kclOde cmoFin2Zero t ht0 ht1
    refine realEquiv_trans (realEquiv_symm (realOne_mul _)) (realEquiv_trans hK ?_)
    exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with
        | 0 => (v cmoFin2Zero t).seq n | 1 => (v cmoFin2One t).seq n | _ => (realSin (w t)).seq n)
        (.sub cmoPZero
          (.add (.add (.add cmoPZero (.mul cmoPZero (cmoPVar 0))) (.mul cmoPOne (cmoPVar 1)))
                (.add (.mul cmoPOne (cmoPVar 0))
                      (.add cmoPZero (.mul (.sub cmoPOne cmoPZero) (.add (.sub (cmoPVar 0) (cmoPVar 1)) (cmoPVar 2)))))))
        (.sub (.neg (.add (cmoPVar 0) (cmoPVar 0))) (cmoPVar 2)) rfl)
  have hKcl1 : ∀ t : CauchyReal, realZero ≤ᵣ t → t ≤ᵣ T →
      v1 cmoFin2One t ≈ᵣ realAdd (realSub (realAdd (v cmoFin2Zero t) (v cmoFin2Zero t))
        (realAdd (v cmoFin2One t) (v cmoFin2One t))) (realSin (w t)) := by
    intro t ht0 ht1
    have hK := hSol1.kclOde cmoFin2One t ht0 ht1
    refine realEquiv_trans (realEquiv_symm (realOne_mul _)) (realEquiv_trans hK ?_)
    exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun n =>
      cmo_poly_seq_eq (fun r => match r with
        | 0 => (v cmoFin2Zero t).seq n | 1 => (v cmoFin2One t).seq n | _ => (realSin (w t)).seq n)
        (.sub cmoPZero
          (.add (.add (.add cmoPZero (.mul (.neg cmoPOne) (cmoPVar 0))) (.mul cmoPZero (cmoPVar 1)))
                (.add (.mul cmoPOne (cmoPVar 1))
                      (.add cmoPZero (.mul (.sub cmoPZero cmoPOne) (.add (.sub (cmoPVar 0) (cmoPVar 1)) (cmoPVar 2)))))))
        (.add (.sub (.add (cmoPVar 0) (cmoPVar 0)) (.add (cmoPVar 1) (cmoPVar 1))) (cmoPVar 2)) rfl)
  -- Step 3: Bootstrap C¹ → C² via Prop. 5.4 bound-free Chain Rule (hasUniformDeriv_comp_auto)
  have hdW := hasUniformDeriv_sub (hSol1.hasDeriv cmoFin2Zero) (hSol1.hasDeriv cmoFin2One)
  have hdSinW := hasUniformDeriv_comp_auto htPos hFourPos
    (hasUniformDeriv_sin (realNeg cmoTwo) cmoTwo) hdW hWRange
  have hdV1_0 := hasUniformDeriv_congr
    (g := v1 cmoFin2Zero) (g' := v2 cmoFin2Zero)
    (fun t ht0 ht1 => realEquiv_symm (hKcl0 t ht0 ht1))
    (fun t _ _ => realEquiv_refl (v2 cmoFin2Zero t))
    (hasUniformDeriv_sub
      (hasUniformDeriv_neg (hasUniformDeriv_add (hSol1.hasDeriv cmoFin2Zero) (hSol1.hasDeriv cmoFin2Zero)))
      hdSinW)
  have hdV1_1 := hasUniformDeriv_congr
    (g := v1 cmoFin2One) (g' := v2 cmoFin2One)
    (fun t ht0 ht1 => realEquiv_symm (hKcl1 t ht0 ht1))
    (fun t _ _ => realEquiv_refl (v2 cmoFin2One t))
    (hasUniformDeriv_add
      (hasUniformDeriv_sub
        (hasUniformDeriv_add (hSol1.hasDeriv cmoFin2Zero) (hSol1.hasDeriv cmoFin2Zero))
        (hasUniformDeriv_add (hSol1.hasDeriv cmoFin2One) (hSol1.hasDeriv cmoFin2One)))
      hdSinW)
  -- Step 4: Bootstrap C² → C³ via Prop. 5.4 bound-free Chain Rule (cos ∘ w) + Product Rule (cos(w) · w₁)
  have hdW1 := hasUniformDeriv_sub hdV1_0 hdV1_1
  have hdCosW := hasUniformDeriv_comp_auto htPos hFourPos
    (hasUniformDeriv_cos (realNeg cmoTwo) cmoTwo) hdW hWRange
  have hdDSin := hasUniformDeriv_mul_auto htPos hdCosW hdW1
  have hdV2_0 := hasUniformDeriv_congr
    (g := v2 cmoFin2Zero) (g' := v3 cmoFin2Zero)
    (fun t _ _ => realEquiv_refl (v2 cmoFin2Zero t))
    (fun t _ _ => realEquiv_refl (v3 cmoFin2Zero t))
    (hasUniformDeriv_sub
      (hasUniformDeriv_neg (hasUniformDeriv_add hdV1_0 hdV1_0))
      hdDSin)
  have hdV2_1 := hasUniformDeriv_congr
    (g := v2 cmoFin2One) (g' := v3 cmoFin2One)
    (fun t _ _ => realEquiv_refl (v2 cmoFin2One t))
    (fun t _ _ => realEquiv_refl (v3 cmoFin2One t))
    (hasUniformDeriv_add
      (hasUniformDeriv_sub
        (hasUniformDeriv_add hdV1_0 hdV1_0)
        (hasUniformDeriv_add hdV1_1 hdV1_1))
      hdDSin)
  -- Assemble the bootstrapped C³ solution with opaque free modulus variables (zero whnf unfolding)!
  obtain ⟨ω2_0, hdV1_0'⟩ : ∃ ω : Nat → Nat, HasUniformDeriv (v1 cmoFin2Zero) (v2 cmoFin2Zero) realZero T ω :=
    ⟨_, hdV1_0⟩
  obtain ⟨ω2_1, hdV1_1'⟩ : ∃ ω : Nat → Nat, HasUniformDeriv (v1 cmoFin2One) (v2 cmoFin2One) realZero T ω :=
    ⟨_, hdV1_1⟩
  obtain ⟨ω3_0, hdV2_0'⟩ : ∃ ω : Nat → Nat, HasUniformDeriv (v2 cmoFin2Zero) (v3 cmoFin2Zero) realZero T ω :=
    ⟨_, hdV2_0⟩
  obtain ⟨ω3_1, hdV2_1'⟩ : ∃ ω : Nat → Nat, HasUniformDeriv (v2 cmoFin2One) (v3 cmoFin2One) realZero T ω :=
    ⟨_, hdV2_1⟩
  let ω2' : Fin 2 → Nat → Nat := fun i => if i.val = 0 then ω2_0 else ω2_1
  let ω3' : Fin 2 → Nat → Nat := fun i => if i.val = 0 then ω3_0 else ω3_1
  have hSolC3 : IsContinuumMnaC3SolutionOn twoNodeJosephsonPicardNet src0 v v1 v2 v3 realZero T _ ω2' ω3' :=
    { intervalOrd := h0T
      hasDeriv1 := hSol1.hasDeriv
      hasDeriv2 := fun i => by
        cases cmo_fin2_cases i with
        | inl hi0 => rw [hi0]; exact hdV1_0'
        | inr hi1 => rw [hi1]; exact hdV1_1'
      hasDeriv3 := fun i => by
        cases cmo_fin2_cases i with
        | inl hi0 => rw [hi0]; exact hdV2_0'
        | inr hi1 => rw [hi1]; exact hdV2_1'
      kclOde := hSol1.kclOde }
  -- Step 5: Plug directly into stiffMidpointGrid_converges_explicit_of_c3 (ZERO 6h ≤ 1 restriction!)
  refine ⟨⟨_, ω2', ω3', hSolC3⟩,
    cmoPicardDampedErrConst twoNodeJosephsonPicardNet hOnePos v2 v3 htPos ω3' cmoSix, ?_, ?_⟩
  · -- errConst ≥ᵣ 0
    have hT0 : realZero ≤ᵣ realSub T realZero :=
      realLe_congr (realEquiv_refl _) (realEquiv_symm (realSub_zero T)) h0T
    have hInvNn : realZero ≤ᵣ realInvPos realOne hOnePos :=
      (cmo_pos_and_invPos_nonneg hOnePos).2
    exact realMul_nonneg hT0
      (realMul_nonneg hInvNn
        (realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg 2)
          (realSq_nonneg _)))
  · intro N h hhPos hGridEnd
    exact stiffMidpointGrid_converges_explicit_of_c3 twoNodeJosephsonPicardNet hOnePos hOnePos
      htPos hSolC3 twoNodeJosephsonPicardNet_isLipschitz (fun _ => realLe_refl realOne)
      N hhPos hGridEnd (fun i => by
        cases cmo_fin2_cases i with
        | inl hi0 => rw [hi0]; exact realEquiv_symm hInitPair.1
        | inr hi1 => rw [hi1]; exact realEquiv_symm hInitPair.2)

end AxiomaticCircuits
