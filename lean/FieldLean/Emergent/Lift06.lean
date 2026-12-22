import FieldLean.Core
import FieldLean.Categorical
import FieldLean.UniversalMath
import FieldLean.DiscoveredTheorems
import FieldLean.Emergent.Lift01


set_option autoImplicit false

namespace AxiomaticCircuits
universe u

/-!
# FieldLean.Emergent.Lift06
Order-free lifting of Dual Nonlinear & Forced RLC-Diode Simulators,
Ideal/Leakage Transformers, and Zero-Anchored Nonlinear Constitutive Laws
across `m177_CommRingCore R`, `[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`,
and `m186d_Jet2 GF5`.
-/

/-! ## Section 1: Ring-Level Helper Identities -/

private theorem lift06_ring_mul_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul a C.zero = C.zero :=
  lift_ring_mul_zero C a

private theorem lift06_ring_mul_add_right {R : Type u} (C : m177_CommRingCore R)
    (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  calc C.mul (C.add a b) c
      = C.mul c (C.add a b) := C.mul_comm _ _
    _ = C.add (C.mul c a) (C.mul c b) := C.left_distrib c a b
    _ = C.add (C.mul a c) (C.mul b c) := by rw [C.mul_comm c a, C.mul_comm c b]

private theorem lift06_ring_mul_neg_right {R : Type u} (C : m177_CommRingCore R)
    (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := lift_ring_mul_neg C a b

private theorem lift06_ring_mul_neg_left {R : Type u} (C : m177_CommRingCore R)
    (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, lift06_ring_mul_neg_right, C.mul_comm]

private theorem lift06_ring_mul_sub {R : Type u} (C : m177_CommRingCore R)
    (a b c : R) :
    C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c) := lift_ring_mul_sub C a b c

private theorem lift06_ring_add_sub_cancel_right {R : Type u} (C : m177_CommRingCore R)
    (a b : R) :
    C.sub (C.add a b) b = a := by
  rw [C.sub_def, C.add_assoc, C.add_neg_cancel, C.add_zero]

private theorem lift06_ring_neg_add {R : Type u} (C : m177_CommRingCore R)
    (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := lift01_ring_neg_add C a b

private theorem lift06_ring_neg_neg {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.neg (C.neg a) = a := lift01_ring_neg_neg C a

private theorem lift06_ring_neg_zero {R : Type u} (C : m177_CommRingCore R) :
    C.neg C.zero = C.zero := lift01_ring_neg_zero C

private theorem lift06_ring_add_swap_mid {R : Type u} (C : m177_CommRingCore R)
    (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  calc C.add (C.add a b) (C.add c d)
      = C.add a (C.add b (C.add c d)) := C.add_assoc _ _ _
    _ = C.add a (C.add (C.add b c) d) := by rw [← C.add_assoc b c d]
    _ = C.add a (C.add (C.add c b) d) := by rw [C.add_comm b c]
    _ = C.add a (C.add c (C.add b d)) := by rw [C.add_assoc c b d]
    _ = C.add (C.add a c) (C.add b d) := (C.add_assoc _ _ _).symm

private theorem lift06_ring_finSum_congr {R : Type u} (C : m177_CommRingCore R)
    {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    univRingFinSum C n f = univRingFinSum C n g :=
  univ_semiring_fin_sum_congr (univCommRingToSemiring C) n h

private theorem lift06_ring_finSum_add {R : Type u} (C : m177_CommRingCore R)
    {n : Nat} (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.add (f i) (g i)) =
      C.add (univRingFinSum C n f) (univRingFinSum C n g) :=
  univ_semiring_fin_sum_add (univCommRingToSemiring C) n f g

private theorem lift06_ring_finSum_mul_left {R : Type u} (C : m177_CommRingCore R)
    {n : Nat} (c : R) (f : Fin n → R) :
    univRingFinSum C n (fun i => C.mul c (f i)) =
      C.mul c (univRingFinSum C n f) :=
  (univ_semiring_fin_sum_mul_left (univCommRingToSemiring C) c n f).symm

private theorem lift06_ring_finSum_neg {R : Type u} (C : m177_CommRingCore R)
    {n : Nat} (f : Fin n → R) :
    univRingFinSum C n (fun i => C.neg (f i)) = C.neg (univRingFinSum C n f) := by
  induction n with
  | zero =>
      change C.zero = C.neg C.zero
      exact (lift06_ring_neg_zero C).symm
  | succ k ih =>
      change C.add (univRingFinSum C k (fun i => C.neg (f i.castSucc))) (C.neg (f (Fin.last k))) =
        C.neg (C.add (univRingFinSum C k (fun i => f i.castSucc)) (f (Fin.last k)))
      rw [ih (fun i => f i.castSucc), lift06_ring_neg_add]

private theorem lift06_ring_finSum_sub {R : Type u} (C : m177_CommRingCore R)
    {n : Nat} (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.sub (f i) (g i)) =
      C.sub (univRingFinSum C n f) (univRingFinSum C n g) := by
  have h1 : univRingFinSum C n (fun i => C.sub (f i) (g i)) =
      univRingFinSum C n (fun i => C.add (f i) (C.neg (g i))) :=
    lift06_ring_finSum_congr C (fun i => C.sub_def (f i) (g i))
  rw [h1, lift06_ring_finSum_add, lift06_ring_finSum_neg, C.sub_def]

private theorem lift06_ring_diff_of_sq {R : Type u} (C : m177_CommRingCore R)
    (a b : R) :
    C.mul (C.add a b) (C.sub b a) = C.sub (C.mul b b) (C.mul a a) := by
  calc C.mul (C.add a b) (C.sub b a)
      = C.add (C.mul a (C.sub b a)) (C.mul b (C.sub b a)) := lift06_ring_mul_add_right C a b _
    _ = C.add (C.sub (C.mul a b) (C.mul a a)) (C.sub (C.mul b b) (C.mul b a)) := by
          rw [lift06_ring_mul_sub, lift06_ring_mul_sub]
    _ = C.add (C.add (C.mul a b) (C.neg (C.mul a a)))
              (C.add (C.mul b b) (C.neg (C.mul a b))) := by
          rw [C.sub_def, C.sub_def, C.mul_comm b a]
    _ = C.add (C.add (C.mul a b) (C.neg (C.mul a a)))
              (C.add (C.neg (C.mul a b)) (C.mul b b)) := by
          rw [C.add_comm (C.mul b b) (C.neg (C.mul a b))]
    _ = C.add (C.add (C.mul a b) (C.neg (C.mul a b)))
              (C.add (C.neg (C.mul a a)) (C.mul b b)) :=
          lift06_ring_add_swap_mid C _ _ _ _
    _ = C.add C.zero (C.add (C.mul b b) (C.neg (C.mul a a))) := by
          rw [C.add_neg_cancel, C.add_comm (C.neg (C.mul a a)) (C.mul b b)]
    _ = C.sub (C.mul b b) (C.mul a a) := by rw [C.zero_add, C.sub_def]

/-! ## Section 2: All 12 Order-Free Nonlinear Constitutive Law Structures -/

structure lift06_NonlinearCapLaw {R : Type u} (C : m177_CommRingCore R)
    (q_C U_C : R → R) (v_bar : R → R → R) : Prop where
  diag_eq : ∀ v, v_bar v v = v
  secant_eq : ∀ v0 v1, C.mul (v_bar v0 v1) (C.sub (q_C v1) (q_C v0)) = C.sub (U_C v1) (U_C v0)

structure lift06_NonlinearIndLaw {R : Type u} (C : m177_CommRingCore R)
    (Phi_L U_L : R → R) (i_bar : R → R → R) : Prop where
  diag_eq : ∀ i, i_bar i i = i
  secant_eq : ∀ i0 i1, C.mul (i_bar i0 i1) (C.sub (Phi_L i1) (Phi_L i0)) = C.sub (U_L i1) (U_L i0)

structure lift06_BoltzmannExpLaw {R : Type u} (C : m177_CommRingCore R)
    (exp : R → R) : Prop where
  exp_zero : exp C.zero = C.one

structure lift06_HomomorphicBoltzmannExpLaw {R : Type u} (C : m177_CommRingCore R)
    (exp : R → R) extends lift06_BoltzmannExpLaw C exp : Prop where
  exp_add : ∀ x y, exp (C.add x y) = C.mul (exp x) (exp y)

structure lift06_AlgebraicConvexBoltzmannExpLaw {R : Type u} (C : m177_CommRingCore R)
    (exp : R → R) where
  toHom : lift06_HomomorphicBoltzmannExpLaw C exp
  bregman_root : R → R
  bregman_sq : ∀ x, exp x = C.add (C.add C.one x) (C.mul (bregman_root x) (bregman_root x))

structure lift06_BrillouinTanhLaw {R : Type u} (C : m177_CommRingCore R)
    (tanh : R → R) : Prop where
  tanh_zero : tanh C.zero = C.zero

structure lift06_JosephsonTrigLaw {R : Type u} (C : m177_CommRingCore R) where
  sinJ : R → R
  cosJ : R → R
  sincHalfDiff : R → R → R
  half : R
  two_half : C.add half half = C.one
  pythagoras : ∀ phi, C.add (C.mul (sinJ phi) (sinJ phi)) (C.mul (cosJ phi) (cosJ phi)) = C.one
  sin_zero : sinJ C.zero = C.zero
  cos_zero : cosJ C.zero = C.one
  sinc_diag : ∀ phi, sincHalfDiff phi phi = C.one
  cos_diff_secant : ∀ phi0 phi1,
    C.sub (C.sub C.one (cosJ phi1)) (C.sub C.one (cosJ phi0)) =
      C.mul (C.mul (sinJ (C.mul half (C.add phi0 phi1))) (sincHalfDiff phi0 phi1))
            (C.sub phi1 phi0)

structure lift06_IntercalationGibbsLaw {R : Type u} (C : m177_CommRingCore R)
    (mu_ocv G_chem : R → R) (mu_sec : R → R → R) : Prop where
  diag_eq : ∀ q, mu_sec q q = mu_ocv q
  secant_eq : ∀ q0 q1, C.mul (C.sub q1 q0) (mu_sec q0 q1) = C.sub (G_chem q1) (G_chem q0)

structure lift06_IsBertottiExcessLaw {R : Type u} (C : m177_CommRingCore R)
    (i_exc : R → R) : Prop where
  zero_at_zero : i_exc C.zero = C.zero

structure lift06_IsButlerVolmerOverpotential {R : Type u} (C : m177_CommRingCore R)
    (eta_BV : R → R) : Prop where
  zero_current : eta_BV C.zero = C.zero

structure lift06_IsDriftDiffusionDiode {R : Type u} (C : m177_CommRingCore R)
    (i_D : R → R) : Prop where
  zero_bias : i_D C.zero = C.zero

structure lift06_m164_IsPassiveMonotoneBranch {R : Type u} (C : m177_CommRingCore R)
    (i_e : R → R) : Prop where
  zero_at_zero : i_e C.zero = C.zero

/-- Order-free bundle covering all 16 structural projection/identity theorems
    across the 12 constitutive law structures over any `m177_CommRingCore R`. -/
theorem lift06_constitutive_laws_order_free_bundle {R : Type u} (C : m177_CommRingCore R)
    {q_C U_C Phi_L U_L exp tanh mu_ocv G_chem i_exc eta_BV i_D i_e : R → R}
    {v_bar i_bar mu_sec : R → R → R}
    (hCap : lift06_NonlinearCapLaw C q_C U_C v_bar)
    (hInd : lift06_NonlinearIndLaw C Phi_L U_L i_bar)
    (hExp : lift06_AlgebraicConvexBoltzmannExpLaw C exp)
    (hTanh : lift06_BrillouinTanhLaw C tanh)
    (hJos : lift06_JosephsonTrigLaw C)
    (hGibbs : lift06_IntercalationGibbsLaw C mu_ocv G_chem mu_sec)
    (hBert : lift06_IsBertottiExcessLaw C i_exc)
    (hBV : lift06_IsButlerVolmerOverpotential C eta_BV)
    (hDD : lift06_IsDriftDiffusionDiode C i_D)
    (hPass : lift06_m164_IsPassiveMonotoneBranch C i_e) :
    (∀ v, v_bar v v = v) ∧
    (∀ v0 v1, C.mul (v_bar v0 v1) (C.sub (q_C v1) (q_C v0)) = C.sub (U_C v1) (U_C v0)) ∧
    (∀ i, i_bar i i = i) ∧
    (∀ i0 i1, C.mul (i_bar i0 i1) (C.sub (Phi_L i1) (Phi_L i0)) = C.sub (U_L i1) (U_L i0)) ∧
    (hExp.toHom.tolift06_BoltzmannExpLaw.exp_zero = hExp.toHom.exp_zero) ∧
    (exp C.zero = C.one) ∧
    (tanh C.zero = C.zero) ∧
    (hJos.cosJ C.zero = C.one ∧ hJos.sinJ C.zero = C.zero ∧ ∀ p, hJos.sincHalfDiff p p = C.one) ∧
    (∀ q, mu_sec q q = mu_ocv q) ∧
    (i_exc C.zero = C.zero ∧ eta_BV C.zero = C.zero ∧ i_D C.zero = C.zero ∧ i_e C.zero = C.zero) :=
  ⟨hCap.diag_eq, hCap.secant_eq, hInd.diag_eq, hInd.secant_eq,
   rfl, hExp.toHom.exp_zero, hTanh.tanh_zero,
   ⟨hJos.cos_zero, hJos.sin_zero, hJos.sinc_diag⟩,
   hGibbs.diag_eq,
   ⟨hBert.zero_at_zero, hBV.zero_current, hDD.zero_bias, hPass.zero_at_zero⟩⟩

/-! ## Section 3: Universal Weil 2-Jet Taylor-Secant Functor -/

/-- Universal Weil 2-jet Taylor prolongation functor:
    `F_jet(x₀ + x₁ε + x₂ε²) = ⟨f(x₀), f'(x₀)x₁, f'(x₀)x₂ + half · f''(x₀) · x₁²⟩`. -/
def lift06_jet2TaylorProlong {R : Type u} (C : m177_CommRingCore R)
    (half : R) (f f' f'' : R → R) (x : m186d_Jet2 R) : m186d_Jet2 R :=
  ⟨f x.val,
   C.mul (f' x.val) x.d1,
   C.add (C.mul (f' x.val) x.d2) (C.mul half (C.mul (f'' x.val) (C.mul x.d1 x.d1)))⟩

/-- Exponential prolongation on `m186d_Jet2 R` with `exp' = exp'' = exp`:
    `exp_jet(a₀ + a₁ε + a₂ε²) = ⟨exp a₀, exp a₀ · a₁, exp a₀ · (a₂ + half · a₁²)⟩`. -/
def lift06_jet2Exp {R : Type u} (C : m177_CommRingCore R)
    (half : R) (exp : R → R) : m186d_Jet2 R → m186d_Jet2 R :=
  lift06_jet2TaylorProlong C half exp exp exp

/-- Zero-anchoring preservation and exponential homomorphism lifting on `m186d_Jet2 R`. -/
theorem lift06_jet2_taylor_zero_anchored_and_exp_hom {R : Type u}
    (C : m177_CommRingCore R) (half : R) (hTwo : C.add half half = C.one)
    {f f' f'' exp : R → R}
    (hf0 : f C.zero = C.zero)
    (hExp : lift06_HomomorphicBoltzmannExpLaw C exp) :
    lift06_BrillouinTanhLaw (disc_ringJet2CommRingCore C)
      (lift06_jet2TaylorProlong C half f f' f'') ∧
    lift06_IsBertottiExcessLaw (disc_ringJet2CommRingCore C)
      (lift06_jet2TaylorProlong C half f f' f'') ∧
    lift06_IsButlerVolmerOverpotential (disc_ringJet2CommRingCore C)
      (lift06_jet2TaylorProlong C half f f' f'') ∧
    lift06_IsDriftDiffusionDiode (disc_ringJet2CommRingCore C)
      (lift06_jet2TaylorProlong C half f f' f'') ∧
    lift06_m164_IsPassiveMonotoneBranch (disc_ringJet2CommRingCore C)
      (lift06_jet2TaylorProlong C half f f' f'') ∧
    lift06_HomomorphicBoltzmannExpLaw (disc_ringJet2CommRingCore C)
      (lift06_jet2Exp C half exp) := by
  have hZero : lift06_jet2TaylorProlong C half f f' f'' (disc_ringJet2Zero C) =
      disc_ringJet2Zero C := by
    change (⟨f C.zero,
             C.mul (f' C.zero) C.zero,
             C.add (C.mul (f' C.zero) C.zero)
                   (C.mul half (C.mul (f'' C.zero) (C.mul C.zero C.zero)))⟩ : m186d_Jet2 R) =
           ⟨C.zero, C.zero, C.zero⟩
    rw [hf0, lift06_ring_mul_zero C, lift06_ring_mul_zero C,
        lift06_ring_mul_zero C, lift06_ring_mul_zero C, C.add_zero]
  have hExp0 : lift06_jet2Exp C half exp (disc_ringJet2Zero C) = disc_ringJet2One C := by
    change (⟨exp C.zero,
             C.mul (exp C.zero) C.zero,
             C.add (C.mul (exp C.zero) C.zero)
                   (C.mul half (C.mul (exp C.zero) (C.mul C.zero C.zero)))⟩ : m186d_Jet2 R) =
           ⟨C.one, C.zero, C.zero⟩
    rw [hExp.exp_zero, lift06_ring_mul_zero C, lift06_ring_mul_zero C,
        lift06_ring_mul_zero C, lift06_ring_mul_zero C, C.add_zero]
  have hExpAdd : ∀ u v : m186d_Jet2 R,
      lift06_jet2Exp C half exp (disc_ringJet2Add C u v) =
        disc_ringJet2Mul C (lift06_jet2Exp C half exp u) (lift06_jet2Exp C half exp v) := by
    intro ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩
    have hEa : exp (C.add u0 v0) = C.mul (exp u0) (exp v0) := hExp.exp_add u0 v0
    have hD1 : C.mul (C.mul (exp u0) (exp v0)) (C.add u1 v1) =
        C.add (C.mul (exp u0) (C.mul (exp v0) v1)) (C.mul (C.mul (exp u0) u1) (exp v0)) := by
      rw [C.left_distrib]
      have t1 : C.mul (C.mul (exp u0) (exp v0)) u1 = C.mul (C.mul (exp u0) u1) (exp v0) := by
        rw [C.mul_assoc, C.mul_comm (exp v0) u1, ← C.mul_assoc]
      have t2 : C.mul (C.mul (exp u0) (exp v0)) v1 = C.mul (exp u0) (C.mul (exp v0) v1) :=
        C.mul_assoc _ _ _
      rw [t1, t2, C.add_comm]
    have hD2 : C.add (C.mul (C.mul (exp u0) (exp v0)) (C.add u2 v2))
          (C.mul half (C.mul (C.mul (exp u0) (exp v0)) (C.mul (C.add u1 v1) (C.add u1 v1)))) =
        C.add
          (C.add
            (C.mul (exp u0) (C.add (C.mul (exp v0) v2) (C.mul half (C.mul (exp v0) (C.mul v1 v1)))))
            (C.mul (C.mul (exp u0) u1) (C.mul (exp v0) v1)))
          (C.mul (C.add (C.mul (exp u0) u2) (C.mul half (C.mul (exp u0) (C.mul u1 u1)))) (exp v0)) := by
      have hSq : C.mul (C.add u1 v1) (C.add u1 v1) =
          C.add (C.add (C.mul u1 u1) (C.mul v1 v1))
                (C.add (C.mul u1 v1) (C.mul u1 v1)) := by
        rw [lift06_ring_mul_add_right, C.left_distrib, C.left_distrib, C.mul_comm v1 u1,
            C.add_comm (C.mul u1 v1) (C.mul v1 v1),
            lift06_ring_add_swap_mid C (C.mul u1 u1) (C.mul u1 v1) (C.mul v1 v1) (C.mul u1 v1)]
      have hHalfTwo : ∀ a : R, C.mul half (C.add a a) = a := by
        intro a
        rw [C.left_distrib, ← lift06_ring_mul_add_right, hTwo, C.one_mul]
      have hLHS_mid :
          C.mul half (C.mul (C.mul (exp u0) (exp v0)) (C.mul (C.add u1 v1) (C.add u1 v1))) =
          C.add (C.add (C.mul half (C.mul (C.mul (exp u0) (exp v0)) (C.mul u1 u1)))
                       (C.mul half (C.mul (C.mul (exp u0) (exp v0)) (C.mul v1 v1))))
                (C.mul (C.mul (exp u0) (exp v0)) (C.mul u1 v1)) := by
        rw [hSq, C.left_distrib, C.left_distrib, C.left_distrib, C.left_distrib]
        congr 1
        rw [← C.mul_assoc, C.mul_comm half, C.mul_assoc, hHalfTwo]
      rw [C.left_distrib, hLHS_mid]
      have r1 : C.mul (exp u0) (C.add (C.mul (exp v0) v2) (C.mul half (C.mul (exp v0) (C.mul v1 v1)))) =
          C.add (C.mul (C.mul (exp u0) (exp v0)) v2)
                (C.mul half (C.mul (C.mul (exp u0) (exp v0)) (C.mul v1 v1))) := by
        rw [C.left_distrib, ← C.mul_assoc (exp u0) (exp v0) v2]
        congr 1
        rw [← C.mul_assoc (exp u0) half, C.mul_comm (exp u0) half,
            C.mul_assoc half (exp u0), ← C.mul_assoc (exp u0) (exp v0)]
      have r2 : C.mul (C.mul (exp u0) u1) (C.mul (exp v0) v1) =
          C.mul (C.mul (exp u0) (exp v0)) (C.mul u1 v1) := by
        calc C.mul (C.mul (exp u0) u1) (C.mul (exp v0) v1)
            = C.mul (exp u0) (C.mul u1 (C.mul (exp v0) v1)) := C.mul_assoc _ _ _
          _ = C.mul (exp u0) (C.mul (C.mul u1 (exp v0)) v1) := by rw [← C.mul_assoc u1 (exp v0) v1]
          _ = C.mul (exp u0) (C.mul (C.mul (exp v0) u1) v1) := by rw [C.mul_comm u1 (exp v0)]
          _ = C.mul (exp u0) (C.mul (exp v0) (C.mul u1 v1)) := by rw [C.mul_assoc (exp v0) u1 v1]
          _ = C.mul (C.mul (exp u0) (exp v0)) (C.mul u1 v1) := (C.mul_assoc _ _ _).symm
      have r3 : C.mul (C.add (C.mul (exp u0) u2) (C.mul half (C.mul (exp u0) (C.mul u1 u1)))) (exp v0) =
          C.add (C.mul (C.mul (exp u0) (exp v0)) u2)
                (C.mul half (C.mul (C.mul (exp u0) (exp v0)) (C.mul u1 u1))) := by
        rw [lift06_ring_mul_add_right]
        congr 1
        · rw [C.mul_assoc, C.mul_comm u2 (exp v0), ← C.mul_assoc]
        · rw [C.mul_assoc half, C.mul_assoc (exp u0),
              C.mul_comm (C.mul u1 u1) (exp v0), ← C.mul_assoc (exp u0) (exp v0)]
      rw [r1, r2, r3]
      let pU2 := C.mul (C.mul (exp u0) (exp v0)) u2
      let pV2 := C.mul (C.mul (exp u0) (exp v0)) v2
      let pU1 := C.mul half (C.mul (C.mul (exp u0) (exp v0)) (C.mul u1 u1))
      let pV1 := C.mul half (C.mul (C.mul (exp u0) (exp v0)) (C.mul v1 v1))
      let pUV := C.mul (C.mul (exp u0) (exp v0)) (C.mul u1 v1)
      change C.add (C.add pU2 pV2) (C.add (C.add pU1 pV1) pUV) =
             C.add (C.add (C.add pV2 pV1) pUV) (C.add pU2 pU1)
      calc C.add (C.add pU2 pV2) (C.add (C.add pU1 pV1) pUV)
          = C.add (C.add pU2 (C.add pU1 pV1)) (C.add pV2 pUV) :=
              lift06_ring_add_swap_mid C pU2 pV2 (C.add pU1 pV1) pUV
        _ = C.add (C.add (C.add pU2 pU1) pV1) (C.add pV2 pUV) := by rw [← C.add_assoc pU2 pU1 pV1]
        _ = C.add (C.add (C.add pU2 pU1) pV2) (C.add pV1 pUV) :=
              lift06_ring_add_swap_mid C (C.add pU2 pU1) pV1 pV2 pUV
        _ = C.add (C.add pU2 pU1) (C.add pV2 (C.add pV1 pUV)) := C.add_assoc _ _ _
        _ = C.add (C.add (C.add pV2 pV1) pUV) (C.add pU2 pU1) := by
              rw [← C.add_assoc pV2 pV1 pUV, C.add_comm]
    change (⟨exp (C.add u0 v0),
             C.mul (exp (C.add u0 v0)) (C.add u1 v1),
             C.add (C.mul (exp (C.add u0 v0)) (C.add u2 v2))
                   (C.mul half (C.mul (exp (C.add u0 v0)) (C.mul (C.add u1 v1) (C.add u1 v1))))⟩ :
             m186d_Jet2 R) = _
    rw [hEa, hD1, hD2]
    rfl
  exact ⟨⟨hZero⟩, ⟨hZero⟩, ⟨hZero⟩, ⟨hZero⟩, ⟨hZero⟩, ⟨⟨hExp0⟩, hExpAdd⟩⟩

/-- Lifting Josephson `sin²+cos²=1` & `sinc_diag`, plus exact quadratic
    `NonlinearCapLaw`, `NonlinearIndLaw`, and `IntercalationGibbsLaw` secant laws
    to `m186d_Jet2 R`. -/
theorem lift06_jet2_josephson_and_poly_secant_laws {R : Type u}
    (C : m177_CommRingCore R) (half : R) (hTwo : C.add half half = C.one)
    (J : lift06_JosephsonTrigLaw C) :
    let Jc := disc_ringJet2CommRingCore C
    let sinJet := lift06_jet2TaylorProlong C half J.sinJ J.cosJ (fun x => C.neg (J.sinJ x))
    let cosJet := lift06_jet2TaylorProlong C half J.cosJ (fun x => C.neg (J.sinJ x))
                    (fun x => C.neg (J.cosJ x))
    let Uquad := fun x : m186d_Jet2 R =>
      disc_ringJet2Mul C (disc_ringJet2Const C half) (disc_ringJet2Mul C x x)
    let mid := fun x0 x1 : m186d_Jet2 R =>
      disc_ringJet2Mul C (disc_ringJet2Const C half) (disc_ringJet2Add C x0 x1)
    (∀ u : m186d_Jet2 R,
      Jc.add (Jc.mul (sinJet u) (sinJet u)) (Jc.mul (cosJet u) (cosJet u)) = Jc.one) ∧
    (sinJet Jc.zero = Jc.zero ∧ cosJet Jc.zero = Jc.one) ∧
    lift06_NonlinearCapLaw Jc id Uquad mid ∧
    lift06_NonlinearIndLaw Jc id Uquad mid ∧
    lift06_IntercalationGibbsLaw Jc id Uquad mid := by
  let Jc := disc_ringJet2CommRingCore C
  let sinJet := lift06_jet2TaylorProlong C half J.sinJ J.cosJ (fun x => C.neg (J.sinJ x))
  let cosJet := lift06_jet2TaylorProlong C half J.cosJ (fun x => C.neg (J.sinJ x))
                  (fun x => C.neg (J.cosJ x))
  have hPyth : ∀ u : m186d_Jet2 R,
      Jc.add (Jc.mul (sinJet u) (sinJet u)) (Jc.mul (cosJet u) (cosJet u)) = Jc.one := by
    intro ⟨u0, u1, u2⟩
    let s := J.sinJ u0
    let c := J.cosJ u0
    have hVal : C.add (C.mul s s) (C.mul c c) = C.one := J.pythagoras u0
    have hD1 : C.add (C.add (C.mul s (C.mul c u1)) (C.mul (C.mul c u1) s))
                     (C.add (C.mul c (C.mul (C.neg s) u1)) (C.mul (C.mul (C.neg s) u1) c)) =
        C.zero := by
      have t1 : C.mul s (C.mul c u1) = C.mul (C.mul s c) u1 := (C.mul_assoc _ _ _).symm
      have t2 : C.mul (C.mul c u1) s = C.mul (C.mul s c) u1 := by
        rw [C.mul_assoc, C.mul_comm u1 s, ← C.mul_assoc, C.mul_comm c s]
      have t3 : C.mul c (C.mul (C.neg s) u1) = C.neg (C.mul (C.mul s c) u1) := by
        rw [lift06_ring_mul_neg_left, lift06_ring_mul_neg_right,
            ← C.mul_assoc, C.mul_comm c s]
      have t4 : C.mul (C.mul (C.neg s) u1) c = C.neg (C.mul (C.mul s c) u1) := by
        rw [lift06_ring_mul_neg_left, lift06_ring_mul_neg_left,
            C.mul_assoc, C.mul_comm u1 c, ← C.mul_assoc]
      rw [t1, t2, t3, t4, ← lift06_ring_neg_add, C.add_neg_cancel]
    have hD2 :
        C.add
          (C.add (C.add (C.mul s (C.add (C.mul c u2) (C.mul half (C.mul (C.neg s) (C.mul u1 u1)))))
                        (C.mul (C.mul c u1) (C.mul c u1)))
                 (C.mul (C.add (C.mul c u2) (C.mul half (C.mul (C.neg s) (C.mul u1 u1)))) s))
          (C.add (C.add (C.mul c (C.add (C.mul (C.neg s) u2) (C.mul half (C.mul (C.neg c) (C.mul u1 u1)))))
                        (C.mul (C.mul (C.neg s) u1) (C.mul (C.neg s) u1)))
                 (C.mul (C.add (C.mul (C.neg s) u2) (C.mul half (C.mul (C.neg c) (C.mul u1 u1)))) c)) =
        C.zero := by
      let q := C.mul u1 u1
      let sc := C.mul (C.mul s c) u2
      let s2q := C.mul (C.mul s s) q
      let c2q := C.mul (C.mul c c) q
      have hHalfSum : ∀ a : R, C.add (C.mul half a) (C.mul half a) = a := by
        intro a; rw [← lift06_ring_mul_add_right, hTwo, C.one_mul]
      have hS1 : C.mul s (C.add (C.mul c u2) (C.mul half (C.mul (C.neg s) q))) =
          C.add sc (C.neg (C.mul half s2q)) := by
        rw [C.left_distrib, ← C.mul_assoc s c u2]
        congr 1
        rw [lift06_ring_mul_neg_left, lift06_ring_mul_neg_right, lift06_ring_mul_neg_right]
        congr 1
        rw [← C.mul_assoc s half, C.mul_comm s half, C.mul_assoc half s, ← C.mul_assoc s s]
      have hS2 : C.mul (C.mul c u1) (C.mul c u1) = c2q := by
        calc C.mul (C.mul c u1) (C.mul c u1)
            = C.mul c (C.mul u1 (C.mul c u1)) := C.mul_assoc _ _ _
          _ = C.mul c (C.mul (C.mul u1 c) u1) := by rw [← C.mul_assoc u1 c u1]
          _ = C.mul c (C.mul (C.mul c u1) u1) := by rw [C.mul_comm u1 c]
          _ = C.mul c (C.mul c q) := by rw [C.mul_assoc c u1 u1]
          _ = c2q := (C.mul_assoc _ _ _).symm
      have hC1 : C.mul c (C.add (C.mul (C.neg s) u2) (C.mul half (C.mul (C.neg c) q))) =
          C.add (C.neg sc) (C.neg (C.mul half c2q)) := by
        rw [C.left_distrib, lift06_ring_mul_neg_left, lift06_ring_mul_neg_right,
            ← C.mul_assoc c s u2, C.mul_comm c s]
        congr 1
        rw [lift06_ring_mul_neg_left, lift06_ring_mul_neg_right, lift06_ring_mul_neg_right]
        congr 1
        rw [← C.mul_assoc c half, C.mul_comm c half, C.mul_assoc half c, ← C.mul_assoc c c]
      have hC2 : C.mul (C.mul (C.neg s) u1) (C.mul (C.neg s) u1) = s2q := by
        rw [lift06_ring_mul_neg_left, lift06_ring_mul_neg_left, lift06_ring_mul_neg_right,
            lift06_ring_neg_neg]
        calc C.mul (C.mul s u1) (C.mul s u1)
            = C.mul s (C.mul u1 (C.mul s u1)) := C.mul_assoc _ _ _
          _ = C.mul s (C.mul (C.mul u1 s) u1) := by rw [← C.mul_assoc u1 s u1]
          _ = C.mul s (C.mul (C.mul s u1) u1) := by rw [C.mul_comm u1 s]
          _ = C.mul s (C.mul s q) := by rw [C.mul_assoc s u1 u1]
          _ = s2q := (C.mul_assoc _ _ _).symm
      rw [C.mul_comm (C.add (C.mul c u2) _) s,
          C.mul_comm (C.add (C.mul (C.neg s) u2) _) c,
          hS1, hS2, hC1, hC2]
      have hPair : ∀ (x y z : R),
          C.add (C.add (C.add x (C.neg (C.mul half y))) z) (C.add x (C.neg (C.mul half y))) =
          C.add (C.add x x) (C.add z (C.neg y)) := by
        intro x y z
        calc C.add (C.add (C.add x (C.neg (C.mul half y))) z) (C.add x (C.neg (C.mul half y)))
            = C.add (C.add (C.add x (C.neg (C.mul half y)))
                           (C.add x (C.neg (C.mul half y)))) z := by
                rw [C.add_assoc, C.add_comm z, ← C.add_assoc]
          _ = C.add (C.add (C.add x x)
                           (C.add (C.neg (C.mul half y)) (C.neg (C.mul half y)))) z := by
                rw [lift06_ring_add_swap_mid C x _ x _]
          _ = C.add (C.add (C.add x x) (C.neg y)) z := by
                rw [← lift06_ring_neg_add, hHalfSum]
          _ = C.add (C.add x x) (C.add z (C.neg y)) := by
                rw [C.add_assoc, C.add_comm (C.neg y) z]
      rw [hPair sc s2q c2q, hPair (C.neg sc) c2q s2q, ← lift06_ring_neg_add]
      rw [lift06_ring_add_swap_mid C (C.add sc sc) _ (C.neg (C.add sc sc)) _,
          C.add_neg_cancel, C.zero_add,
          lift06_ring_add_swap_mid C c2q (C.neg s2q) s2q (C.neg c2q),
          C.add_comm (C.neg s2q) (C.neg c2q),
          ← lift06_ring_neg_add, C.add_neg_cancel]
    change (⟨C.add (C.mul s s) (C.mul c c),
             C.add (C.add (C.mul s (C.mul c u1)) (C.mul (C.mul c u1) s))
                   (C.add (C.mul c (C.mul (C.neg s) u1)) (C.mul (C.mul (C.neg s) u1) c)),
             C.add
               (C.add (C.add (C.mul s (C.add (C.mul c u2) (C.mul half (C.mul (C.neg s) (C.mul u1 u1)))))
                             (C.mul (C.mul c u1) (C.mul c u1)))
                      (C.mul (C.add (C.mul c u2) (C.mul half (C.mul (C.neg s) (C.mul u1 u1)))) s))
               (C.add (C.add (C.mul c (C.add (C.mul (C.neg s) u2) (C.mul half (C.mul (C.neg c) (C.mul u1 u1)))))
                             (C.mul (C.mul (C.neg s) u1) (C.mul (C.neg s) u1)))
                      (C.mul (C.add (C.mul (C.neg s) u2) (C.mul half (C.mul (C.neg c) (C.mul u1 u1)))) c))⟩ :
             m186d_Jet2 R) = ⟨C.one, C.zero, C.zero⟩
    rw [hVal, hD1, hD2]
  have hSin0 : sinJet Jc.zero = Jc.zero := by
    change (⟨J.sinJ C.zero, C.mul (J.cosJ C.zero) C.zero,
             C.add (C.mul (J.cosJ C.zero) C.zero)
                   (C.mul half (C.mul (C.neg (J.sinJ C.zero)) (C.mul C.zero C.zero)))⟩ : m186d_Jet2 R) =
           ⟨C.zero, C.zero, C.zero⟩
    rw [J.sin_zero, lift06_ring_mul_zero C, lift06_ring_mul_zero C,
        lift06_ring_mul_zero C, lift06_ring_mul_zero C, C.add_zero]
  have hCos0 : cosJet Jc.zero = Jc.one := by
    change (⟨J.cosJ C.zero, C.mul (C.neg (J.sinJ C.zero)) C.zero,
             C.add (C.mul (C.neg (J.sinJ C.zero)) C.zero)
                   (C.mul half (C.mul (C.neg (J.cosJ C.zero)) (C.mul C.zero C.zero)))⟩ : m186d_Jet2 R) =
           ⟨C.one, C.zero, C.zero⟩
    rw [J.cos_zero, lift06_ring_mul_zero C, lift06_ring_mul_zero C,
        lift06_ring_mul_zero C, lift06_ring_mul_zero C, C.add_zero]
  let Uquad : m186d_Jet2 R → m186d_Jet2 R :=
    fun x => Jc.mul (disc_ringJet2Const C half) (Jc.mul x x)
  let mid : m186d_Jet2 R → m186d_Jet2 R → m186d_Jet2 R :=
    fun x0 x1 => Jc.mul (disc_ringJet2Const C half) (Jc.add x0 x1)
  have hTwoJet : Jc.add (disc_ringJet2Const C half) (disc_ringJet2Const C half) = Jc.one := by
    change (⟨C.add half half, C.add C.zero C.zero, C.add C.zero C.zero⟩ : m186d_Jet2 R) =
           ⟨C.one, C.zero, C.zero⟩
    rw [hTwo, C.add_zero]
  have hDiag : ∀ x : m186d_Jet2 R, mid x x = x := by
    intro x
    change Jc.mul (disc_ringJet2Const C half) (Jc.add x x) = x
    rw [Jc.left_distrib, ← lift06_ring_mul_add_right Jc, hTwoJet, Jc.one_mul]
  have hSecant : ∀ x0 x1 : m186d_Jet2 R,
      Jc.mul (mid x0 x1) (Jc.sub x1 x0) = Jc.sub (Uquad x1) (Uquad x0) := by
    intro x0 x1
    change Jc.mul (Jc.mul (disc_ringJet2Const C half) (Jc.add x0 x1)) (Jc.sub x1 x0) =
           Jc.sub (Jc.mul (disc_ringJet2Const C half) (Jc.mul x1 x1))
                  (Jc.mul (disc_ringJet2Const C half) (Jc.mul x0 x0))
    rw [Jc.mul_assoc, lift06_ring_diff_of_sq Jc x0 x1, lift06_ring_mul_sub Jc]
  have hGibbsSecant : ∀ q0 q1 : m186d_Jet2 R,
      Jc.mul (Jc.sub q1 q0) (mid q0 q1) = Jc.sub (Uquad q1) (Uquad q0) := by
    intro q0 q1; rw [Jc.mul_comm]; exact hSecant q0 q1
  exact ⟨hPyth, ⟨hSin0, hCos0⟩, ⟨hDiag, hSecant⟩, ⟨hDiag, hSecant⟩, ⟨hDiag, hGibbsSecant⟩⟩

/-! ## Section 4: Lifted Transformer Laws (Reciprocity, Determinant, MMF Midpoint) -/

def lift06_txMMF {R : Type u} (C : m177_CommRingCore R)
    (N1 N2 i1 i2 : R) : R :=
  C.add (C.mul N1 i1) (C.mul N2 i2)

theorem lift06_transformer_emergent_reciprocity {R : Type u} (C : m177_CommRingCore R)
    (N1 N2 dphi_c : R) :
    C.mul N1 (C.mul N2 dphi_c) = C.mul N2 (C.mul N1 dphi_c) := by
  rw [← C.mul_assoc, C.mul_comm N1 N2, C.mul_assoc]

theorem lift06_transformer_det_expand {R : Type u} (C : m177_CommRingCore R)
    (Ll1 Ll2 N1 N2 dphi_c : R) :
    C.sub (C.mul (C.add Ll1 (C.mul (C.mul N1 N1) dphi_c))
                 (C.add Ll2 (C.mul (C.mul N2 N2) dphi_c)))
          (C.mul (C.mul N1 (C.mul N2 dphi_c)) (C.mul N1 (C.mul N2 dphi_c))) =
      C.add (C.mul Ll1 Ll2)
            (C.mul (C.add (C.mul Ll1 (C.mul N2 N2)) (C.mul Ll2 (C.mul N1 N1))) dphi_c) := by
  let n1sq := C.mul N1 N1
  let n2sq := C.mul N2 N2
  have hMsq : C.mul (C.mul N1 (C.mul N2 dphi_c)) (C.mul N1 (C.mul N2 dphi_c)) =
      C.mul (C.mul n1sq dphi_c) (C.mul n2sq dphi_c) := by
    have h4 : ∀ a b c d : R, C.mul (C.mul a b) (C.mul c d) = C.mul (C.mul a c) (C.mul b d) := by
      intro a b c d
      calc C.mul (C.mul a b) (C.mul c d)
          = C.mul a (C.mul b (C.mul c d)) := C.mul_assoc _ _ _
        _ = C.mul a (C.mul (C.mul b c) d) := by rw [← C.mul_assoc b c d]
        _ = C.mul a (C.mul (C.mul c b) d) := by rw [C.mul_comm b c]
        _ = C.mul a (C.mul c (C.mul b d)) := by rw [C.mul_assoc c b d]
        _ = C.mul (C.mul a c) (C.mul b d) := (C.mul_assoc _ _ _).symm
    calc C.mul (C.mul N1 (C.mul N2 dphi_c)) (C.mul N1 (C.mul N2 dphi_c))
        = C.mul n1sq (C.mul (C.mul N2 dphi_c) (C.mul N2 dphi_c)) := h4 N1 _ N1 _
      _ = C.mul n1sq (C.mul n2sq (C.mul dphi_c dphi_c)) := by rw [h4 N2 dphi_c N2 dphi_c]
      _ = C.mul (C.mul n1sq n2sq) (C.mul dphi_c dphi_c) := (C.mul_assoc _ _ _).symm
      _ = C.mul (C.mul n1sq dphi_c) (C.mul n2sq dphi_c) := by
            rw [h4 n1sq n2sq dphi_c dphi_c, C.mul_comm n2sq dphi_c]
  have hMid : C.add (C.mul Ll1 (C.mul n2sq dphi_c)) (C.mul Ll2 (C.mul n1sq dphi_c)) =
      C.mul (C.add (C.mul Ll1 n2sq) (C.mul Ll2 n1sq)) dphi_c := by
    rw [lift06_ring_mul_add_right, C.mul_assoc Ll1 n2sq dphi_c, C.mul_assoc Ll2 n1sq dphi_c]
  rw [lift06_ring_mul_add_right, C.left_distrib, C.left_distrib, hMsq,
      C.mul_comm (C.mul n1sq dphi_c) Ll2]
  change C.sub (C.add (C.add (C.mul Ll1 Ll2) (C.mul Ll1 (C.mul n2sq dphi_c)))
                      (C.add (C.mul Ll2 (C.mul n1sq dphi_c))
                             (C.mul (C.mul n1sq dphi_c) (C.mul n2sq dphi_c))))
               (C.mul (C.mul n1sq dphi_c) (C.mul n2sq dphi_c)) = _
  rw [← C.add_assoc (C.add (C.mul Ll1 Ll2) (C.mul Ll1 (C.mul n2sq dphi_c)))
                    (C.mul Ll2 (C.mul n1sq dphi_c))
                    (C.mul (C.mul n1sq dphi_c) (C.mul n2sq dphi_c)),
      lift06_ring_add_sub_cancel_right C,
      C.add_assoc, hMid]

theorem lift06_txIBar_eq_midpoint_of_mmf_eq {R : Type u} (C : m177_CommRingCore R)
    [DecidableEq R] (half : R)
    (N1 N2 i1_0 i1_1 i2_0 i2_1 : R)
    (hEq : lift06_txMMF C N1 N2 i1_1 i2_1 = lift06_txMMF C N1 N2 i1_0 i2_0) :
    (if lift06_txMMF C N1 N2 i1_1 i2_1 = lift06_txMMF C N1 N2 i1_0 i2_0
     then C.mul half (C.add i1_0 i1_1)
     else i1_0) = C.mul half (C.add i1_0 i1_1) :=
  if_pos hEq

/-! ## Section 5: Lifted `DualNonlinearSimulatorStep` & `ForcedNonlinearRLCDiodeStep` -/

structure lift06_DualNonlinearSimulatorStep {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : CircuitGraph V E) where
  dt : R
  q_C : Fin V → R → R
  U_C : Fin V → R → R
  v_bar : Fin V → R → R → R
  Phi_L : Fin E → R → R
  U_L : Fin E → R → R
  iL_bar_fn : Fin E → R → R → R
  G_cond : Fin E → R
  i_D : Fin E → R → R
  vC_0 : Fin V → R
  vC_1 : Fin V → R
  iL_0 : Fin E → R
  iL_1 : Fin E → R
  phi_bar : Fin V → R
  iC_bar : Fin V → R
  iR_bar : Fin E → R
  iD_bar : Fin E → R
  iL_bar : Fin E → R
  vL_bar : Fin E → R
  iS_bar : Fin V → R
  i_bar : Fin E → R
  h_cap_law : ∀ v, lift06_NonlinearCapLaw C (q_C v) (U_C v) (v_bar v)
  h_ind_law : ∀ e, lift06_NonlinearIndLaw C (Phi_L e) (U_L e) (iL_bar_fn e)
  h_vbar_pot : ∀ v, phi_bar v = v_bar v (vC_0 v) (vC_1 v)
  h_iL_bar_eq : ∀ e, iL_bar e = iL_bar_fn e (iL_0 e) (iL_1 e)
  h_channel_sum : ∀ e, i_bar e = C.add (C.add (iR_bar e) (iD_bar e)) (iL_bar e)
  h_continuity : ∀ v, iC_bar v = C.add (iS_bar v) (univRingDivergence C G i_bar v)
  h_cap_step : ∀ v, C.mul dt (iC_bar v) = C.sub (q_C v (vC_1 v)) (q_C v (vC_0 v))
  h_ind_step : ∀ e, C.mul dt (vL_bar e) = C.sub (Phi_L e (iL_1 e)) (Phi_L e (iL_0 e))
  h_ind_pot : ∀ e, vL_bar e = univRingCoboundary C G phi_bar e
  h_ohm_bar : ∀ e, iR_bar e = C.mul (G_cond e) (univRingCoboundary C G phi_bar e)
  h_diode_bar : ∀ e, iD_bar e = i_D e (univRingCoboundary C G phi_bar e)

/-- Exact discrete energy conservation for `lift06_DualNonlinearSimulatorStep`
    over ANY commutative ring `C : m177_CommRingCore R` (and hence over
    `[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`, and `m186d_Jet2 GF5`). -/
theorem lift06_dual_nonlinear_simulator_energy_conservation {R : Type u}
    (C : m177_CommRingCore R) {V E : Nat} {G : CircuitGraph V E}
    (step : lift06_DualNonlinearSimulatorStep C G) :
    C.add
      (C.add
        (univRingFinSum C V (fun v => C.sub (step.U_C v (step.vC_1 v)) (step.U_C v (step.vC_0 v))))
        (univRingFinSum C E (fun e => C.sub (step.U_L e (step.iL_1 e)) (step.U_L e (step.iL_0 e)))))
      (C.mul step.dt
        (C.add
          (univRingFinSum C E (fun e =>
            C.mul (step.G_cond e)
              (C.mul (univRingCoboundary C G step.phi_bar e)
                     (univRingCoboundary C G step.phi_bar e))))
          (univRingFinSum C E (fun e =>
            C.mul (univRingCoboundary C G step.phi_bar e)
                  (step.i_D e (univRingCoboundary C G step.phi_bar e)))))) =
    C.mul step.dt (univRingDot C step.phi_bar step.iS_bar) := by
  have hCapTerm :
      univRingFinSum C V (fun v => C.sub (step.U_C v (step.vC_1 v)) (step.U_C v (step.vC_0 v))) =
      C.mul step.dt (univRingDot C step.phi_bar step.iC_bar) := by
    calc univRingFinSum C V (fun v => C.sub (step.U_C v (step.vC_1 v)) (step.U_C v (step.vC_0 v)))
        = univRingFinSum C V (fun v =>
            C.mul (step.phi_bar v) (C.sub (step.q_C v (step.vC_1 v)) (step.q_C v (step.vC_0 v)))) :=
          lift06_ring_finSum_congr C (fun v => by
            rw [step.h_vbar_pot v, (step.h_cap_law v).secant_eq])
      _ = univRingFinSum C V (fun v => C.mul step.dt (C.mul (step.phi_bar v) (step.iC_bar v))) :=
          lift06_ring_finSum_congr C (fun v => by
            rw [← step.h_cap_step v, C.mul_comm step.dt (step.iC_bar v),
                ← C.mul_assoc, C.mul_comm (step.phi_bar v) (step.iC_bar v),
                C.mul_comm (C.mul (step.iC_bar v) (step.phi_bar v)) step.dt,
                C.mul_comm (step.iC_bar v) (step.phi_bar v)])
      _ = C.mul step.dt (univRingDot C step.phi_bar step.iC_bar) :=
          lift06_ring_finSum_mul_left C step.dt _
  have hIndTerm :
      univRingFinSum C E (fun e => C.sub (step.U_L e (step.iL_1 e)) (step.U_L e (step.iL_0 e))) =
      C.mul step.dt (univRingDot C (univRingCoboundary C G step.phi_bar) step.iL_bar) := by
    calc univRingFinSum C E (fun e => C.sub (step.U_L e (step.iL_1 e)) (step.U_L e (step.iL_0 e)))
        = univRingFinSum C E (fun e =>
            C.mul (step.iL_bar e) (C.sub (step.Phi_L e (step.iL_1 e)) (step.Phi_L e (step.iL_0 e)))) :=
          lift06_ring_finSum_congr C (fun e => by
            rw [step.h_iL_bar_eq e, (step.h_ind_law e).secant_eq])
      _ = univRingFinSum C E (fun e =>
            C.mul step.dt (C.mul (univRingCoboundary C G step.phi_bar e) (step.iL_bar e))) :=
          lift06_ring_finSum_congr C (fun e => by
            rw [← step.h_ind_step e, step.h_ind_pot e,
                C.mul_comm step.dt, ← C.mul_assoc,
                C.mul_comm (step.iL_bar e) (univRingCoboundary C G step.phi_bar e),
                C.mul_comm _ step.dt])
      _ = C.mul step.dt (univRingDot C (univRingCoboundary C G step.phi_bar) step.iL_bar) :=
          lift06_ring_finSum_mul_left C step.dt _
  have hEdgeSplit :
      C.add (univRingDot C (univRingCoboundary C G step.phi_bar) step.iL_bar)
        (C.add
          (univRingFinSum C E (fun e =>
            C.mul (step.G_cond e)
              (C.mul (univRingCoboundary C G step.phi_bar e)
                     (univRingCoboundary C G step.phi_bar e))))
          (univRingFinSum C E (fun e =>
            C.mul (univRingCoboundary C G step.phi_bar e)
                  (step.i_D e (univRingCoboundary C G step.phi_bar e))))) =
      univRingDot C (univRingCoboundary C G step.phi_bar) step.i_bar := by
    have hOhm : univRingFinSum C E (fun e =>
          C.mul (step.G_cond e)
            (C.mul (univRingCoboundary C G step.phi_bar e)
                   (univRingCoboundary C G step.phi_bar e))) =
        univRingDot C (univRingCoboundary C G step.phi_bar) step.iR_bar :=
      lift06_ring_finSum_congr C (fun e => by
        rw [step.h_ohm_bar e,
            ← C.mul_assoc (step.G_cond e),
            C.mul_comm (step.G_cond e) (univRingCoboundary C G step.phi_bar e),
            C.mul_assoc,
            C.mul_comm (univRingCoboundary C G step.phi_bar e) (step.G_cond e)])
    have hDiode : univRingFinSum C E (fun e =>
          C.mul (univRingCoboundary C G step.phi_bar e)
                (step.i_D e (univRingCoboundary C G step.phi_bar e))) =
        univRingDot C (univRingCoboundary C G step.phi_bar) step.iD_bar :=
      lift06_ring_finSum_congr C (fun e => by rw [step.h_diode_bar e])
    rw [hOhm, hDiode]
    calc C.add (univRingDot C (univRingCoboundary C G step.phi_bar) step.iL_bar)
               (C.add (univRingDot C (univRingCoboundary C G step.phi_bar) step.iR_bar)
                      (univRingDot C (univRingCoboundary C G step.phi_bar) step.iD_bar))
        = C.add (C.add (univRingDot C (univRingCoboundary C G step.phi_bar) step.iR_bar)
                       (univRingDot C (univRingCoboundary C G step.phi_bar) step.iD_bar))
                (univRingDot C (univRingCoboundary C G step.phi_bar) step.iL_bar) :=
          C.add_comm _ _
      _ = univRingFinSum C E (fun e =>
            C.mul (univRingCoboundary C G step.phi_bar e)
                  (C.add (C.add (step.iR_bar e) (step.iD_bar e)) (step.iL_bar e))) := by
          unfold univRingDot
          rw [← lift06_ring_finSum_add, ← lift06_ring_finSum_add]
          exact lift06_ring_finSum_congr C (fun e => by rw [← C.left_distrib, ← C.left_distrib])
      _ = univRingDot C (univRingCoboundary C G step.phi_bar) step.i_bar :=
          lift06_ring_finSum_congr C (fun e => by rw [← step.h_channel_sum e])
  have hTellegen := univ_ring_green_gauss_tellegen C G step.phi_bar step.i_bar
  have hCont :
      univRingDot C step.phi_bar step.iC_bar =
      C.add (univRingDot C step.phi_bar step.iS_bar)
            (univRingDot C step.phi_bar (univRingDivergence C G step.i_bar)) := by
    unfold univRingDot
    rw [← lift06_ring_finSum_add]
    exact lift06_ring_finSum_congr C (fun v => by
      rw [step.h_continuity v, C.left_distrib])
  rw [hCapTerm, hIndTerm, hCont]
  calc C.add
        (C.add (C.mul step.dt (C.add (univRingDot C step.phi_bar step.iS_bar)
                                     (univRingDot C step.phi_bar (univRingDivergence C G step.i_bar))))
               (C.mul step.dt (univRingDot C (univRingCoboundary C G step.phi_bar) step.iL_bar)))
        (C.mul step.dt
          (C.add
            (univRingFinSum C E (fun e =>
              C.mul (step.G_cond e)
                (C.mul (univRingCoboundary C G step.phi_bar e)
                       (univRingCoboundary C G step.phi_bar e))))
            (univRingFinSum C E (fun e =>
              C.mul (univRingCoboundary C G step.phi_bar e)
                    (step.i_D e (univRingCoboundary C G step.phi_bar e))))))
      = C.mul step.dt
          (C.add (C.add (univRingDot C step.phi_bar step.iS_bar)
                        (univRingDot C step.phi_bar (univRingDivergence C G step.i_bar)))
                 (univRingDot C (univRingCoboundary C G step.phi_bar) step.i_bar)) := by
          rw [C.add_assoc, ← C.left_distrib, ← C.left_distrib, hEdgeSplit]
    _ = C.mul step.dt
          (C.add (univRingDot C step.phi_bar step.iS_bar)
                 (C.add (univRingDot C (univRingCoboundary C G step.phi_bar) step.i_bar)
                        (univRingDot C step.phi_bar (univRingDivergence C G step.i_bar)))) := by
          rw [C.add_assoc, C.add_comm (univRingDot C step.phi_bar (univRingDivergence C G step.i_bar))]
    _ = C.mul step.dt (univRingDot C step.phi_bar step.iS_bar) := by
          rw [hTellegen, C.add_zero]

structure lift06_ForcedNonlinearRLCDiodeStep {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : CircuitGraph V E) where
  half : R
  two_half : C.add half half = C.one
  dt : R
  C_cap : Fin V → R
  L_ind : Fin E → R
  G_ohm : Fin E → R
  R_L : Fin E → R
  i_D : Fin E → R → R
  iS_bar : Fin V → R
  vC_0 : Fin V → R
  vC_1 : Fin V → R
  iL_0 : Fin E → R
  iL_1 : Fin E → R
  phi_mid : Fin V → R
  iC_mid : Fin V → R
  iR_mid : Fin E → R
  iD_mid : Fin E → R
  iL_mid : Fin E → R
  i_mid : Fin E → R
  h_iL_mid : ∀ e, iL_mid e = C.mul half (C.add (iL_0 e) (iL_1 e))
  h_pot_mid : ∀ v, phi_mid v = C.mul half (C.add (vC_0 v) (vC_1 v))
  h_channel_sum : ∀ e, i_mid e = C.add (C.add (iR_mid e) (iD_mid e)) (iL_mid e)
  h_continuity : ∀ v, iC_mid v = C.add (iS_bar v) (univRingDivergence C G i_mid v)
  h_cap_step : ∀ v, C.mul dt (iC_mid v) = C.mul (C_cap v) (C.sub (vC_1 v) (vC_0 v))
  h_ind_step : ∀ e, C.mul dt (C.sub (univRingCoboundary C G phi_mid e) (C.mul (R_L e) (iL_mid e))) =
    C.mul (L_ind e) (C.sub (iL_1 e) (iL_0 e))
  h_ohm_mid : ∀ e, iR_mid e = C.mul (G_ohm e) (univRingCoboundary C G phi_mid e)
  h_diode_mid : ∀ e, iD_mid e = i_D e (univRingCoboundary C G phi_mid e)

/-- Exact discrete source-work / energy-dissipation balance for
    `lift06_ForcedNonlinearRLCDiodeStep` over ANY `C : m177_CommRingCore R`
    (with `half + half = 1`), specializing directly to `[NonOrderedField K]`,
    `GF5`, `m186d_Jet2 K`, and `m186d_Jet2 GF5`. -/
theorem lift06_forced_nonlinear_rlc_diode_work_balance {R : Type u}
    (C : m177_CommRingCore R) {V E : Nat} {G : CircuitGraph V E}
    (step : lift06_ForcedNonlinearRLCDiodeStep C G) :
    C.add
      (C.add
        (univRingFinSum C V (fun v =>
          C.mul (C.mul step.half (step.C_cap v))
                (C.sub (C.mul (step.vC_1 v) (step.vC_1 v)) (C.mul (step.vC_0 v) (step.vC_0 v)))))
        (univRingFinSum C E (fun e =>
          C.mul (C.mul step.half (step.L_ind e))
                (C.sub (C.mul (step.iL_1 e) (step.iL_1 e)) (C.mul (step.iL_0 e) (step.iL_0 e))))))
      (C.mul step.dt
        (C.add
          (C.add
            (univRingFinSum C E (fun e =>
              C.mul (step.G_ohm e)
                (C.mul (univRingCoboundary C G step.phi_mid e)
                       (univRingCoboundary C G step.phi_mid e))))
            (univRingFinSum C E (fun e =>
              C.mul (step.R_L e) (C.mul (step.iL_mid e) (step.iL_mid e)))))
          (univRingFinSum C E (fun e =>
            C.mul (univRingCoboundary C G step.phi_mid e)
                  (step.i_D e (univRingCoboundary C G step.phi_mid e)))))) =
    C.mul step.dt (univRingDot C step.phi_mid step.iS_bar) := by
  have hCapTerm :
      univRingFinSum C V (fun v =>
        C.mul (C.mul step.half (step.C_cap v))
              (C.sub (C.mul (step.vC_1 v) (step.vC_1 v)) (C.mul (step.vC_0 v) (step.vC_0 v)))) =
      C.mul step.dt (univRingDot C step.phi_mid step.iC_mid) := by
    calc univRingFinSum C V (fun v =>
          C.mul (C.mul step.half (step.C_cap v))
                (C.sub (C.mul (step.vC_1 v) (step.vC_1 v)) (C.mul (step.vC_0 v) (step.vC_0 v))))
        = univRingFinSum C V (fun v =>
            C.mul (step.phi_mid v) (C.mul (step.C_cap v) (C.sub (step.vC_1 v) (step.vC_0 v)))) :=
          lift06_ring_finSum_congr C (fun v => by
            rw [← lift06_ring_diff_of_sq C (step.vC_0 v) (step.vC_1 v), step.h_pot_mid v]
            calc C.mul (C.mul step.half (step.C_cap v))
                       (C.mul (C.add (step.vC_0 v) (step.vC_1 v)) (C.sub (step.vC_1 v) (step.vC_0 v)))
                = C.mul step.half (C.mul (step.C_cap v)
                    (C.mul (C.add (step.vC_0 v) (step.vC_1 v)) (C.sub (step.vC_1 v) (step.vC_0 v)))) :=
                  C.mul_assoc _ _ _
              _ = C.mul step.half (C.mul (C.add (step.vC_0 v) (step.vC_1 v))
                    (C.mul (step.C_cap v) (C.sub (step.vC_1 v) (step.vC_0 v)))) := by
                  rw [← C.mul_assoc (step.C_cap v), C.mul_comm (step.C_cap v), C.mul_assoc]
              _ = C.mul (C.mul step.half (C.add (step.vC_0 v) (step.vC_1 v)))
                    (C.mul (step.C_cap v) (C.sub (step.vC_1 v) (step.vC_0 v))) :=
                  (C.mul_assoc _ _ _).symm)
      _ = univRingFinSum C V (fun v => C.mul step.dt (C.mul (step.phi_mid v) (step.iC_mid v))) :=
          lift06_ring_finSum_congr C (fun v => by
            rw [← step.h_cap_step v, C.mul_comm step.dt (step.iC_mid v),
                ← C.mul_assoc, C.mul_comm (step.phi_mid v) (step.iC_mid v),
                C.mul_comm _ step.dt, C.mul_comm (step.iC_mid v) (step.phi_mid v)])
      _ = C.mul step.dt (univRingDot C step.phi_mid step.iC_mid) :=
          lift06_ring_finSum_mul_left C step.dt _
  have hIndTerm :
      univRingFinSum C E (fun e =>
        C.mul (C.mul step.half (step.L_ind e))
              (C.sub (C.mul (step.iL_1 e) (step.iL_1 e)) (C.mul (step.iL_0 e) (step.iL_0 e)))) =
      C.mul step.dt
        (C.sub (univRingDot C (univRingCoboundary C G step.phi_mid) step.iL_mid)
               (univRingFinSum C E (fun e =>
                 C.mul (step.R_L e) (C.mul (step.iL_mid e) (step.iL_mid e))))) := by
    calc univRingFinSum C E (fun e =>
          C.mul (C.mul step.half (step.L_ind e))
                (C.sub (C.mul (step.iL_1 e) (step.iL_1 e)) (C.mul (step.iL_0 e) (step.iL_0 e))))
        = univRingFinSum C E (fun e =>
            C.mul (step.iL_mid e) (C.mul (step.L_ind e) (C.sub (step.iL_1 e) (step.iL_0 e)))) :=
          lift06_ring_finSum_congr C (fun e => by
            rw [← lift06_ring_diff_of_sq C (step.iL_0 e) (step.iL_1 e), step.h_iL_mid e]
            calc C.mul (C.mul step.half (step.L_ind e))
                       (C.mul (C.add (step.iL_0 e) (step.iL_1 e)) (C.sub (step.iL_1 e) (step.iL_0 e)))
                = C.mul step.half (C.mul (step.L_ind e)
                    (C.mul (C.add (step.iL_0 e) (step.iL_1 e)) (C.sub (step.iL_1 e) (step.iL_0 e)))) :=
                  C.mul_assoc _ _ _
              _ = C.mul step.half (C.mul (C.add (step.iL_0 e) (step.iL_1 e))
                    (C.mul (step.L_ind e) (C.sub (step.iL_1 e) (step.iL_0 e)))) := by
                  rw [← C.mul_assoc (step.L_ind e), C.mul_comm (step.L_ind e), C.mul_assoc]
              _ = C.mul (C.mul step.half (C.add (step.iL_0 e) (step.iL_1 e)))
                    (C.mul (step.L_ind e) (C.sub (step.iL_1 e) (step.iL_0 e))) :=
                  (C.mul_assoc _ _ _).symm)
      _ = univRingFinSum C E (fun e =>
            C.mul step.dt
              (C.sub (C.mul (univRingCoboundary C G step.phi_mid e) (step.iL_mid e))
                     (C.mul (step.R_L e) (C.mul (step.iL_mid e) (step.iL_mid e))))) :=
          lift06_ring_finSum_congr C (fun e => by
            rw [← step.h_ind_step e,
                C.mul_comm (step.iL_mid e), C.mul_assoc step.dt,
                C.mul_comm _ (step.iL_mid e),
                lift06_ring_mul_sub C (step.iL_mid e),
                C.mul_comm (step.iL_mid e) (univRingCoboundary C G step.phi_mid e),
                C.mul_comm (step.iL_mid e) (C.mul (step.R_L e) (step.iL_mid e)),
                C.mul_assoc (step.R_L e)])
      _ = C.mul step.dt
            (C.sub (univRingDot C (univRingCoboundary C G step.phi_mid) step.iL_mid)
                   (univRingFinSum C E (fun e =>
                     C.mul (step.R_L e) (C.mul (step.iL_mid e) (step.iL_mid e))))) := by
          rw [lift06_ring_finSum_mul_left, lift06_ring_finSum_sub]
          rfl
  have hCont :
      univRingDot C step.phi_mid step.iC_mid =
      C.add (univRingDot C step.phi_mid step.iS_bar)
            (univRingDot C step.phi_mid (univRingDivergence C G step.i_mid)) := by
    unfold univRingDot
    rw [← lift06_ring_finSum_add]
    exact lift06_ring_finSum_congr C (fun v => by
      rw [step.h_continuity v, C.left_distrib])
  have hTellegen := univ_ring_green_gauss_tellegen C G step.phi_mid step.i_mid
  have hEdgeSplit :
      C.add (univRingDot C (univRingCoboundary C G step.phi_mid) step.iL_mid)
        (C.add
          (univRingFinSum C E (fun e =>
            C.mul (step.G_ohm e)
              (C.mul (univRingCoboundary C G step.phi_mid e)
                     (univRingCoboundary C G step.phi_mid e))))
          (univRingFinSum C E (fun e =>
            C.mul (univRingCoboundary C G step.phi_mid e)
                  (step.i_D e (univRingCoboundary C G step.phi_mid e))))) =
      univRingDot C (univRingCoboundary C G step.phi_mid) step.i_mid := by
    have hOhm : univRingFinSum C E (fun e =>
          C.mul (step.G_ohm e)
            (C.mul (univRingCoboundary C G step.phi_mid e)
                   (univRingCoboundary C G step.phi_mid e))) =
        univRingDot C (univRingCoboundary C G step.phi_mid) step.iR_mid :=
      lift06_ring_finSum_congr C (fun e => by
        rw [step.h_ohm_mid e,
            ← C.mul_assoc (step.G_ohm e),
            C.mul_comm (step.G_ohm e) (univRingCoboundary C G step.phi_mid e),
            C.mul_assoc,
            C.mul_comm (univRingCoboundary C G step.phi_mid e) (step.G_ohm e)])
    have hDiode : univRingFinSum C E (fun e =>
          C.mul (univRingCoboundary C G step.phi_mid e)
                (step.i_D e (univRingCoboundary C G step.phi_mid e))) =
        univRingDot C (univRingCoboundary C G step.phi_mid) step.iD_mid :=
      lift06_ring_finSum_congr C (fun e => by rw [step.h_diode_mid e])
    rw [hOhm, hDiode]
    calc C.add (univRingDot C (univRingCoboundary C G step.phi_mid) step.iL_mid)
               (C.add (univRingDot C (univRingCoboundary C G step.phi_mid) step.iR_mid)
                      (univRingDot C (univRingCoboundary C G step.phi_mid) step.iD_mid))
        = C.add (C.add (univRingDot C (univRingCoboundary C G step.phi_mid) step.iR_mid)
                       (univRingDot C (univRingCoboundary C G step.phi_mid) step.iD_mid))
                (univRingDot C (univRingCoboundary C G step.phi_mid) step.iL_mid) :=
          C.add_comm _ _
      _ = univRingFinSum C E (fun e =>
            C.mul (univRingCoboundary C G step.phi_mid e)
                  (C.add (C.add (step.iR_mid e) (step.iD_mid e)) (step.iL_mid e))) := by
          unfold univRingDot
          rw [← lift06_ring_finSum_add, ← lift06_ring_finSum_add]
          exact lift06_ring_finSum_congr C (fun e => by rw [← C.left_distrib, ← C.left_distrib])
      _ = univRingDot C (univRingCoboundary C G step.phi_mid) step.i_mid :=
          lift06_ring_finSum_congr C (fun e => by rw [← step.h_channel_sum e])
  rw [hCapTerm, hIndTerm, hCont]
  let pS := univRingDot C step.phi_mid step.iS_bar
  let pDiv := univRingDot C step.phi_mid (univRingDivergence C G step.i_mid)
  let pL := univRingDot C (univRingCoboundary C G step.phi_mid) step.iL_mid
  let pRL := univRingFinSum C E (fun e =>
    C.mul (step.R_L e) (C.mul (step.iL_mid e) (step.iL_mid e)))
  let pR := univRingFinSum C E (fun e =>
    C.mul (step.G_ohm e)
      (C.mul (univRingCoboundary C G step.phi_mid e) (univRingCoboundary C G step.phi_mid e)))
  let pD := univRingFinSum C E (fun e =>
    C.mul (univRingCoboundary C G step.phi_mid e)
          (step.i_D e (univRingCoboundary C G step.phi_mid e)))
  have hInner :
      C.add (C.add (C.add pS pDiv) (C.sub pL pRL)) (C.add (C.add pR pRL) pD) = pS := by
    have hCancelRL : C.add (C.sub pL pRL) pRL = pL := by
      rw [C.sub_def, C.add_assoc, C.add_comm (C.neg pRL) pRL, C.add_neg_cancel, C.add_zero]
    calc C.add (C.add (C.add pS pDiv) (C.sub pL pRL)) (C.add (C.add pR pRL) pD)
        = C.add (C.add pS pDiv) (C.add (C.add (C.sub pL pRL) pRL) (C.add pR pD)) := by
            rw [C.add_assoc (C.add pS pDiv)]
            congr 1
            rw [C.add_comm pR pRL, C.add_assoc pRL pR pD, ← C.add_assoc (C.sub pL pRL) pRL]
      _ = C.add (C.add pS pDiv) (C.add pL (C.add pR pD)) := by rw [hCancelRL]
      _ = C.add pS (C.add (univRingDot C (univRingCoboundary C G step.phi_mid) step.i_mid) pDiv) := by
            rw [hEdgeSplit, C.add_assoc, C.add_comm pDiv]
      _ = C.add pS C.zero := by rw [hTellegen]
      _ = pS := C.add_zero pS
  calc C.add (C.add (C.mul step.dt (C.add pS pDiv)) (C.mul step.dt (C.sub pL pRL)))
             (C.mul step.dt (C.add (C.add pR pRL) pD))
      = C.mul step.dt (C.add (C.add (C.add pS pDiv) (C.sub pL pRL)) (C.add (C.add pR pRL) pD)) := by
          rw [← C.left_distrib, ← C.left_distrib]
    _ = C.mul step.dt pS := by rw [hInner]

/-! ## Section 6: Slice Synthesis Theorem (NonOrderedField K, GF5, Jet2 K, Jet2 GF5) -/

theorem lift06_slice06_grand_synthesis {K : Type u} [NonOrderedField K] [DecidableEq K]
    (hTwoK : (1 + 1 : K) ≠ 0)
    (N1 N2 Ll1 Ll2 dphi_c i1_0 i1_1 i2_0 i2_1 : K)
    (hMmf : lift06_txMMF (univNoFToCommRingCore K) N1 N2 i1_1 i2_1 =
            lift06_txMMF (univNoFToCommRingCore K) N1 N2 i1_0 i2_0)
    {expK : K → K} (hExpK : lift06_HomomorphicBoltzmannExpLaw (univNoFToCommRingCore K) expK)
    (JK : lift06_JosephsonTrigLaw (univNoFToCommRingCore K))
    {V E : Nat} {G : CircuitGraph V E}
    (stepJetK : lift06_ForcedNonlinearRLCDiodeStep (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) G)
    (stepJet5 : lift06_ForcedNonlinearRLCDiodeStep (disc_ringJet2CommRingCore univGF5CommRingCore) G) :
    let CK := univNoFToCommRingCore K
    let halfK := NonOrderedField.inv (1 + 1 : K)
    let C5 := univGF5CommRingCore
    let JcK := disc_ringJet2CommRingCore CK
    let Jc5 := disc_ringJet2CommRingCore C5
    (CK.mul N1 (CK.mul N2 dphi_c) = CK.mul N2 (CK.mul N1 dphi_c)) ∧
    (CK.sub (CK.mul (CK.add Ll1 (CK.mul (CK.mul N1 N1) dphi_c))
                    (CK.add Ll2 (CK.mul (CK.mul N2 N2) dphi_c)))
            (CK.mul (CK.mul N1 (CK.mul N2 dphi_c)) (CK.mul N1 (CK.mul N2 dphi_c))) =
       CK.add (CK.mul Ll1 Ll2)
              (CK.mul (CK.add (CK.mul Ll1 (CK.mul N2 N2)) (CK.mul Ll2 (CK.mul N1 N1))) dphi_c)) ∧
    ((if lift06_txMMF CK N1 N2 i1_1 i2_1 = lift06_txMMF CK N1 N2 i1_0 i2_0
      then CK.mul halfK (CK.add i1_0 i1_1)
      else i1_0) = CK.mul halfK (CK.add i1_0 i1_1)) ∧
    lift06_HomomorphicBoltzmannExpLaw JcK (lift06_jet2Exp CK halfK expK) ∧
    (∀ u : m186d_Jet2 K,
      let sinJet := lift06_jet2TaylorProlong CK halfK JK.sinJ JK.cosJ (fun x => CK.neg (JK.sinJ x))
      let cosJet := lift06_jet2TaylorProlong CK halfK JK.cosJ (fun x => CK.neg (JK.sinJ x))
                      (fun x => CK.neg (JK.cosJ x))
      JcK.add (JcK.mul (sinJet u) (sinJet u)) (JcK.mul (cosJet u) (cosJet u)) = JcK.one) ∧
    (C5.add GF5.z3 GF5.z3 = C5.one) ∧
    (∀ u : m186d_Jet2 GF5,
      Jc5.add (Jc5.mul (disc_ringJet2Const C5 GF5.z3) u)
              (Jc5.mul (disc_ringJet2Const C5 GF5.z3) u) = u) ∧
    (JcK.add
      (JcK.add
        (univRingFinSum JcK V (fun v =>
          JcK.mul (JcK.mul stepJetK.half (stepJetK.C_cap v))
                  (JcK.sub (JcK.mul (stepJetK.vC_1 v) (stepJetK.vC_1 v))
                           (JcK.mul (stepJetK.vC_0 v) (stepJetK.vC_0 v)))))
        (univRingFinSum JcK E (fun e =>
          JcK.mul (JcK.mul stepJetK.half (stepJetK.L_ind e))
                  (JcK.sub (JcK.mul (stepJetK.iL_1 e) (stepJetK.iL_1 e))
                           (JcK.mul (stepJetK.iL_0 e) (stepJetK.iL_0 e))))))
      (JcK.mul stepJetK.dt
        (JcK.add
          (JcK.add
            (univRingFinSum JcK E (fun e =>
              JcK.mul (stepJetK.G_ohm e)
                (JcK.mul (univRingCoboundary JcK G stepJetK.phi_mid e)
                         (univRingCoboundary JcK G stepJetK.phi_mid e))))
            (univRingFinSum JcK E (fun e =>
              JcK.mul (stepJetK.R_L e) (JcK.mul (stepJetK.iL_mid e) (stepJetK.iL_mid e)))))
          (univRingFinSum JcK E (fun e =>
            JcK.mul (univRingCoboundary JcK G stepJetK.phi_mid e)
                    (stepJetK.i_D e (univRingCoboundary JcK G stepJetK.phi_mid e)))))) =
      JcK.mul stepJetK.dt (univRingDot JcK stepJetK.phi_mid stepJetK.iS_bar)) ∧
    (Jc5.add
      (Jc5.add
        (univRingFinSum Jc5 V (fun v =>
          Jc5.mul (Jc5.mul stepJet5.half (stepJet5.C_cap v))
                  (Jc5.sub (Jc5.mul (stepJet5.vC_1 v) (stepJet5.vC_1 v))
                           (Jc5.mul (stepJet5.vC_0 v) (stepJet5.vC_0 v)))))
        (univRingFinSum Jc5 E (fun e =>
          Jc5.mul (Jc5.mul stepJet5.half (stepJet5.L_ind e))
                  (Jc5.sub (Jc5.mul (stepJet5.iL_1 e) (stepJet5.iL_1 e))
                           (Jc5.mul (stepJet5.iL_0 e) (stepJet5.iL_0 e))))))
      (Jc5.mul stepJet5.dt
        (Jc5.add
          (Jc5.add
            (univRingFinSum Jc5 E (fun e =>
              Jc5.mul (stepJet5.G_ohm e)
                (Jc5.mul (univRingCoboundary Jc5 G stepJet5.phi_mid e)
                         (univRingCoboundary Jc5 G stepJet5.phi_mid e))))
            (univRingFinSum Jc5 E (fun e =>
              Jc5.mul (stepJet5.R_L e) (Jc5.mul (stepJet5.iL_mid e) (stepJet5.iL_mid e)))))
          (univRingFinSum Jc5 E (fun e =>
            Jc5.mul (univRingCoboundary Jc5 G stepJet5.phi_mid e)
                    (stepJet5.i_D e (univRingCoboundary Jc5 G stepJet5.phi_mid e)))))) =
      Jc5.mul stepJet5.dt (univRingDot Jc5 stepJet5.phi_mid stepJet5.iS_bar)) := by
  let CK := univNoFToCommRingCore K
  let halfK := NonOrderedField.inv (1 + 1 : K)
  have hTwoHalfK : CK.add halfK halfK = CK.one := by
    calc CK.add halfK halfK
        = CK.mul (CK.add CK.one CK.one) halfK := by
            rw [lift06_ring_mul_add_right CK, CK.one_mul]
      _ = CK.one := NonOrderedField.mul_inv_cancel hTwoK
  have hJetExp := (lift06_jet2_taylor_zero_anchored_and_exp_hom CK halfK hTwoHalfK
    (f := fun x => x) (f' := fun _ => CK.one) (f'' := fun _ => CK.zero) rfl hExpK).2.2.2.2.2
  have hJetJos := (lift06_jet2_josephson_and_poly_secant_laws CK halfK hTwoHalfK JK).1
  have hHalf5 : univGF5CommRingCore.add GF5.z3 GF5.z3 = univGF5CommRingCore.one := rfl
  have hHalf5Jet : ∀ u : m186d_Jet2 GF5,
      (disc_ringJet2CommRingCore univGF5CommRingCore).add
        ((disc_ringJet2CommRingCore univGF5CommRingCore).mul
          (disc_ringJet2Const univGF5CommRingCore GF5.z3) u)
        ((disc_ringJet2CommRingCore univGF5CommRingCore).mul
          (disc_ringJet2Const univGF5CommRingCore GF5.z3) u) = u := by
    intro u
    let Jc5 := disc_ringJet2CommRingCore univGF5CommRingCore
    rw [← lift06_ring_mul_add_right Jc5]
    have hc : Jc5.add (disc_ringJet2Const univGF5CommRingCore GF5.z3)
                      (disc_ringJet2Const univGF5CommRingCore GF5.z3) = Jc5.one := by
      change (⟨univGF5CommRingCore.add GF5.z3 GF5.z3,
               univGF5CommRingCore.add univGF5CommRingCore.zero univGF5CommRingCore.zero,
               univGF5CommRingCore.add univGF5CommRingCore.zero univGF5CommRingCore.zero⟩ :
               m186d_Jet2 GF5) =
             ⟨univGF5CommRingCore.one, univGF5CommRingCore.zero, univGF5CommRingCore.zero⟩
      rw [hHalf5, univGF5CommRingCore.add_zero]
    rw [hc, Jc5.one_mul]
  exact ⟨lift06_transformer_emergent_reciprocity CK N1 N2 dphi_c,
         lift06_transformer_det_expand CK Ll1 Ll2 N1 N2 dphi_c,
         lift06_txIBar_eq_midpoint_of_mmf_eq CK halfK N1 N2 i1_0 i1_1 i2_0 i2_1 hMmf,
         hJetExp,
         hJetJos,
         hHalf5,
         hHalf5Jet,
         lift06_forced_nonlinear_rlc_diode_work_balance (disc_ringJet2CommRingCore CK) stepJetK,
         lift06_forced_nonlinear_rlc_diode_work_balance (disc_ringJet2CommRingCore univGF5CommRingCore) stepJet5⟩

#print axioms AxiomaticCircuits.lift06_constitutive_laws_order_free_bundle
#print axioms AxiomaticCircuits.lift06_jet2_taylor_zero_anchored_and_exp_hom
#print axioms AxiomaticCircuits.lift06_jet2_josephson_and_poly_secant_laws
#print axioms AxiomaticCircuits.lift06_transformer_emergent_reciprocity
#print axioms AxiomaticCircuits.lift06_transformer_det_expand
#print axioms AxiomaticCircuits.lift06_txIBar_eq_midpoint_of_mmf_eq
#print axioms AxiomaticCircuits.lift06_dual_nonlinear_simulator_energy_conservation
#print axioms AxiomaticCircuits.lift06_forced_nonlinear_rlc_diode_work_balance
#print axioms AxiomaticCircuits.lift06_slice06_grand_synthesis


/-- **Lift06 `[OrderedField F]` Specialization & Duality-Transfer Bridge**:
    Recovers transformer determinant expansion and reciprocity on `[OrderedField F]`
    via `lift_orderedFieldToCommRingCore F`, and simultaneously instantiates on `GF5`
    and `ComplexExt F`. -/
theorem lift06_orderedField_bridge_and_duality_transfer
    (F : Type u) [OrderedField F]
    (N1 N2 dphiF : F) (zN1 zN2 dphiC : ComplexExt F) (gN1 gN2 dphi5 : GF5) :
    let CF := lift_orderedFieldToCommRingCore F
    let CC := univNoFToCommRingCore (ComplexExt F)
    let C5 := univGF5CommRingCore
    (CF.mul N1 (CF.mul N2 dphiF) = CF.mul N2 (CF.mul N1 dphiF)) ∧
    (C5.mul gN1 (C5.mul gN2 dphi5) = C5.mul gN2 (C5.mul gN1 dphi5)) ∧
    (CC.mul zN1 (CC.mul zN2 dphiC) = CC.mul zN2 (CC.mul zN1 dphiC)) :=
  ⟨lift06_transformer_emergent_reciprocity (lift_orderedFieldToCommRingCore F) N1 N2 dphiF,
   lift06_transformer_emergent_reciprocity univGF5CommRingCore gN1 gN2 dphi5,
   lift06_transformer_emergent_reciprocity (univNoFToCommRingCore (ComplexExt F)) zN1 zN2 dphiC⟩

#print axioms AxiomaticCircuits.lift06_orderedField_bridge_and_duality_transfer

/-! ## Section 7: Concrete Unconditional Nilpotent `Jet2` Instantiations (Wave 2 Slice 09) -/

private theorem lift06_jet2_ext {R : Type u} {x y : m186d_Jet2 R}
    (hv : x.val = y.val) (h1 : x.d1 = y.d1) (h2 : x.d2 = y.d2) : x = y := by
  cases x with
  | mk xv x1 x2 =>
    cases y with
    | mk yv y1 y2 =>
      cases hv; cases h1; cases h2; rfl

/-- Nilpotent Boltzmann exponential on `m186d_Jet2 R`:
    `exp_nil(a + bε + cε²) := 1 + bε + (half · b²)ε²`. -/
def lift06_jet2NilExp {R : Type u} (C : m177_CommRingCore R) (half : R)
    (x : m186d_Jet2 R) : m186d_Jet2 R :=
  ⟨C.one, x.d1, C.mul half (C.mul x.d1 x.d1)⟩

/-- Unconditional concrete habitation of `lift06_HomomorphicBoltzmannExpLaw`
    on `disc_ringJet2CommRingCore C` (`C.add half half = C.one`). -/
theorem lift06_jet2_nil_exp_hom {R : Type u} (C : m177_CommRingCore R)
    (half : R) (hTwo : C.add half half = C.one) :
    lift06_HomomorphicBoltzmannExpLaw (disc_ringJet2CommRingCore C) (lift06_jet2NilExp C half) := by
  have hZero : lift06_jet2NilExp C half (disc_ringJet2Zero C) = disc_ringJet2One C := by
    apply lift06_jet2_ext
    · rfl
    · rfl
    · change C.mul half (C.mul C.zero C.zero) = C.zero
      rw [lift06_ring_mul_zero C, lift06_ring_mul_zero C]
  have hAdd : ∀ x y : m186d_Jet2 R,
      lift06_jet2NilExp C half (disc_ringJet2Add C x y) =
        disc_ringJet2Mul C (lift06_jet2NilExp C half x) (lift06_jet2NilExp C half y) := by
    intro ⟨x0, x1, x2⟩ ⟨y0, y1, y2⟩
    have hHalfTwo : ∀ a : R, C.mul half (C.add a a) = a := by
      intro a
      rw [C.left_distrib, ← lift06_ring_mul_add_right C, hTwo, C.one_mul]
    apply lift06_jet2_ext
    · change C.one = C.mul C.one C.one
      exact (C.one_mul C.one).symm
    · change C.add x1 y1 = C.add (C.mul C.one y1) (C.mul x1 C.one)
      rw [C.one_mul, C.mul_one, C.add_comm]
    · change C.mul half (C.mul (C.add x1 y1) (C.add x1 y1)) =
             C.add (C.add (C.mul C.one (C.mul half (C.mul y1 y1))) (C.mul x1 y1))
                   (C.mul (C.mul half (C.mul x1 x1)) C.one)
      rw [C.one_mul, C.mul_one]
      have hSq : C.mul (C.add x1 y1) (C.add x1 y1) =
          C.add (C.add (C.mul x1 x1) (C.mul y1 y1))
                (C.add (C.mul x1 y1) (C.mul x1 y1)) := by
        rw [lift06_ring_mul_add_right C, C.left_distrib, C.left_distrib, C.mul_comm y1 x1,
            C.add_comm (C.mul x1 y1) (C.mul y1 y1),
            lift06_ring_add_swap_mid C (C.mul x1 x1) (C.mul x1 y1) (C.mul y1 y1) (C.mul x1 y1)]
      rw [hSq, C.left_distrib, C.left_distrib, hHalfTwo]
      let pX := C.mul half (C.mul x1 x1)
      let pY := C.mul half (C.mul y1 y1)
      let pXY := C.mul x1 y1
      change C.add (C.add pX pY) pXY = C.add (C.add pY pXY) pX
      rw [C.add_assoc, C.add_comm pX (C.add pY pXY)]
  exact { exp_zero := hZero, exp_add := hAdd }

/-- Nilpotent trigonometric sine on `m186d_Jet2 R`: `sin_nil(a + bε + cε²) := bε`. -/
def lift06_jet2NilSin {R : Type u} (C : m177_CommRingCore R) (x : m186d_Jet2 R) : m186d_Jet2 R :=
  ⟨C.zero, x.d1, C.zero⟩

/-- Nilpotent trigonometric cosine on `m186d_Jet2 R`:
    `cos_nil(a + bε + cε²) := 1 - (half · b²)ε²`. -/
def lift06_jet2NilCos {R : Type u} (C : m177_CommRingCore R) (half : R)
    (x : m186d_Jet2 R) : m186d_Jet2 R :=
  ⟨C.one, C.zero, C.neg (C.mul half (C.mul x.d1 x.d1))⟩

/-- Nilpotent hyperbolic tangent on `m186d_Jet2 R`: `tanh_nil(a + bε + cε²) := bε`. -/
def lift06_jet2NilTanh {R : Type u} (C : m177_CommRingCore R) (x : m186d_Jet2 R) : m186d_Jet2 R :=
  ⟨C.zero, x.d1, C.zero⟩

/-- Concrete nilpotent Josephson trigonometric & Brillouin tanh laws on `m186d_Jet2 R`. -/
theorem lift06_jet2_nil_trig_and_tanh_laws {R : Type u} (C : m177_CommRingCore R)
    (half : R) (hTwo : C.add half half = C.one) :
    let J := disc_ringJet2CommRingCore C
    let sinJ := lift06_jet2NilSin C
    let cosJ := lift06_jet2NilCos C half
    let tanhJ := lift06_jet2NilTanh C
    lift06_BrillouinTanhLaw J tanhJ ∧
    (sinJ J.zero = J.zero ∧ cosJ J.zero = J.one) ∧
    (∀ φ : m186d_Jet2 R, J.add (J.mul (sinJ φ) (sinJ φ)) (J.mul (cosJ φ) (cosJ φ)) = J.one) ∧
    (∀ φ0 φ1 : m186d_Jet2 R, φ0.val = φ1.val →
      J.sub (J.sub J.one (cosJ φ1)) (J.sub J.one (cosJ φ0)) =
        J.mul (J.mul (sinJ (J.mul (disc_ringJet2Const C half) (J.add φ0 φ1))) J.one)
              (J.sub φ1 φ0)) := by
  have hTanh : lift06_BrillouinTanhLaw (disc_ringJet2CommRingCore C) (lift06_jet2NilTanh C) :=
    ⟨rfl⟩
  have hSin0 : lift06_jet2NilSin C (disc_ringJet2Zero C) = disc_ringJet2Zero C := rfl
  have hCos0 : lift06_jet2NilCos C half (disc_ringJet2Zero C) = disc_ringJet2One C := by
    apply lift06_jet2_ext
    · rfl
    · rfl
    · change C.neg (C.mul half (C.mul C.zero C.zero)) = C.zero
      rw [lift06_ring_mul_zero C, lift06_ring_mul_zero C, lift06_ring_neg_zero C]
  have hPyth : ∀ φ : m186d_Jet2 R,
      disc_ringJet2Add C
        (disc_ringJet2Mul C (lift06_jet2NilSin C φ) (lift06_jet2NilSin C φ))
        (disc_ringJet2Mul C (lift06_jet2NilCos C half φ) (lift06_jet2NilCos C half φ)) =
      disc_ringJet2One C := by
    intro ⟨a, b, c⟩
    apply lift06_jet2_ext
    · change C.add (C.mul C.zero C.zero) (C.mul C.one C.one) = C.one
      rw [lift_ring_zero_mul C, C.one_mul, C.zero_add]
    · change C.add (C.add (C.mul C.zero b) (C.mul b C.zero))
                   (C.add (C.mul C.one C.zero) (C.mul C.zero C.one)) = C.zero
      rw [lift_ring_zero_mul C, lift06_ring_mul_zero C, lift06_ring_mul_zero C,
          lift_ring_zero_mul C, C.add_zero, C.add_zero]
    · change C.add (C.add (C.add (C.mul C.zero C.zero) (C.mul b b)) (C.mul C.zero C.zero))
                   (C.add (C.add (C.mul C.one (C.neg (C.mul half (C.mul b b))))
                                 (C.mul C.zero C.zero))
                          (C.mul (C.neg (C.mul half (C.mul b b))) C.one)) = C.zero
      rw [lift_ring_zero_mul C, C.zero_add, C.add_zero, C.one_mul, C.add_zero, C.mul_one]
      rw [← lift06_ring_neg_add C, ← lift06_ring_mul_add_right C, hTwo, C.one_mul, C.add_neg_cancel]
  have hSecant : ∀ φ0 φ1 : m186d_Jet2 R, φ0.val = φ1.val →
      disc_ringJet2Sub C (disc_ringJet2Sub C (disc_ringJet2One C) (lift06_jet2NilCos C half φ1))
                         (disc_ringJet2Sub C (disc_ringJet2One C) (lift06_jet2NilCos C half φ0)) =
        disc_ringJet2Mul C
          (disc_ringJet2Mul C
            (lift06_jet2NilSin C (disc_ringJet2Mul C (disc_ringJet2Const C half) (disc_ringJet2Add C φ0 φ1)))
            (disc_ringJet2One C))
          (disc_ringJet2Sub C φ1 φ0) := by
    intro ⟨a0, b0, c0⟩ ⟨a1, b1, c1⟩ hval
    have hValSub : C.sub a1 a0 = C.zero := by
      dsimp at hval
      rw [hval, C.sub_def, C.add_neg_cancel]
    have hMulOne :
        disc_ringJet2Mul C
          (lift06_jet2NilSin C
            (disc_ringJet2Mul C (disc_ringJet2Const C half) (disc_ringJet2Add C ⟨a0, b0, c0⟩ ⟨a1, b1, c1⟩)))
          (disc_ringJet2One C) =
        lift06_jet2NilSin C
          (disc_ringJet2Mul C (disc_ringJet2Const C half) (disc_ringJet2Add C ⟨a0, b0, c0⟩ ⟨a1, b1, c1⟩)) :=
      (disc_ringJet2CommRingCore C).mul_one _
    rw [hMulOne]
    apply lift06_jet2_ext
    · change C.sub (C.sub C.one C.one) (C.sub C.one C.one) = C.mul C.zero (C.sub a1 a0)
      rw [C.sub_def, C.add_neg_cancel, lift_ring_zero_mul C]
    · change C.sub (C.sub C.zero C.zero) (C.sub C.zero C.zero) =
             C.add (C.mul C.zero (C.sub b1 b0))
                   (C.mul (C.add (C.mul half (C.add b0 b1)) (C.mul C.zero (C.add a0 a1))) (C.sub a1 a0))
      rw [hValSub, lift_ring_zero_mul C, lift06_ring_mul_zero C, C.add_zero, C.sub_def, C.add_neg_cancel]
    · change C.sub (C.sub C.zero (C.neg (C.mul half (C.mul b1 b1))))
                   (C.sub C.zero (C.neg (C.mul half (C.mul b0 b0)))) =
             C.add (C.add (C.mul C.zero (C.sub c1 c0))
                          (C.mul (C.add (C.mul half (C.add b0 b1)) (C.mul C.zero (C.add a0 a1)))
                                 (C.sub b1 b0)))
                   (C.mul C.zero (C.sub a1 a0))
      rw [C.sub_def (C.zero) _, C.zero_add, lift06_ring_neg_neg C,
          C.sub_def (C.zero) _, C.zero_add, lift06_ring_neg_neg C,
          lift_ring_zero_mul C, C.zero_add, lift_ring_zero_mul C, C.add_zero,
          lift_ring_zero_mul C, C.add_zero,
          C.mul_assoc, lift06_ring_diff_of_sq C b0 b1, lift06_ring_mul_sub C]
  exact ⟨hTanh, ⟨hSin0, hCos0⟩, hPyth, hSecant⟩

#print axioms AxiomaticCircuits.lift06_jet2_nil_exp_hom
#print axioms AxiomaticCircuits.lift06_jet2_nil_trig_and_tanh_laws

end AxiomaticCircuits
