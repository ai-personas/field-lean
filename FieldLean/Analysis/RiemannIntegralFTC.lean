import FieldLean.Analysis.CauchyReal
import FieldLean.Analysis.ExponentialHyperbolic
import FieldLean.Analysis.TrigonometryPi

/-!
# FieldLean.ConstructiveCalculus — Bottom-Up Constructive Differential & Integral Calculus

Wave 5 verified zero-axiom module (`0 propext`, `0 Quot.sound`, `0 Classical.choice`,
`0 funext`, `0 sorryAx`) providing:
1. **Bishop–Bridges Uniform Differentiability (`HasUniformDeriv`)**: linearity, scaling,
   negation, subtraction, product rule, chain rule, and Lipschitz bound from bounded derivative.
2. **Complete Constructive Riemann Integral & Fundamental Theorem of Calculus (Parts I & II)**:
   uniform-partition `riemannSum`, Cauchy convergence for `UniformlyContinuousOn` functions,
   `constructiveIntegral`, linearity (`constructiveIntegral_add`, `constructiveIntegral_sub`,
   `constructiveIntegral_scale`), Setoid endpoint congruence (`constructiveIntegral_endpoints_congr`),
   Chasles interval additivity (`constructiveIntegral_chasles`), `indefiniteIntegral`,
   `orientedIntegral`, FTC Part I (`ftc_part1_constructive`), FTC Part II (`ftc_constructive` &
   derivative-continuity-free `ftc_constructive_of_pos`), and automatic Bishop–Bridges derivative
   continuity & boundedness (`hasUniformDeriv_imp_deriv_uniformlyContinuousOn`, `uniformlyContinuousOn_bounded`).
3. **Trichotomy-Free Clamped-Integral Logarithm (`realLn`, `realLnPos`), Mutual Inverses & ODEs**:
   `realLn x hx = ∫₁ˣ (1/t) dt` on `[1, ∞)` and `realLnPos x hx = ln(max(1, x)) - ln(max(1, 1/x))`
   across `(0, ∞)` (zero case-splits, zero bisection), proving `realLnPos_mul`,
   `realLnPos_realExp`, `realExp_realLnPos`, unclamped `hasUniformDeriv_lnPos_on_compact`
   and `hasUniformDeriv_lnPos_comp_auto`, Boltzmann/Clausius entropy laws, and complete
   Harmonic Oscillator ODE existence & uniqueness.
-/

namespace AxiomaticCircuits

/-! ## Section 0: Zero-Axiom Ordered-Field & `CauchyReal` Helpers -/

theorem _root_.AxiomaticCircuits.m178_rat_le_trans {a b c : FieldLeanRat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  match (le_iff_lt_or_eq a b).mp h1 with
  | Or.inr heq => heq ▸ h2
  | Or.inl hlt =>
    match (le_iff_lt_or_eq b c).mp h2 with
    | Or.inr heq2 => heq2 ▸ h1
    | Or.inl hlt2 => (le_iff_lt_or_eq a c).mpr (Or.inl (OrderedField.lt_trans hlt hlt2))

theorem _root_.AxiomaticCircuits.m178_rat_add_le_add_left {a b : FieldLeanRat} (h : a ≤ b) (c : FieldLeanRat) :
    c + a ≤ c + b := by
  cases (OrderedField.le_def a b).mp h with
  | inl hlt => exact (OrderedField.le_def (c + a) (c + b)).mpr (Or.inl (OrderedField.add_lt_add_left hlt c))
  | inr heq => rw [heq]; exact le_refl (c + b)

private theorem cc_add_le_add_right {a b : FieldLeanRat} (h : a ≤ b) (c : FieldLeanRat) :
    a + c ≤ b + c := ord_add_le_add_right h c

theorem _root_.AxiomaticCircuits.m178_rat_add_le_add {a b c d : FieldLeanRat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d := hyst_add_le_add h1 h2

theorem _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left {a b c : FieldLeanRat}
    (hab : a ≤ b) (hc : (0 : FieldLeanRat) ≤ c) : c * a ≤ c * b :=
  ord_mul_le_mul_of_nonneg_left hab hc

theorem _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right {a b c : FieldLeanRat}
    (hab : a ≤ b) (hc : (0 : FieldLeanRat) ≤ c) : a * c ≤ b * c :=
  ord_mul_le_mul_of_nonneg_right hab hc

theorem _root_.AxiomaticCircuits.m178_rat_mul_nonneg {a b : FieldLeanRat}
    (ha : (0 : FieldLeanRat) ≤ a) (hb : (0 : FieldLeanRat) ≤ b) : (0 : FieldLeanRat) ≤ a * b := by
  have h := ord_mul_le_mul_of_nonneg_left hb ha
  rwa [mul_zero] at h



private theorem cc_nat_succ_ne_zero (n : Nat) : n + 1 ≠ 0 :=
  fun h => Nat.noConfusion h


private theorem cc_zero_sub (a : FieldLeanRat) : (0 : FieldLeanRat) - a = -a := by
  rw [sub_eq_add_neg, zero_add]



private theorem cc_mul_inv_cancel_left {a b : FieldLeanRat} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * inv (a * b) = inv b := by
  have hab : a * b ≠ 0 := by
    intro h0
    have h1 : inv a * (a * b) = inv a * 0 := congrArg (fun t => inv a * t) h0
    rw [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel ha, one_mul, mul_zero] at h1
    exact hb h1
  have h2 : (a * b) * (inv a * inv b) = 1 := by
    calc (a * b) * (inv a * inv b)
      _ = (a * inv a) * (b * inv b) := by
          rw [mul_assoc a b, ← mul_assoc b (inv a), mul_comm b (inv a), mul_assoc (inv a) b, ← mul_assoc a (inv a)]
      _ = 1 * 1 := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
      _ = 1 := one_mul 1
  have h3 : inv (a * b) = inv a * inv b := by
    have h4 := congrArg (fun t => inv (a * b) * t) h2
    dsimp only at h4
    rw [← mul_assoc (inv (a * b)) (a * b), mul_comm (inv (a * b)) (a * b), mul_inv_cancel hab, one_mul, mul_one] at h4
    exact h4.symm
  rw [h3, ← mul_assoc, mul_inv_cancel ha, one_mul]

/-- Helper embedding `Nat` into `CauchyReal`. -/
def realOfNat (n : Nat) : CauchyReal := realOfRat (ratNatCast n)



theorem realOfRat_invSucc_nonneg (k : Nat) : realZero ≤ᵣ realOfRat (invSucc k) :=
  fun j => ⟨0, fun _ _ => by
    change (0 : FieldLeanRat) ≤ invSucc k + invSucc j
    have h := _root_.AxiomaticCircuits.m178_rat_add_le_add (invSucc_nonneg k) (invSucc_nonneg j)
    rwa [add_zero] at h⟩



theorem realSub_zero (x : CauchyReal) : realSub x realZero ≈ᵣ x :=
  fun k => ⟨0, fun n _ => by
    change ratAbs ((x.seq n - 0) - x.seq n) ≤ invSucc k
    rw [sub_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem realZero_sub (x : CauchyReal) : realSub realZero x ≈ᵣ realNeg x :=
  fun k => ⟨0, fun n _ => by
    change ratAbs ((0 - x.seq n) - (-x.seq n)) ≤ invSucc k
    rw [cc_zero_sub, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem realSub_eq_add_neg (x y : CauchyReal) : realSub x y ≈ᵣ realAdd x (realNeg y) :=
  fun k => ⟨0, fun n _ => by
    change ratAbs ((x.seq n - y.seq n) - (x.seq n + -y.seq n)) ≤ invSucc k
    rw [sub_eq_add_neg (x.seq n) (y.seq n), sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem realNeg_neg (x : CauchyReal) : realNeg (realNeg x) ≈ᵣ x :=
  fun k => ⟨0, fun n _ => by
    change ratAbs (-(-x.seq n) - x.seq n) ≤ invSucc k
    rw [neg_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩





theorem shared_776_realLe_neg_of_le {a b : CauchyReal} (h : a ≤ᵣ b) :
    realNeg b ≤ᵣ realNeg a := fun k =>
  let ⟨N, hN⟩ := h k
  ⟨N, fun n hn => by
    change -b.seq n ≤ -a.seq n + invSucc k
    have h1 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (hN n hn) (-b.seq n + -a.seq n)
    have hl : (-b.seq n + -a.seq n) + a.seq n = -b.seq n := by
      rw [add_assoc, neg_add_cancel, add_zero]
    have hr : (-b.seq n + -a.seq n) + (b.seq n + invSucc k) = -a.seq n + invSucc k := by
      calc (-b.seq n + -a.seq n) + (b.seq n + invSucc k)
        _ = (-b.seq n + b.seq n) + (-a.seq n + invSucc k) := add_add_add_comm _ _ _ _
        _ = 0 + (-a.seq n + invSucc k) := by rw [neg_add_cancel]
        _ = -a.seq n + invSucc k := zero_add _
    rw [hl, hr] at h1
    exact h1⟩

/-- Bidirectional negation reversal for `≤ᵣ`. -/
theorem realLe_neg_iff {a b : CauchyReal} : a ≤ᵣ b ↔ realNeg b ≤ᵣ realNeg a :=
  ⟨_root_.AxiomaticCircuits.shared_776_realLe_neg_of_le, fun h =>
    realLe_congr (realNeg_neg a) (realNeg_neg b) (_root_.AxiomaticCircuits.shared_776_realLe_neg_of_le h)⟩

theorem realLe_of_realSub_nonneg {a b : CauchyReal} (h : realZero ≤ᵣ realSub b a) :
    a ≤ᵣ b := fun k => by
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h1 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (hN n hn) (a.seq n)
  change a.seq n + 0 ≤ a.seq n + ((b.seq n - a.seq n) + invSucc k) at h1
  rw [add_zero, ← add_assoc, add_comm (a.seq n), sub_add_cancel] at h1
  exact h1

theorem realSub_nonneg_of_realLe {a b : CauchyReal} (h : a ≤ᵣ b) :
    realZero ≤ᵣ realSub b a := fun k => by
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  change (0 : FieldLeanRat) ≤ (b.seq n - a.seq n) + invSucc k
  have h1 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (hN n hn) (-a.seq n)
  have hl : -a.seq n + a.seq n = 0 := neg_add_cancel _
  have hr : -a.seq n + (b.seq n + invSucc k) = (b.seq n - a.seq n) + invSucc k := by
    rw [← add_assoc, add_comm (-a.seq n), ← sub_eq_add_neg]
  rw [hl, hr] at h1
  exact h1

theorem realAbs_nonneg (x : CauchyReal) : realZero ≤ᵣ realAbs x :=
  fun k => ⟨0, fun n _ => _root_.AxiomaticCircuits.m178_rat_le_trans (ratAbs_nonneg (x.seq n)) (by
    have h := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (ratAbs (x.seq n))
    rwa [add_zero] at h)⟩

theorem realAbs_zero : realAbs realZero ≈ᵣ realZero :=
  fun k => ⟨0, fun _ _ => by
    change ratAbs (ratAbs (0 : FieldLeanRat) - 0) ≤ invSucc k
    rw [ratAbs_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem realAbs_congr {x y : CauchyReal} (h : x ≈ᵣ y) : realAbs x ≈ᵣ realAbs y :=
  fun k => let ⟨N, hN⟩ := h k
  ⟨N, fun n hn => _root_.AxiomaticCircuits.m178_rat_le_trans (ratAbs_sub_ratAbs_le (x.seq n) (y.seq n)) (hN n hn)⟩

theorem realAbs_neg (x : CauchyReal) : realAbs (realNeg x) ≈ᵣ realAbs x :=
  fun k => ⟨0, fun n _ => by
    change ratAbs (ratAbs (-x.seq n) - ratAbs (x.seq n)) ≤ invSucc k
    rw [ratAbs_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem realAbs_mul (x y : CauchyReal) :
    realAbs (realMul x y) ≈ᵣ realMul (realAbs x) (realAbs y) :=
  fun k => ⟨0, fun n _ => by
    change ratAbs (ratAbs (x.seq n * y.seq n) - ratAbs (x.seq n) * ratAbs (y.seq n)) ≤ invSucc k
    rw [ratAbs_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem realAbs_add_le (x y : CauchyReal) :
    realAbs (realAdd x y) ≤ᵣ realAdd (realAbs x) (realAbs y) :=
  fun k => ⟨0, fun n _ => _root_.AxiomaticCircuits.m178_rat_le_trans (ratAbs_add_le (x.seq n) (y.seq n)) (by
    have h := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (ratAbs (x.seq n) + ratAbs (y.seq n))
    rwa [add_zero] at h)⟩

theorem realAbs_le_realBound (x : CauchyReal) : realAbs x ≤ᵣ realOfNat (realBound x) :=
  fun j => ⟨x.mod 0, fun n hn => _root_.AxiomaticCircuits.m178_rat_le_trans (realBound_spec x n hn) (by
    have h := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (ratNatCast (realBound x))
    rwa [add_zero] at h)⟩

theorem realAbs_sub_comm (x y : CauchyReal) :
    realAbs (realSub x y) ≈ᵣ realAbs (realSub y x) :=
  fun k => ⟨0, fun n _ => by
    change ratAbs (ratAbs (x.seq n - y.seq n) - ratAbs (y.seq n - x.seq n)) ≤ invSucc k
    rw [ratAbs_sub_comm (x.seq n) (y.seq n), sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem realAbs_sub_le (x y z : CauchyReal) :
    realAbs (realSub x z) ≤ᵣ realAdd (realAbs (realSub x y)) (realAbs (realSub y z)) :=
  fun k => ⟨0, fun n _ => _root_.AxiomaticCircuits.m178_rat_le_trans (ratAbs_sub_le (x.seq n) (y.seq n) (z.seq n)) (by
    have h := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k)
      (ratAbs (x.seq n - y.seq n) + ratAbs (y.seq n - z.seq n))
    rwa [add_zero] at h)⟩

theorem realMul_nonneg {a b : CauchyReal} (ha : realZero ≤ᵣ a) (hb : realZero ≤ᵣ b) :
    realZero ≤ᵣ realMul a b := by
  intro k
  let B := realBound a + realBound b + 1
  have hBpos : 0 < B := Nat.succ_pos _
  let m := B * (k + 1) - 1
  have hm1 : m + 1 = B * (k + 1) := _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos hBpos (Nat.succ_pos k))
  obtain ⟨Na, hNa⟩ := ha m
  obtain ⟨Nb, hNb⟩ := hb m
  refine ⟨natMax4 Na Nb (a.mod 0) (b.mod 0), fun n hn => ?_⟩
  have han : 0 ≤ a.seq n + invSucc m := by
    have h := hNa n (Nat.le_trans (le_natMax4_1 _ _ _ _) hn)
    change (0 : FieldLeanRat) ≤ a.seq n + invSucc m at h; exact h
  have hbn : 0 ≤ b.seq n + invSucc m := by
    have h := hNb n (Nat.le_trans (le_natMax4_2 _ _ _ _) hn)
    change (0 : FieldLeanRat) ≤ b.seq n + invSucc m at h; exact h
  have hBa : ratAbs (a.seq n) ≤ ratNatCast (realBound a) :=
    realBound_spec a n (Nat.le_trans (le_natMax4_3 _ _ _ _) hn)
  have hBb : ratAbs (b.seq n) ≤ ratNatCast (realBound b) :=
    realBound_spec b n (Nat.le_trans (le_natMax4_4 _ _ _ _) hn)
  have hprod : (0 : FieldLeanRat) ≤ (a.seq n + invSucc m) * (b.seq n + invSucc m) :=
    _root_.AxiomaticCircuits.m178_rat_mul_nonneg han hbn
  have hexp : (a.seq n + invSucc m) * (b.seq n + invSucc m) =
      a.seq n * b.seq n + (a.seq n + b.seq n + invSucc m) * invSucc m := by
    rw [mul_add, add_mul, add_mul, add_mul, add_mul]
    rw [mul_comm (invSucc m) (b.seq n)]
    calc (a.seq n * b.seq n + b.seq n * invSucc m) + (a.seq n * invSucc m + invSucc m * invSucc m)
      _ = a.seq n * b.seq n + (b.seq n * invSucc m + (a.seq n * invSucc m + invSucc m * invSucc m)) :=
          add_assoc _ _ _
      _ = a.seq n * b.seq n + ((a.seq n * invSucc m + b.seq n * invSucc m) + invSucc m * invSucc m) := by
          rw [← add_assoc (b.seq n * invSucc m), add_comm (b.seq n * invSucc m)]
  rw [hexp] at hprod
  have hsum_le : a.seq n + b.seq n + invSucc m ≤ ratNatCast B := by
    have ha_le : a.seq n ≤ ratNatCast (realBound a) := _root_.AxiomaticCircuits.m178_rat_le_trans (le_ratAbs_self _) hBa
    have hb_le : b.seq n ≤ ratNatCast (realBound b) := _root_.AxiomaticCircuits.m178_rat_le_trans (le_ratAbs_self _) hBb
    have hi_le : invSucc m ≤ (1 : FieldLeanRat) := by
      have := invSucc_le_invSucc (Nat.zero_le m)
      have h0 : invSucc 0 = (1 : FieldLeanRat) := by
        rw [invSucc_eq_inv]; change inv (ratNatCast 1) = 1; rw [_root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one]
      rwa [h0] at this
    calc a.seq n + b.seq n + invSucc m
      _ ≤ (ratNatCast (realBound a) + ratNatCast (realBound b)) + 1 :=
          _root_.AxiomaticCircuits.m178_rat_add_le_add (_root_.AxiomaticCircuits.m178_rat_add_le_add ha_le hb_le) hi_le
      _ = ratNatCast (realBound a + realBound b + 1) := by
          rw [ratNatCast_add, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one]
      _ = ratNatCast B := rfl
  have herr : (a.seq n + b.seq n + invSucc m) * invSucc m ≤ invSucc k := by
    have h1 : (a.seq n + b.seq n + invSucc m) * invSucc m ≤ ratNatCast B * invSucc m :=
      _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right hsum_le (invSucc_nonneg m)
    have h2 : ratNatCast B * invSucc m = invSucc k := by
      rw [invSucc_eq_inv, invSucc_eq_inv, hm1, ratNatCast_mul]
      have hBp : (0 : FieldLeanRat) < ratNatCast B := by
        have := ratNatCast_pos (B - 1); rwa [_root_.AxiomaticCircuits.nat_sub_add_cancel hBpos] at this
      have hkp : (0 : FieldLeanRat) < ratNatCast (k + 1) := ratNatCast_pos k
      exact cc_mul_inv_cancel_left (ne_of_gt hBp) (ne_of_gt hkp)
    rwa [h2] at h1
  change (0 : FieldLeanRat) ≤ a.seq n * b.seq n + invSucc k
  exact _root_.AxiomaticCircuits.m178_rat_le_trans hprod (_root_.AxiomaticCircuits.m178_rat_add_le_add_left herr (a.seq n * b.seq n))

theorem realMul_le_mul_of_nonneg_left {a b c : CauchyReal}
    (ha : realZero ≤ᵣ a) (hbc : b ≤ᵣ c) : realMul a b ≤ᵣ realMul a c := by
  apply realLe_of_realSub_nonneg
  have heq : realMul a (realSub c b) ≈ᵣ realSub (realMul a c) (realMul a b) := fun k =>
    ⟨0, fun n _ => by
      change ratAbs (a.seq n * (c.seq n - b.seq n) - (a.seq n * c.seq n - a.seq n * b.seq n)) ≤ invSucc k
      rw [sub_eq_add_neg (c.seq n), mul_add, mul_neg, ← sub_eq_add_neg, sub_self, ratAbs_zero]
      exact invSucc_nonneg k⟩
  exact realLe_congr (realEquiv_refl realZero) heq (realMul_nonneg ha (realSub_nonneg_of_realLe hbc))

theorem realMul_le_mul_of_nonneg_right {a b c : CauchyReal}
    (hc : realZero ≤ᵣ c) (hab : a ≤ᵣ b) : realMul a c ≤ᵣ realMul b c :=
  realLe_congr (realMul_comm c a) (realMul_comm c b) (realMul_le_mul_of_nonneg_left hc hab)

theorem realMul_le_mul_of_nonneg {a b c d : CauchyReal}
    (ha : realZero ≤ᵣ a) (hd : realZero ≤ᵣ d) (hab : a ≤ᵣ b) (hcd : c ≤ᵣ d) :
    realMul a c ≤ᵣ realMul b d :=
  realLe_trans (realMul_le_mul_of_nonneg_left ha hcd) (realMul_le_mul_of_nonneg_right hd hab)

theorem realEquiv_of_tendsto {x y : CauchyReal} {s : Nat → CauchyReal}
    (hx : ∀ k, ∃ N, ∀ n, N ≤ n → realAbs (realSub (s n) x) ≤ᵣ realOfRat (invSucc k))
    (hy : ∀ k, ∃ N, ∀ n, N ≤ n → realAbs (realSub (s n) y) ≤ᵣ realOfRat (invSucc k)) :
    x ≈ᵣ y := by
  intro k
  let k2 := 2 * k + 1
  obtain ⟨Nx, hNx⟩ := hx (2 * k2 + 1)
  obtain ⟨Ny, hNy⟩ := hy (2 * k2 + 1)
  let N := natMax Nx Ny
  have h1 := hNx N (le_natMax_left Nx Ny)
  have h2 := hNy N (le_natMax_right Nx Ny)
  have hsum : realAbs (realSub x y) ≤ᵣ
      realAdd (realAbs (realSub x (s N))) (realAbs (realSub (s N) y)) :=
    realAbs_sub_le x (s N) y
  have hsym := realLe_congr (realAbs_sub_comm (s N) x) (realEquiv_refl _) h1
  have hle := realLe_trans hsum (realAdd_le_add hsym h2)
  have hadd : realAdd (realOfRat (invSucc (2 * k2 + 1))) (realOfRat (invSucc (2 * k2 + 1))) ≈ᵣ
      realOfRat (invSucc k2) := fun j => ⟨0, fun _ _ => by
    change ratAbs ((invSucc (2 * k2 + 1) + invSucc (2 * k2 + 1)) - invSucc k2) ≤ invSucc j
    rw [invSucc_add_invSucc_eq, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩
  have hbound : realAbs (realSub x y) ≤ᵣ realOfRat (invSucc k2) :=
    realLe_congr (realEquiv_refl _) hadd hle
  obtain ⟨M, hM⟩ := hbound k2
  refine ⟨M, fun n hn => ?_⟩
  have hMn := hM n hn
  change ratAbs (x.seq n - y.seq n) ≤ invSucc k2 + invSucc k2 at hMn
  rwa [invSucc_add_invSucc_eq] at hMn

/-! ## Section 1: Finite Sums -/

/-- Finite sum of the first `n` terms of a sequence of `CauchyReal` values. -/
def realSum (g : Nat → CauchyReal) : Nat → CauchyReal
  | 0 => realZero
  | n + 1 => realAdd (realSum g n) (g n)

theorem realSum_zero (g : Nat → CauchyReal) : realSum g 0 = realZero := rfl
theorem realSum_succ (g : Nat → CauchyReal) (n : Nat) :
    realSum g (n + 1) = realAdd (realSum g n) (g n) := rfl

theorem realSum_congr {g₁ g₂ : Nat → CauchyReal} (h : ∀ i, g₁ i ≈ᵣ g₂ i) :
    ∀ n, realSum g₁ n ≈ᵣ realSum g₂ n
  | 0 => realEquiv_refl realZero
  | n + 1 => realAdd_congr (realSum_congr h n) (h n)

theorem realSum_add (g₁ g₂ : Nat → CauchyReal) :
    ∀ n, realSum (fun i => realAdd (g₁ i) (g₂ i)) n ≈ᵣ realAdd (realSum g₁ n) (realSum g₂ n)
  | 0 => realEquiv_symm (realAdd_zero realZero)
  | n + 1 => by
    have ih := realSum_add g₁ g₂ n
    refine realEquiv_trans (realAdd_congr ih (realEquiv_refl _)) ?_
    refine realEquiv_trans (realAdd_assoc _ _ _) ?_
    refine realEquiv_trans (realAdd_congr (realEquiv_refl _) (realEquiv_symm (realAdd_assoc _ _ _))) ?_
    refine realEquiv_trans (realAdd_congr (realEquiv_refl _)
      (realAdd_congr (realAdd_comm _ _) (realEquiv_refl _))) ?_
    refine realEquiv_trans (realAdd_congr (realEquiv_refl _) (realAdd_assoc _ _ _)) ?_
    exact realEquiv_symm (realAdd_assoc _ _ _)

theorem realSum_mul_left (c : CauchyReal) (g : Nat → CauchyReal) :
    ∀ n, realSum (fun i => realMul c (g i)) n ≈ᵣ realMul c (realSum g n)
  | 0 => realEquiv_symm (realMul_zero_right c)
  | n + 1 =>
    realEquiv_trans (realAdd_congr (realSum_mul_left c g n) (realEquiv_refl _))
      (realEquiv_symm (realLeft_distrib c (realSum g n) (g n)))

theorem realSum_const (c : CauchyReal) :
    ∀ n, realSum (fun _ => c) n ≈ᵣ realMul (realOfNat n) c
  | 0 => realEquiv_symm (realMul_zero_left c)
  | n + 1 => by
    have ih := realSum_const c n
    have hsucc : realOfNat (n + 1) ≈ᵣ realAdd (realOfNat n) realOne := fun k => ⟨0, fun _ _ => by
      change ratAbs (ratNatCast (n + 1) - (ratNatCast n + 1)) ≤ invSucc k
      rw [ratNatCast_succ, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
    refine realEquiv_trans (realAdd_congr ih (realEquiv_refl c)) ?_
    refine realEquiv_trans (realAdd_congr (realEquiv_refl _) (realEquiv_symm (realOne_mul c))) ?_
    refine realEquiv_trans (realEquiv_symm (realRight_distrib (realOfNat n) realOne c)) ?_
    exact realMul_congr (realEquiv_symm hsucc) (realEquiv_refl c)

theorem realSum_telescope (h : Nat → CauchyReal) :
    ∀ n, realSum (fun i => realSub (h (i + 1)) (h i)) n ≈ᵣ realSub (h n) (h 0)
  | 0 => realEquiv_symm (_root_.AxiomaticCircuits.realSub_self (h 0))
  | n + 1 => by
    have ih := realSum_telescope h n
    refine realEquiv_trans (realAdd_congr ih (realEquiv_refl _)) ?_
    intro k; refine ⟨0, fun m _ => ?_⟩
    change ratAbs (((h n).seq m - (h 0).seq m) + ((h (n + 1)).seq m - (h n).seq m) -
      ((h (n + 1)).seq m - (h 0).seq m)) ≤ invSucc k
    have heq : ((h n).seq m - (h 0).seq m) + ((h (n + 1)).seq m - (h n).seq m) =
        (h (n + 1)).seq m - (h 0).seq m := by
      calc ((h n).seq m - (h 0).seq m) + ((h (n + 1)).seq m - (h n).seq m)
        _ = ((h n).seq m + -(h n).seq m) + ((h (n + 1)).seq m + -(h 0).seq m) := by
            rw [sub_eq_add_neg ((h n).seq m), sub_eq_add_neg ((h (n + 1)).seq m),
                add_add_add_comm ((h n).seq m) (-(h 0).seq m),
                add_comm (-(h 0).seq m) (-(h n).seq m),
                add_add_add_comm]
        _ = 0 + ((h (n + 1)).seq m + -(h 0).seq m) := by rw [add_neg_cancel]
        _ = (h (n + 1)).seq m - (h 0).seq m := by rw [zero_add, ← sub_eq_add_neg]
    rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg k

theorem realSum_le_sum {g₁ g₂ : Nat → CauchyReal} (h : ∀ i, g₁ i ≤ᵣ g₂ i) :
    ∀ n, realSum g₁ n ≤ᵣ realSum g₂ n
  | 0 => realLe_refl realZero
  | n + 1 => realAdd_le_add (realSum_le_sum h n) (h n)

theorem realSum_abs_le (g : Nat → CauchyReal) :
    ∀ n, realAbs (realSum g n) ≤ᵣ realSum (fun i => realAbs (g i)) n
  | 0 => realLe_of_equiv realAbs_zero
  | n + 1 => realLe_trans (realAbs_add_le (realSum g n) (g n))
      (realAdd_le_add (realSum_abs_le g n) (realLe_refl (realAbs (g n))))

/-! ## Section 2: Bishop–Bridges Uniform Continuity & Differentiability (`HasUniformDeriv`) -/

/-- Bishop–Bridges uniform continuity on `[a, b]` with explicit modulus `ω : Nat → Nat`. -/
def UniformlyContinuousOn (f : CauchyReal → CauchyReal) (a b : CauchyReal) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (x y : CauchyReal),
    a ≤ᵣ x → x ≤ᵣ b → a ≤ᵣ y → y ≤ᵣ b →
    realAbs (realSub y x) ≤ᵣ realOfRat (invSucc (ω k)) →
    realAbs (realSub (f y) (f x)) ≤ᵣ realOfRat (invSucc k)

theorem const_uniformlyContinuousOn (c a b : CauchyReal) :
    UniformlyContinuousOn (fun _ => c) a b (fun _ => 0) :=
  fun k _ _ _ _ _ _ _ =>
    realLe_trans (realLe_of_equiv (realEquiv_trans (realAbs_congr (_root_.AxiomaticCircuits.realSub_self c)) realAbs_zero))
      (realOfRat_invSucc_nonneg k)

theorem id_uniformlyContinuousOn (a b : CauchyReal) :
    UniformlyContinuousOn (fun x => x) a b (fun k => k) :=
  fun _ _ _ _ _ _ _ h => h

theorem uniformlyContinuousOn_subinterval {f : CauchyReal → CauchyReal}
    {a b c d : CauchyReal} {ω : Nat → Nat}
    (hac : a ≤ᵣ c) (hdb : d ≤ᵣ b) (hf : UniformlyContinuousOn f a b ω) :
    UniformlyContinuousOn f c d ω :=
  fun k x y hcx hxd hcy hyd hxy =>
    hf k x y (realLe_trans hac hcx) (realLe_trans hxd hdb)
      (realLe_trans hac hcy) (realLe_trans hyd hdb) hxy

theorem uniformlyContinuousOn_congr {f g : CauchyReal → CauchyReal}
    {a b : CauchyReal} {ω : Nat → Nat}
    (hfg : ∀ x, a ≤ᵣ x → x ≤ᵣ b → f x ≈ᵣ g x)
    (hf : UniformlyContinuousOn f a b ω) :
    UniformlyContinuousOn g a b ω :=
  fun k x y hax hxb hay hyb hxy =>
    realLe_congr (realAbs_congr (realSub_congr (hfg y hay hyb) (hfg x hax hxb)))
      (realEquiv_refl _) (hf k x y hax hxb hay hyb hxy)

/-- Bishop–Bridges uniform differentiability on `[a, b]` with explicit modulus `ω : Nat → Nat`.
    For every `k` and `x, y ∈ [a, b]` with `|y - x| ≤ 1/(ω k + 1)`:
    `|f(y) - f(x) - f'(x)·(y - x)| ≤ (1/(k+1)) · |y - x|`. -/
def HasUniformDeriv (f f' : CauchyReal → CauchyReal) (a b : CauchyReal) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (x y : CauchyReal),
    a ≤ᵣ x → x ≤ᵣ b → a ≤ᵣ y → y ≤ᵣ b →
    realAbs (realSub y x) ≤ᵣ realOfRat (invSucc (ω k)) →
    realAbs (realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x))) ≤ᵣ
      realMul (realOfRat (invSucc k)) (realAbs (realSub y x))

theorem hasUniformDeriv_const (c a b : CauchyReal) :
    HasUniformDeriv (fun _ => c) (fun _ => realZero) a b (fun _ => 0) := by
  intro k x y _ _ _ _ _
  have hzero : realSub (realSub c c) (realMul realZero (realSub y x)) ≈ᵣ realZero :=
    realEquiv_trans (realSub_congr (_root_.AxiomaticCircuits.realSub_self c) (realMul_zero_left (realSub y x)))
      (_root_.AxiomaticCircuits.realSub_self realZero)
  exact realLe_trans
    (realLe_of_equiv (realEquiv_trans (realAbs_congr hzero) realAbs_zero))
    (realMul_nonneg (realOfRat_invSucc_nonneg k) (realAbs_nonneg _))

theorem hasUniformDeriv_id (a b : CauchyReal) :
    HasUniformDeriv (fun x => x) (fun _ => realOne) a b (fun _ => 0) := by
  intro k x y _ _ _ _ _
  have hzero : realSub (realSub y x) (realMul realOne (realSub y x)) ≈ᵣ realZero :=
    realEquiv_trans (realSub_congr (realEquiv_refl _) (realOne_mul (realSub y x)))
      (_root_.AxiomaticCircuits.realSub_self (realSub y x))
  exact realLe_trans
    (realLe_of_equiv (realEquiv_trans (realAbs_congr hzero) realAbs_zero))
    (realMul_nonneg (realOfRat_invSucc_nonneg k) (realAbs_nonneg _))

theorem hasUniformDeriv_add {f f' g g' : CauchyReal → CauchyReal}
    {a b : CauchyReal} {ωf ωg : Nat → Nat}
    (hf : HasUniformDeriv f f' a b ωf) (hg : HasUniformDeriv g g' a b ωg) :
    HasUniformDeriv (fun x => realAdd (f x) (g x)) (fun x => realAdd (f' x) (g' x))
      a b (fun k => natMax (ωf (2 * k + 1)) (ωg (2 * k + 1))) := by
  intro k x y hax hxb hay hyb hxy
  have hxf := hf (2 * k + 1) x y hax hxb hay hyb
    (realLe_trans hxy (fun j => ⟨0, fun _ _ => _root_.AxiomaticCircuits.m178_rat_le_trans
      (invSucc_le_invSucc (le_natMax_left _ _))
      (by have h := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (invSucc (ωf (2 * k + 1))); rwa [add_zero] at h)⟩))
  have hxg := hg (2 * k + 1) x y hax hxb hay hyb
    (realLe_trans hxy (fun j => ⟨0, fun _ _ => _root_.AxiomaticCircuits.m178_rat_le_trans
      (invSucc_le_invSucc (le_natMax_right _ _))
      (by have h := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (invSucc (ωg (2 * k + 1))); rwa [add_zero] at h)⟩))
  have hrearr :
      realSub (realSub (realAdd (f y) (g y)) (realAdd (f x) (g x)))
        (realMul (realAdd (f' x) (g' x)) (realSub y x)) ≈ᵣ
      realAdd
        (realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x)))
        (realSub (realSub (g y) (g x)) (realMul (g' x) (realSub y x))) := by
    intro j; refine ⟨0, fun n _ => ?_⟩
    change ratAbs (((((f y).seq n + (g y).seq n) - ((f x).seq n + (g x).seq n)) -
        ((f' x).seq n + (g' x).seq n) * (y.seq n - x.seq n)) -
      ((((f y).seq n - (f x).seq n) - (f' x).seq n * (y.seq n - x.seq n)) +
        (((g y).seq n - (g x).seq n) - (g' x).seq n * (y.seq n - x.seq n)))) ≤ invSucc j
    have heq : (((f y).seq n + (g y).seq n) - ((f x).seq n + (g x).seq n)) -
        ((f' x).seq n + (g' x).seq n) * (y.seq n - x.seq n) =
      (((f y).seq n - (f x).seq n) - (f' x).seq n * (y.seq n - x.seq n)) +
        (((g y).seq n - (g x).seq n) - (g' x).seq n * (y.seq n - x.seq n)) := by
      rw [add_mul]
      rw [sub_eq_add_neg ((f y).seq n + (g y).seq n),
          sub_eq_add_neg (((f y).seq n + (g y).seq n) + _),
          _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev]
      rw [sub_eq_add_neg ((f y).seq n), sub_eq_add_neg ((f y).seq n + _),
          sub_eq_add_neg ((g y).seq n), sub_eq_add_neg ((g y).seq n + _)]
      rw [add_add_add_comm ((f y).seq n) ((g y).seq n),
          add_add_add_comm ((f y).seq n + -(f x).seq n) ((g y).seq n + -(g x).seq n)]
    rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg j
  have hsum := realLe_trans
    (realLe_of_equiv (realAbs_congr hrearr))
    (realLe_trans (realAbs_add_le _ _) (realAdd_le_add hxf hxg))
  have hhalf :
      realAdd (realMul (realOfRat (invSucc (2 * k + 1))) (realAbs (realSub y x)))
        (realMul (realOfRat (invSucc (2 * k + 1))) (realAbs (realSub y x))) ≈ᵣ
      realMul (realOfRat (invSucc k)) (realAbs (realSub y x)) :=
    realEquiv_trans (realEquiv_symm (realRight_distrib _ _ _))
      (realMul_congr (fun j => ⟨0, fun _ _ => by
        change ratAbs ((invSucc (2 * k + 1) + invSucc (2 * k + 1)) - invSucc k) ≤ invSucc j
        rw [invSucc_add_invSucc_eq, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩)
        (realEquiv_refl _))
  exact realLe_congr (realEquiv_refl _) hhalf hsum

theorem hasUniformDeriv_scale (c : CauchyReal) {f f' : CauchyReal → CauchyReal}
    {a b : CauchyReal} {ωf : Nat → Nat}
    (hf : HasUniformDeriv f f' a b ωf) :
    HasUniformDeriv (fun x => realMul c (f x)) (fun x => realMul c (f' x))
      a b (fun k => ωf (realBound c * (k + 1) - 1)) := by
  intro k x y hax hxb hay hyb hxy
  let B := realBound c
  have hBpos : 0 < B := realBound_pos c
  let m := B * (k + 1) - 1
  have hm1 : m + 1 = B * (k + 1) := _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos hBpos (Nat.succ_pos k))
  have hxf := hf m x y hax hxb hay hyb hxy
  have hrearr :
      realSub (realSub (realMul c (f y)) (realMul c (f x)))
        (realMul (realMul c (f' x)) (realSub y x)) ≈ᵣ
      realMul c (realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x))) := by
    intro j; refine ⟨0, fun n _ => ?_⟩
    change ratAbs (((c.seq n * (f y).seq n - c.seq n * (f x).seq n) -
        (c.seq n * (f' x).seq n) * (y.seq n - x.seq n)) -
      c.seq n * (((f y).seq n - (f x).seq n) - (f' x).seq n * (y.seq n - x.seq n))) ≤ invSucc j
    have heq : (c.seq n * (f y).seq n - c.seq n * (f x).seq n) -
        (c.seq n * (f' x).seq n) * (y.seq n - x.seq n) =
      c.seq n * (((f y).seq n - (f x).seq n) - (f' x).seq n * (y.seq n - x.seq n)) := by
      rw [sub_eq_add_neg ((f y).seq n - (f x).seq n), mul_add, mul_neg,
          sub_eq_add_neg ((f y).seq n), mul_add, mul_neg,
          ← sub_eq_add_neg, ← sub_eq_add_neg, mul_assoc]
    rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg j
  have habs_c : realAbs c ≤ᵣ realOfNat B := fun j => ⟨c.mod 0, fun n hn =>
    _root_.AxiomaticCircuits.m178_rat_le_trans (realBound_spec c n hn) (by
      have h := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (ratNatCast B); rwa [add_zero] at h)⟩
  have h1 := realLe_trans
    (realLe_of_equiv (realEquiv_trans (realAbs_congr hrearr) (realAbs_mul c _)))
    (realMul_le_mul_of_nonneg (realAbs_nonneg c)
      (realMul_nonneg (realOfRat_invSucc_nonneg m) (realAbs_nonneg _))
      habs_c hxf)
  have hBmul : realMul (realOfNat B) (realOfRat (invSucc m)) ≈ᵣ realOfRat (invSucc k) :=
    fun j => ⟨0, fun _ _ => by
      change ratAbs (ratNatCast B * invSucc m - invSucc k) ≤ invSucc j
      rw [invSucc_eq_inv, invSucc_eq_inv, hm1, ratNatCast_mul]
      have hBp : (0 : FieldLeanRat) < ratNatCast B := by
        have := ratNatCast_pos (B - 1); rwa [_root_.AxiomaticCircuits.nat_sub_add_cancel hBpos] at this
      rw [cc_mul_inv_cancel_left (ne_of_gt hBp) (ne_of_gt (ratNatCast_pos k)), sub_self, ratAbs_zero]
      exact invSucc_nonneg j⟩
  exact realLe_congr (realEquiv_refl _)
    (realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
      (realMul_congr hBmul (realEquiv_refl _))) h1

theorem hasUniformDeriv_neg {f f' : CauchyReal → CauchyReal}
    {a b : CauchyReal} {ωf : Nat → Nat}
    (hf : HasUniformDeriv f f' a b ωf) :
    HasUniformDeriv (fun x => realNeg (f x)) (fun x => realNeg (f' x)) a b ωf := by
  intro k x y hax hxb hay hyb hxy
  have hxf := hf k x y hax hxb hay hyb hxy
  have heq :
      realSub (realSub (realNeg (f y)) (realNeg (f x)))
        (realMul (realNeg (f' x)) (realSub y x)) ≈ᵣ
      realNeg (realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x))) := by
    intro j; refine ⟨0, fun n _ => ?_⟩
    change ratAbs (((-(f y).seq n - -(f x).seq n) - (-(f' x).seq n) * (y.seq n - x.seq n)) -
      -(((f y).seq n - (f x).seq n) - (f' x).seq n * (y.seq n - x.seq n))) ≤ invSucc j
    have hval : (-(f y).seq n - -(f x).seq n) - (-(f' x).seq n) * (y.seq n - x.seq n) =
        -(((f y).seq n - (f x).seq n) - (f' x).seq n * (y.seq n - x.seq n)) := by
      rw [neg_mul, sub_eq_add_neg (-(f y).seq n), sub_eq_add_neg ((f y).seq n),
          sub_eq_add_neg (-(f y).seq n + _), sub_eq_add_neg ((f y).seq n + _),
          _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev]
    rw [hval, sub_self, ratAbs_zero]; exact invSucc_nonneg j
  exact realLe_congr (realEquiv_symm (realEquiv_trans (realAbs_congr heq) (realAbs_neg _)))
    (realEquiv_refl _) hxf

theorem hasUniformDeriv_sub {f f' g g' : CauchyReal → CauchyReal}
    {a b : CauchyReal} {ωf ωg : Nat → Nat}
    (hf : HasUniformDeriv f f' a b ωf) (hg : HasUniformDeriv g g' a b ωg) :
    HasUniformDeriv (fun x => realSub (f x) (g x)) (fun x => realSub (f' x) (g' x))
      a b (fun k => natMax (ωf (2 * k + 1)) (ωg (2 * k + 1))) := by
  intro k x y hax hxb hay hyb hxy
  have h := hasUniformDeriv_add hf (hasUniformDeriv_neg hg) k x y hax hxb hay hyb hxy
  have heq1 : realSub (realSub (realSub (f y) (g y)) (realSub (f x) (g x)))
      (realMul (realSub (f' x) (g' x)) (realSub y x)) ≈ᵣ
    realSub (realSub (realAdd (f y) (realNeg (g y))) (realAdd (f x) (realNeg (g x))))
      (realMul (realAdd (f' x) (realNeg (g' x))) (realSub y x)) :=
    realSub_congr
      (realSub_congr (realSub_eq_add_neg _ _) (realSub_eq_add_neg _ _))
      (realMul_congr (realSub_eq_add_neg _ _) (realEquiv_refl _))
  exact realLe_congr (realEquiv_symm (realAbs_congr heq1)) (realEquiv_refl _) h

theorem hasUniformDeriv_congr {f f' g g' : CauchyReal → CauchyReal}
    {a b : CauchyReal} {ω : Nat → Nat}
    (hf : ∀ x, a ≤ᵣ x → x ≤ᵣ b → f x ≈ᵣ g x)
    (hf' : ∀ x, a ≤ᵣ x → x ≤ᵣ b → f' x ≈ᵣ g' x)
    (hd : HasUniformDeriv f f' a b ω) :
    HasUniformDeriv g g' a b ω :=
  fun k x y hax hxb hay hyb hxy =>
    realLe_congr
      (realAbs_congr (realSub_congr (realSub_congr (hf y hay hyb) (hf x hax hxb))
        (realMul_congr (hf' x hax hxb) (realEquiv_refl _))))
      (realEquiv_refl _) (hd k x y hax hxb hay hyb hxy)

/-! ## Section 3: Uniform-Partition Riemann Sum & Constructive Integral -/

/-- Step size `(b - a) / (N + 1)` of a uniform partition of `[a, b]` into `N + 1` subintervals. -/
def stepSize (a b : CauchyReal) (N : Nat) : CauchyReal :=
  realMul (realSub b a) (realOfRat (invSucc N))

/-- Left-endpoint uniform-partition Riemann sum `Σ_{i=0}^{N} f(a + i·h) · h`. -/
def riemannSum (f : CauchyReal → CauchyReal) (a b : CauchyReal) (N : Nat) : CauchyReal :=
  realMul (realSum (fun i => f (realAdd a (realMul (realOfNat i) (stepSize a b N)))) (N + 1))
    (stepSize a b N)

theorem riemannSum_congr {f g : CauchyReal → CauchyReal} {a b : CauchyReal}
    (h : ∀ x, f x ≈ᵣ g x) (N : Nat) :
    riemannSum f a b N ≈ᵣ riemannSum g a b N :=
  realMul_congr (realSum_congr (fun _ => h _) (N + 1)) (realEquiv_refl _)

theorem riemannSum_const (c a b : CauchyReal) (N : Nat) :
    riemannSum (fun _ => c) a b N ≈ᵣ realMul c (realSub b a) := by
  unfold riemannSum stepSize
  have h1 := realSum_const c (N + 1)
  refine realEquiv_trans (realMul_congr h1 (realEquiv_refl _)) ?_
  intro k; refine ⟨0, fun n _ => ?_⟩
  change ratAbs ((ratNatCast (N + 1) * c.seq n) * ((b.seq n - a.seq n) * invSucc N) -
    c.seq n * (b.seq n - a.seq n)) ≤ invSucc k
  have heq : (ratNatCast (N + 1) * c.seq n) * ((b.seq n - a.seq n) * invSucc N) =
      c.seq n * (b.seq n - a.seq n) := by
    calc (ratNatCast (N + 1) * c.seq n) * ((b.seq n - a.seq n) * invSucc N)
      _ = (ratNatCast (N + 1) * invSucc N) * (c.seq n * (b.seq n - a.seq n)) := by
          rw [mul_comm (b.seq n - a.seq n) (invSucc N),
              mul_assoc (ratNatCast (N + 1)) (c.seq n),
              ← mul_assoc (c.seq n) (invSucc N),
              mul_comm (c.seq n) (invSucc N),
              mul_assoc (invSucc N) (c.seq n),
              ← mul_assoc (ratNatCast (N + 1)) (invSucc N)]
      _ = 1 * (c.seq n * (b.seq n - a.seq n)) := by
          rw [invSucc_eq_inv, mul_inv_cancel (ratNatCast_ne_zero N)]
      _ = c.seq n * (b.seq n - a.seq n) := one_mul _
  rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg k

theorem riemannSum_add (f g : CauchyReal → CauchyReal) (a b : CauchyReal) (N : Nat) :
    riemannSum (fun x => realAdd (f x) (g x)) a b N ≈ᵣ
      realAdd (riemannSum f a b N) (riemannSum g a b N) :=
  realEquiv_trans (realMul_congr (realSum_add _ _ (N + 1)) (realEquiv_refl _))
    (realRight_distrib _ _ _)

theorem riemannSum_scale (c : CauchyReal) (f : CauchyReal → CauchyReal) (a b : CauchyReal) (N : Nat) :
    riemannSum (fun x => realMul c (f x)) a b N ≈ᵣ realMul c (riemannSum f a b N) :=
  realEquiv_trans (realMul_congr (realSum_mul_left c _ (N + 1)) (realEquiv_refl _))
    (realMul_assoc c _ _)



/-! ## Section 2b: Product Rule, Lipschitz Bound & Chain Rule -/

private theorem realOfRat_invSucc_le {m n : Nat} (h : n ≤ m) :
    realOfRat (invSucc m) ≤ᵣ realOfRat (invSucc n) :=
  fun j => ⟨0, fun _ _ => _root_.AxiomaticCircuits.m178_rat_le_trans (invSucc_le_invSucc h) (by
    have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (invSucc n); rwa [add_zero] at hh)⟩

private theorem realOfRat_invSucc_half_add (k : Nat) :
    realAdd (realOfRat (invSucc (2 * k + 1))) (realOfRat (invSucc (2 * k + 1))) ≈ᵣ
      realOfRat (invSucc k) :=
  fun j => ⟨0, fun _ _ => by
    change ratAbs ((invSucc (2 * k + 1) + invSucc (2 * k + 1)) - invSucc k) ≤ invSucc j
    rw [invSucc_add_invSucc_eq, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩

private theorem realOfRat_invSucc_third_add (k : Nat) :
    realAdd (realAdd (realOfRat (invSucc (3 * k + 2))) (realOfRat (invSucc (3 * k + 2))))
      (realOfRat (invSucc (3 * k + 2))) ≈ᵣ realOfRat (invSucc k) :=
  fun j => ⟨0, fun _ _ => by
    change ratAbs (((invSucc (3 * k + 2) + invSucc (3 * k + 2)) + invSucc (3 * k + 2)) - invSucc k) ≤ invSucc j
    rw [invSucc_add3_eq, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩

private theorem realOfNat_mul_invSucc_cancel (B : Nat) (hB : 0 < B) (k : Nat) :
    realMul (realOfNat B) (realOfRat (invSucc (B * (k + 1) - 1))) ≈ᵣ realOfRat (invSucc k) :=
  fun j => ⟨0, fun _ _ => by
    change ratAbs (ratNatCast B * invSucc (B * (k + 1) - 1) - invSucc k) ≤ invSucc j
    rw [invSucc_eq_inv, invSucc_eq_inv,
        _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos hB (Nat.succ_pos k)), ratNatCast_mul]
    have hBp : (0 : FieldLeanRat) < ratNatCast B := by
      have := ratNatCast_pos (B - 1); rwa [_root_.AxiomaticCircuits.nat_sub_add_cancel hB] at this
    rw [cc_mul_inv_cancel_left (ne_of_gt hBp) (ne_of_gt (ratNatCast_pos k)), sub_self, ratAbs_zero]
    exact invSucc_nonneg j⟩

private theorem realAbs_add3_le (x y z : CauchyReal) :
    realAbs (realAdd (realAdd x y) z) ≤ᵣ realAdd (realAdd (realAbs x) (realAbs y)) (realAbs z) :=
  realLe_trans (realAbs_add_le (realAdd x y) z)
    (realAdd_le_add (realAbs_add_le x y) (realLe_refl (realAbs z)))

private theorem realOfRat_invSucc_le_one (m : Nat) : realOfRat (invSucc m) ≤ᵣ realOne :=
  fun j => ⟨0, fun _ _ => by
    have h0 : invSucc 0 = (1 : FieldLeanRat) := by
      rw [invSucc_eq_inv]; change inv (ratNatCast 1) = 1; rw [_root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one]
    have hle : invSucc m ≤ (1 : FieldLeanRat) := by
      have := invSucc_le_invSucc (Nat.zero_le m); rwa [h0] at this
    exact _root_.AxiomaticCircuits.m178_rat_le_trans hle (by
      have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (1 : FieldLeanRat); rwa [add_zero] at hh)⟩

theorem shared_161_realOfNat_nonneg (n : Nat) : realZero ≤ᵣ realOfNat n :=
  fun j => ⟨0, fun _ _ => _root_.AxiomaticCircuits.m178_rat_le_trans (ratNatCast_nonneg n) (by
    have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (ratNatCast n); rwa [add_zero] at hh)⟩

private theorem cc_mul_sub_expand (a b c : FieldLeanRat) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg b c, mul_add, mul_neg, ← sub_eq_add_neg]

private theorem cc_sub_mul_expand (a b c : FieldLeanRat) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg a b, add_mul, neg_mul, ← sub_eq_add_neg]


private theorem cc_prod_core (fy fx gy gx : FieldLeanRat) :
    (gx * (fy - fx) + fx * (gy - gx)) + (gy - gx) * (fy - fx) = fy * gy - fx * gx := by
  have h1 : fx * (gy - gx) + (gy - gx) * (fy - fx) = fy * (gy - gx) := by
    rw [mul_comm fx (gy - gx), ← mul_add, add_comm fx (fy - fx), sub_add_cancel, mul_comm]
  rw [add_assoc, h1, cc_mul_sub_expand gx fy fx, cc_mul_sub_expand fy gy gx,
      mul_comm gx fy, mul_comm gx fx]
  rw [add_comm (fy * gx - fx * gx), _root_.AxiomaticCircuits.shared_503_ct_telescope]

private theorem cc_prod_rule_ident (fy fx gy gx df dg dx : FieldLeanRat) :
    (fy * gy - fx * gx) - (df * gx + fx * dg) * dx =
    (gx * ((fy - fx) - df * dx) + fx * ((gy - gx) - dg * dx)) + (gy - gx) * (fy - fx) := by
  have hterm : gx * (df * dx) + fx * (dg * dx) = (df * gx + fx * dg) * dx := by
    rw [add_mul, ← mul_assoc gx df dx, mul_comm gx df, mul_assoc fx dg dx]
  rw [cc_mul_sub_expand gx, cc_mul_sub_expand fx, ← cc_prod_core fy fx gy gx]
  rw [sub_eq_add_neg (gx * (fy - fx)), sub_eq_add_neg (fx * (gy - gx)),
      add_add_add_comm (gx * (fy - fx)), ← _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, hterm]
  rw [sub_eq_add_neg ((gx * (fy - fx) + fx * (gy - gx)) + (gy - gx) * (fy - fx)),
      add_comm (gx * (fy - fx) + fx * (gy - gx)) ((gy - gx) * (fy - fx)),
      add_assoc ((gy - gx) * (fy - fx)),
      add_comm ((gy - gx) * (fy - fx)) (gx * (fy - fx) + fx * (gy - gx) + -((df * gx + fx * dg) * dx))]

/-- **Local Lipschitz Bound from Bounded Derivative**:
    If `f` has uniform derivative `f'` on `[a, b]` with `|f'(x)| ≤ M`, then for all
    `x, y ∈ [a, b]` with `|y - x| ≤ 1/(ωf 0 + 1)`: `|f(y) - f(x)| ≤ (M + 1) · |y - x|`. -/
theorem hasUniformDeriv_lipschitz_of_bound {f f' : CauchyReal → CauchyReal}
    {a b : CauchyReal} {ωf : Nat → Nat} {M : Nat}
    (hf : HasUniformDeriv f f' a b ωf)
    (hM : ∀ x, a ≤ᵣ x → x ≤ᵣ b → realAbs (f' x) ≤ᵣ realOfNat M)
    {x y : CauchyReal} (hax : a ≤ᵣ x) (hxb : x ≤ᵣ b) (hay : a ≤ᵣ y) (hyb : y ≤ᵣ b)
    (hxy : realAbs (realSub y x) ≤ᵣ realOfRat (invSucc (ωf 0))) :
    realAbs (realSub (f y) (f x)) ≤ᵣ realMul (realOfNat (M + 1)) (realAbs (realSub y x)) := by
  have hd := hf 0 x y hax hxb hay hyb hxy
  have htri : realAbs (realSub (f y) (f x)) ≤ᵣ
      realAdd (realAbs (realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x))))
        (realAbs (realMul (f' x) (realSub y x))) := by
    have heq : realSub (f y) (f x) ≈ᵣ
        realAdd (realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x)))
          (realMul (f' x) (realSub y x)) :=
      fun j => ⟨0, fun n _ => by
        change ratAbs (((f y).seq n - (f x).seq n) -
          ((((f y).seq n - (f x).seq n) - (f' x).seq n * (y.seq n - x.seq n)) +
            (f' x).seq n * (y.seq n - x.seq n))) ≤ invSucc j
        rw [sub_add_cancel, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩
    exact realLe_trans (realLe_of_equiv (realAbs_congr heq)) (realAbs_add_le _ _)
  have hterm2 : realAbs (realMul (f' x) (realSub y x)) ≤ᵣ
      realMul (realOfNat M) (realAbs (realSub y x)) :=
    realLe_congr (realEquiv_symm (realAbs_mul _ _)) (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_right (realAbs_nonneg _) (hM x hax hxb))
  have h0 : realOfRat (invSucc 0) ≈ᵣ realOne := fun j => ⟨0, fun _ _ => by
    change ratAbs (invSucc 0 - 1) ≤ invSucc j
    rw [invSucc_eq_inv]; change ratAbs (inv (ratNatCast 1) - 1) ≤ invSucc j
    rw [_root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩
  have hterm1 : realAbs (realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x))) ≤ᵣ
      realMul realOne (realAbs (realSub y x)) :=
    realLe_congr (realEquiv_refl _) (realMul_congr h0 (realEquiv_refl _)) hd
  have hcomb : realAdd (realMul realOne (realAbs (realSub y x)))
      (realMul (realOfNat M) (realAbs (realSub y x))) ≈ᵣ
      realMul (realOfNat (M + 1)) (realAbs (realSub y x)) :=
    realEquiv_trans (realEquiv_symm (realRight_distrib _ _ _))
      (realMul_congr (fun j => ⟨0, fun _ _ => by
        change ratAbs ((1 + ratNatCast M) - ratNatCast (M + 1)) ≤ invSucc j
        rw [ratNatCast_succ, add_comm (1 : FieldLeanRat), sub_self, ratAbs_zero]
        exact invSucc_nonneg j⟩) (realEquiv_refl _))
  exact realLe_congr (realEquiv_refl _) hcomb (realLe_trans htri (realAdd_le_add hterm1 hterm2))

/-- **Product Rule** for `HasUniformDeriv` on `[a, b]`:
    `(f · g)' = f' · g + f · g'` given bounds `|f| ≤ Bf`, `|g| ≤ Bg`, `|f'| ≤ Mf`
    and uniform continuity modulus `ωgc` for `g`. -/
theorem hasUniformDeriv_mul {f f' g g' : CauchyReal → CauchyReal}
    {a b : CauchyReal} {ωf ωg ωgc : Nat → Nat} {Bf Bg Mf : Nat}
    (hBf : 0 < Bf) (hBg : 0 < Bg)
    (hf : HasUniformDeriv f f' a b ωf)
    (hg : HasUniformDeriv g g' a b ωg)
    (hgc : UniformlyContinuousOn g a b ωgc)
    (hfb : ∀ x, a ≤ᵣ x → x ≤ᵣ b → realAbs (f x) ≤ᵣ realOfNat Bf)
    (hgb : ∀ x, a ≤ᵣ x → x ≤ᵣ b → realAbs (g x) ≤ᵣ realOfNat Bg)
    (hf'b : ∀ x, a ≤ᵣ x → x ≤ᵣ b → realAbs (f' x) ≤ᵣ realOfNat Mf) :
    HasUniformDeriv
      (fun x => realMul (f x) (g x))
      (fun x => realAdd (realMul (f' x) (g x)) (realMul (f x) (g' x)))
      a b
      (fun k =>
        let k3 := 3 * k + 2
        natMax4
          (ωf 0)
          (ωf (Bg * (k3 + 1) - 1))
          (ωg (Bf * (k3 + 1) - 1))
          (ωgc ((Mf + 1) * (k3 + 1) - 1))) := by
  intro k x y hax hxb hay hyb hxy
  let k3 := 3 * k + 2
  let m1 := Bg * (k3 + 1) - 1
  let m2 := Bf * (k3 + 1) - 1
  let m3 := (Mf + 1) * (k3 + 1) - 1
  have hxy0 := realLe_trans hxy (realOfRat_invSucc_le (le_natMax4_1 _ _ _ _))
  have hxy1 := realLe_trans hxy (realOfRat_invSucc_le (le_natMax4_2 _ _ _ _))
  have hxy2 := realLe_trans hxy (realOfRat_invSucc_le (le_natMax4_3 _ _ _ _))
  have hxy3 := realLe_trans hxy (realOfRat_invSucc_le (le_natMax4_4 _ _ _ _))
  have h1 := hf m1 x y hax hxb hay hyb hxy1
  have h2 := hg m2 x y hax hxb hay hyb hxy2
  have h3 := hgc m3 x y hax hxb hay hyb hxy3
  have hlip := hasUniformDeriv_lipschitz_of_bound hf hf'b hax hxb hay hyb hxy0
  have hdecomp :
      realSub (realSub (realMul (f y) (g y)) (realMul (f x) (g x)))
        (realMul (realAdd (realMul (f' x) (g x)) (realMul (f x) (g' x))) (realSub y x)) ≈ᵣ
      realAdd
        (realAdd
          (realMul (g x) (realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x))))
          (realMul (f x) (realSub (realSub (g y) (g x)) (realMul (g' x) (realSub y x)))))
        (realMul (realSub (g y) (g x)) (realSub (f y) (f x))) := by
    intro j; refine ⟨0, fun n _ => ?_⟩
    change ratAbs ((((f y).seq n * (g y).seq n - (f x).seq n * (g x).seq n) -
        ((f' x).seq n * (g x).seq n + (f x).seq n * (g' x).seq n) * (y.seq n - x.seq n)) -
      (((g x).seq n * (((f y).seq n - (f x).seq n) - (f' x).seq n * (y.seq n - x.seq n)) +
        (f x).seq n * (((g y).seq n - (g x).seq n) - (g' x).seq n * (y.seq n - x.seq n))) +
        ((g y).seq n - (g x).seq n) * ((f y).seq n - (f x).seq n))) ≤ invSucc j
    rw [cc_prod_rule_ident, sub_self, ratAbs_zero]; exact invSucc_nonneg j
  have ht1 : realAbs (realMul (g x) (realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x)))) ≤ᵣ
      realMul (realOfRat (invSucc k3)) (realAbs (realSub y x)) := by
    have ha := realLe_trans (realLe_of_equiv (realAbs_mul _ _))
      (realMul_le_mul_of_nonneg (realAbs_nonneg _)
        (realMul_nonneg (realOfRat_invSucc_nonneg m1) (realAbs_nonneg _))
        (hgb x hax hxb) h1)
    exact realLe_congr (realEquiv_refl _)
      (realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
        (realMul_congr (realOfNat_mul_invSucc_cancel Bg hBg k3) (realEquiv_refl _))) ha
  have ht2 : realAbs (realMul (f x) (realSub (realSub (g y) (g x)) (realMul (g' x) (realSub y x)))) ≤ᵣ
      realMul (realOfRat (invSucc k3)) (realAbs (realSub y x)) := by
    have ha := realLe_trans (realLe_of_equiv (realAbs_mul _ _))
      (realMul_le_mul_of_nonneg (realAbs_nonneg _)
        (realMul_nonneg (realOfRat_invSucc_nonneg m2) (realAbs_nonneg _))
        (hfb x hax hxb) h2)
    exact realLe_congr (realEquiv_refl _)
      (realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
        (realMul_congr (realOfNat_mul_invSucc_cancel Bf hBf k3) (realEquiv_refl _))) ha
  have ht3 : realAbs (realMul (realSub (g y) (g x)) (realSub (f y) (f x))) ≤ᵣ
      realMul (realOfRat (invSucc k3)) (realAbs (realSub y x)) := by
    have ha := realLe_trans (realLe_of_equiv (realAbs_mul _ _))
      (realMul_le_mul_of_nonneg (realAbs_nonneg _)
        (realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg (Mf + 1)) (realAbs_nonneg _))
        h3 hlip)
    have hrearr :
        realMul (realOfRat (invSucc m3)) (realMul (realOfNat (Mf + 1)) (realAbs (realSub y x))) ≈ᵣ
        realMul (realMul (realOfNat (Mf + 1)) (realOfRat (invSucc m3))) (realAbs (realSub y x)) :=
      realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
        (realMul_congr (realMul_comm _ _) (realEquiv_refl _))
    exact realLe_congr (realEquiv_refl _)
      (realEquiv_trans hrearr
        (realMul_congr (realOfNat_mul_invSucc_cancel (Mf + 1) (Nat.succ_pos Mf) k3) (realEquiv_refl _))) ha
  have hsum := realLe_trans (realLe_of_equiv (realAbs_congr hdecomp))
    (realLe_trans (realAbs_add3_le _ _ _)
      (realAdd_le_add (realAdd_le_add ht1 ht2) ht3))
  have hcomb :
      realAdd (realAdd (realMul (realOfRat (invSucc k3)) (realAbs (realSub y x)))
        (realMul (realOfRat (invSucc k3)) (realAbs (realSub y x))))
        (realMul (realOfRat (invSucc k3)) (realAbs (realSub y x))) ≈ᵣ
      realMul (realOfRat (invSucc k)) (realAbs (realSub y x)) :=
    realEquiv_trans
      (realAdd_congr (realEquiv_symm (realRight_distrib _ _ _)) (realEquiv_refl _))
      (realEquiv_trans (realEquiv_symm (realRight_distrib _ _ _))
        (realMul_congr (realOfRat_invSucc_third_add k) (realEquiv_refl _)))
  exact realLe_congr (realEquiv_refl _) hcomb hsum

/-- **Chain Rule** for `HasUniformDeriv`:
    If `g` has uniform derivative `g'` on `[c, d]` (with `|g'| ≤ Mg`), `f` has uniform
    derivative `f'` on `[a, b]` (with `|f'| ≤ Mf`), and `f` maps `[a, b]` into `[c, d]`,
    then `(g ∘ f)' = (g' ∘ f) · f'` on `[a, b]`. -/
theorem hasUniformDeriv_comp {g g' f f' : CauchyReal → CauchyReal}
    {a b c d : CauchyReal} {ωg ωf : Nat → Nat} {Mg Mf : Nat}
    (hMg : 0 < Mg)
    (hg : HasUniformDeriv g g' c d ωg)
    (hf : HasUniformDeriv f f' a b ωf)
    (hmaps : ∀ x, a ≤ᵣ x → x ≤ᵣ b → c ≤ᵣ f x ∧ f x ≤ᵣ d)
    (hgb' : ∀ u, c ≤ᵣ u → u ≤ᵣ d → realAbs (g' u) ≤ᵣ realOfNat Mg)
    (hfb' : ∀ x, a ≤ᵣ x → x ≤ᵣ b → realAbs (f' x) ≤ᵣ realOfNat Mf) :
    HasUniformDeriv
      (fun x => g (f x))
      (fun x => realMul (g' (f x)) (f' x))
      a b
      (fun k =>
        let k2 := 2 * k + 1
        natMax3
          (ωf 0)
          (natMax (ωf (Mg * (k2 + 1) - 1)) 0)
          ((Mf + 1) * (ωg ((Mf + 1) * (k2 + 1) - 1) + 1) - 1)) := by
  intro k x y hax hxb hay hyb hxy
  let k2 := 2 * k + 1
  let mg := (Mf + 1) * (k2 + 1) - 1
  let mf := Mg * (k2 + 1) - 1
  have hxy0 := realLe_trans hxy (realOfRat_invSucc_le (le_natMax3_1 _ _ _))
  have hxyf := realLe_trans hxy (realOfRat_invSucc_le
    (Nat.le_trans (le_natMax_left _ _) (le_natMax3_2 _ _ _)))
  have hxyg := realLe_trans hxy (realOfRat_invSucc_le (le_natMax3_3 _ _ _))
  have hlip := hasUniformDeriv_lipschitz_of_bound hf hfb' hax hxb hay hyb hxy0
  have hfx_dy : realAbs (realSub (f y) (f x)) ≤ᵣ realOfRat (invSucc (ωg mg)) :=
    realLe_congr (realEquiv_refl _)
      (realOfNat_mul_invSucc_cancel (Mf + 1) (Nat.succ_pos Mf) (ωg mg))
      (realLe_trans hlip (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg (Mf + 1)) hxyg))
  have hfx_in := hmaps x hax hxb
  have hfy_in := hmaps y hay hyb
  have hgd := hg mg (f x) (f y) hfx_in.1 hfx_in.2 hfy_in.1 hfy_in.2 hfx_dy
  have hfd := hf mf x y hax hxb hay hyb hxyf
  have hdecomp :
      realSub (realSub (g (f y)) (g (f x))) (realMul (realMul (g' (f x)) (f' x)) (realSub y x)) ≈ᵣ
      realAdd
        (realSub (realSub (g (f y)) (g (f x))) (realMul (g' (f x)) (realSub (f y) (f x))))
        (realMul (g' (f x)) (realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x)))) := by
    intro j; refine ⟨0, fun n _ => ?_⟩
    change ratAbs ((((g (f y)).seq n - (g (f x)).seq n) -
        ((g' (f x)).seq n * (f' x).seq n) * (y.seq n - x.seq n)) -
      ((((g (f y)).seq n - (g (f x)).seq n) - (g' (f x)).seq n * ((f y).seq n - (f x).seq n)) +
        (g' (f x)).seq n * (((f y).seq n - (f x).seq n) - (f' x).seq n * (y.seq n - x.seq n)))) ≤ invSucc j
    have heq : (((g (f y)).seq n - (g (f x)).seq n) - (g' (f x)).seq n * ((f y).seq n - (f x).seq n)) +
        (g' (f x)).seq n * (((f y).seq n - (f x).seq n) - (f' x).seq n * (y.seq n - x.seq n)) =
        ((g (f y)).seq n - (g (f x)).seq n) - ((g' (f x)).seq n * (f' x).seq n) * (y.seq n - x.seq n) := by
      let A := (g (f y)).seq n - (g (f x)).seq n
      let B := (g' (f x)).seq n * ((f y).seq n - (f x).seq n)
      let C := (g' (f x)).seq n * ((f' x).seq n * (y.seq n - x.seq n))
      rw [cc_mul_sub_expand ((g' (f x)).seq n) ((f y).seq n - (f x).seq n), mul_assoc]
      change (A - B) + (B - C) = A - C
      exact _root_.AxiomaticCircuits.shared_503_ct_telescope A B C
    rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg j
  have ht1 : realAbs (realSub (realSub (g (f y)) (g (f x)))
      (realMul (g' (f x)) (realSub (f y) (f x)))) ≤ᵣ
      realMul (realOfRat (invSucc k2)) (realAbs (realSub y x)) := by
    have ha := realLe_trans hgd (realMul_le_mul_of_nonneg_left (realOfRat_invSucc_nonneg mg) hlip)
    have hrearr :
        realMul (realOfRat (invSucc mg)) (realMul (realOfNat (Mf + 1)) (realAbs (realSub y x))) ≈ᵣ
        realMul (realMul (realOfNat (Mf + 1)) (realOfRat (invSucc mg))) (realAbs (realSub y x)) :=
      realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
        (realMul_congr (realMul_comm _ _) (realEquiv_refl _))
    exact realLe_congr (realEquiv_refl _)
      (realEquiv_trans hrearr
        (realMul_congr (realOfNat_mul_invSucc_cancel (Mf + 1) (Nat.succ_pos Mf) k2) (realEquiv_refl _))) ha
  have ht2 : realAbs (realMul (g' (f x))
      (realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x)))) ≤ᵣ
      realMul (realOfRat (invSucc k2)) (realAbs (realSub y x)) := by
    have ha := realLe_trans (realLe_of_equiv (realAbs_mul _ _))
      (realMul_le_mul_of_nonneg (realAbs_nonneg _)
        (realMul_nonneg (realOfRat_invSucc_nonneg mf) (realAbs_nonneg _))
        (hgb' (f x) hfx_in.1 hfx_in.2) hfd)
    exact realLe_congr (realEquiv_refl _)
      (realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
        (realMul_congr (realOfNat_mul_invSucc_cancel Mg hMg k2) (realEquiv_refl _))) ha
  have hsum := realLe_trans (realLe_of_equiv (realAbs_congr hdecomp))
    (realLe_trans (realAbs_add_le _ _) (realAdd_le_add ht1 ht2))
  have hcomb : realAdd (realMul (realOfRat (invSucc k2)) (realAbs (realSub y x)))
      (realMul (realOfRat (invSucc k2)) (realAbs (realSub y x))) ≈ᵣ
      realMul (realOfRat (invSucc k)) (realAbs (realSub y x)) :=
    realEquiv_trans (realEquiv_symm (realRight_distrib _ _ _))
      (realMul_congr (realOfRat_invSucc_half_add k) (realEquiv_refl _))
  exact realLe_congr (realEquiv_refl _) hcomb hsum

/-! ## Section 3b: Constructive Riemann Integral & Fundamental Theorem of Calculus (`ftc_constructive`) -/

/-- `i`-th uniform-partition grid point `a + i · stepSize a b N`. -/
def gridPoint (a b : CauchyReal) (N i : Nat) : CauchyReal :=
  realAdd a (realMul (realOfNat i) (stepSize a b N))

theorem gridPoint_zero (a b : CauchyReal) (N : Nat) :
    gridPoint a b N 0 ≈ᵣ a :=
  realEquiv_trans (realAdd_congr (realEquiv_refl a) (realMul_zero_left _)) (realAdd_zero a)

theorem gridPoint_end (a b : CauchyReal) (N : Nat) :
    gridPoint a b N (N + 1) ≈ᵣ b := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  change ratAbs ((a.seq n + ratNatCast (N + 1) * ((b.seq n - a.seq n) * invSucc N)) - b.seq n) ≤ invSucc k
  have heq : ratNatCast (N + 1) * ((b.seq n - a.seq n) * invSucc N) = b.seq n - a.seq n := by
    rw [mul_comm (b.seq n - a.seq n) (invSucc N), ← mul_assoc,
        invSucc_eq_inv, mul_inv_cancel (ratNatCast_ne_zero N), one_mul]
  rw [heq, add_comm (a.seq n), sub_add_cancel, sub_self, ratAbs_zero]; exact invSucc_nonneg k

theorem gridPoint_diff (a b : CauchyReal) (N i : Nat) :
    realSub (gridPoint a b N (i + 1)) (gridPoint a b N i) ≈ᵣ stepSize a b N := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  change ratAbs (((a.seq n + ratNatCast (i + 1) * (stepSize a b N).seq n) -
    (a.seq n + ratNatCast i * (stepSize a b N).seq n)) - (stepSize a b N).seq n) ≤ invSucc k
  have heq : (a.seq n + ratNatCast (i + 1) * (stepSize a b N).seq n) -
      (a.seq n + ratNatCast i * (stepSize a b N).seq n) = (stepSize a b N).seq n := by
    rw [ratNatCast_succ, add_mul, one_mul]
    rw [sub_eq_add_neg (a.seq n + _), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev,
        add_add_add_comm (a.seq n), add_neg_cancel, zero_add,
        add_comm (ratNatCast i * _), add_assoc, add_neg_cancel, add_zero]
  rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg k

theorem stepSize_nonneg {a b : CauchyReal} (hab : a ≤ᵣ b) (N : Nat) :
    realZero ≤ᵣ stepSize a b N :=
  realMul_nonneg (realSub_nonneg_of_realLe hab) (realOfRat_invSucc_nonneg N)

theorem gridPoint_in_interval {a b : CauchyReal} (hab : a ≤ᵣ b) (N i : Nat) (hi : i ≤ N + 1) :
    a ≤ᵣ gridPoint a b N i ∧ gridPoint a b N i ≤ᵣ b := by
  constructor
  · have hnn := realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg i) (stepSize_nonneg hab N)
    exact realLe_congr (realAdd_zero a) (realEquiv_refl _) (realAdd_le_add (realLe_refl a) hnn)
  · have hdiff : i ≤ N + 1 := hi
    have hmono : realOfNat i ≤ᵣ realOfNat (N + 1) := fun j => ⟨0, fun _ _ =>
      _root_.AxiomaticCircuits.m178_rat_le_trans (ratNatCast_le_mono hdiff) (by
        have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (ratNatCast (N + 1)); rwa [add_zero] at hh)⟩
    have hmul := realMul_le_mul_of_nonneg_right (stepSize_nonneg hab N) hmono
    exact realLe_congr (realEquiv_refl _) (gridPoint_end a b N)
      (realAdd_le_add (realLe_refl a) hmul)

theorem realSum_append (g : Nat → CauchyReal) (m : Nat) :
    ∀ n, realSum g (m + n) ≈ᵣ realAdd (realSum g m) (realSum (fun i => g (m + i)) n)
  | 0 => by
    rw [Nat.add_zero, realSum_zero]
    exact realEquiv_symm (realAdd_zero (realSum g m))
  | n + 1 => by
    have ih := realSum_append g m n
    rw [← Nat.add_assoc, realSum_succ, realSum_succ]
    exact realEquiv_trans (realAdd_congr ih (realEquiv_refl _)) (realAdd_assoc _ _ _)

theorem realSum_blocks (g : Nat → CauchyReal) (K : Nat) :
    ∀ m, realSum g (m * K) ≈ᵣ realSum (fun i => realSum (fun j => g (i * K + j)) K) m
  | 0 => by rw [Nat.zero_mul]; exact realEquiv_refl realZero
  | m + 1 => by
    have ih := realSum_blocks g K m
    rw [Nat.succ_mul, realSum_succ]
    exact realEquiv_trans (realSum_append g (m * K) K) (realAdd_congr ih (realEquiv_refl _))

theorem realSum_sub (g₁ g₂ : Nat → CauchyReal) :
    ∀ n, realSum (fun i => realSub (g₁ i) (g₂ i)) n ≈ᵣ realSub (realSum g₁ n) (realSum g₂ n)
  | 0 => realEquiv_symm (_root_.AxiomaticCircuits.realSub_self realZero)
  | n + 1 => by
    have ih := realSum_sub g₁ g₂ n
    refine realEquiv_trans (realAdd_congr ih (realEquiv_refl _)) ?_
    intro k; refine ⟨0, fun m _ => ?_⟩
    change ratAbs ((((realSum g₁ n).seq m - (realSum g₂ n).seq m) + ((g₁ n).seq m - (g₂ n).seq m)) -
      (((realSum g₁ n).seq m + (g₁ n).seq m) - ((realSum g₂ n).seq m + (g₂ n).seq m))) ≤ invSucc k
    have heq : ((realSum g₁ n).seq m - (realSum g₂ n).seq m) + ((g₁ n).seq m - (g₂ n).seq m) =
        ((realSum g₁ n).seq m + (g₁ n).seq m) - ((realSum g₂ n).seq m + (g₂ n).seq m) := by
      rw [sub_eq_add_neg ((realSum g₁ n).seq m), sub_eq_add_neg ((g₁ n).seq m),
          sub_eq_add_neg ((realSum g₁ n).seq m + _), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, add_add_add_comm]
    rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg k

theorem realAbs_of_nonneg {x : CauchyReal} (hx : realZero ≤ᵣ x) : realAbs x ≈ᵣ x := by
  intro k
  obtain ⟨P, hP⟩ := hx (2 * k + 1)
  refine ⟨P, fun n hn => ?_⟩
  have hn' := hP n hn
  change (0 : FieldLeanRat) ≤ x.seq n + invSucc (2 * k + 1) at hn'
  change ratAbs (ratAbs (x.seq n) - x.seq n) ≤ invSucc k
  cases instDecidableLtFieldLeanRat (x.seq n) 0 with
  | isFalse hge =>
    have hnn : (0 : FieldLeanRat) ≤ x.seq n := by
      cases OrderedField.lt_trichotomy (x.seq n) 0 with
      | inl hlt => exact absurd hlt hge
      | inr h =>
        cases h with
        | inl heq => exact (le_iff_lt_or_eq 0 (x.seq n)).mpr (Or.inr heq.symm)
        | inr hgt => exact (le_iff_lt_or_eq 0 (x.seq n)).mpr (Or.inl hgt)
    rw [ratAbs_of_nonneg hnn, sub_self, ratAbs_zero]; exact invSucc_nonneg k
  | isTrue hlt =>
    rw [ratAbs_of_neg hlt]
    have hneg_le : -x.seq n ≤ invSucc (2 * k + 1) := by
      have h1 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left hn' (-x.seq n)
      rw [add_zero, ← add_assoc, neg_add_cancel, zero_add] at h1
      exact h1
    have hpos : (0 : FieldLeanRat) ≤ -x.seq n + -x.seq n := by
      have hnp : (0 : FieldLeanRat) ≤ -x.seq n := by
        have := _root_.AxiomaticCircuits.m178_rat_add_le_add_left ((le_iff_lt_or_eq _ _).mpr (Or.inl hlt)) (-x.seq n)
        rw [neg_add_cancel, add_zero] at this; exact this
      have := _root_.AxiomaticCircuits.m178_rat_add_le_add hnp hnp; rwa [add_zero] at this
    rw [sub_eq_add_neg (-x.seq n) (x.seq n), ratAbs_of_nonneg hpos]
    calc -x.seq n + -x.seq n
      _ ≤ invSucc (2 * k + 1) + invSucc (2 * k + 1) := _root_.AxiomaticCircuits.m178_rat_add_le_add hneg_le hneg_le
      _ = invSucc k := invSucc_add_invSucc_eq k

theorem realSum_le_sum_lt {g₁ g₂ : Nat → CauchyReal} :
    ∀ n, (∀ i, i < n → g₁ i ≤ᵣ g₂ i) → realSum g₁ n ≤ᵣ realSum g₂ n
  | 0, _ => realLe_refl realZero
  | n + 1, h =>
    realAdd_le_add
      (realSum_le_sum_lt n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

theorem realSum_abs_le_const {g : Nat → CauchyReal} {c : CauchyReal} :
    ∀ n, (∀ i, i < n → realAbs (g i) ≤ᵣ c) →
      realAbs (realSum g n) ≤ᵣ realMul (realOfNat n) c
  | n, h =>
    realLe_congr (realEquiv_refl _) (realSum_const c n)
      (realLe_trans (realSum_abs_le g n) (realSum_le_sum_lt n h))

private theorem stepSize_cancel_mul_aux (a b : CauchyReal) (N K M : Nat)
    (hM1 : M + 1 = (N + 1) * (K + 1)) :
    realMul (realOfNat (K + 1)) (stepSize a b M) ≈ᵣ stepSize a b N := by
  intro j; refine ⟨0, fun n _ => ?_⟩
  change ratAbs (ratNatCast (K + 1) * ((b.seq n - a.seq n) * invSucc M) -
    (b.seq n - a.seq n) * invSucc N) ≤ invSucc j
  have heq : ratNatCast (K + 1) * ((b.seq n - a.seq n) * invSucc M) =
      (b.seq n - a.seq n) * invSucc N := by
    rw [invSucc_eq_inv, invSucc_eq_inv, hM1, ratNatCast_mul,
        mul_comm (b.seq n - a.seq n), ← mul_assoc,
        mul_comm (ratNatCast (N + 1)) (ratNatCast (K + 1)),
        cc_mul_inv_cancel_left (ratNatCast_ne_zero K) (ratNatCast_ne_zero N), mul_comm]
  rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg j

private theorem riemannSum_refine_bound_aux {f : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ω : Nat → Nat} (hab : a ≤ᵣ b) (hf : UniformlyContinuousOn f a b ω)
    (N K M k : Nat) (hM1 : M + 1 = (N + 1) * (K + 1))
    (hstep : stepSize a b N ≤ᵣ realOfRat (invSucc (ω k))) :
    realAbs (realSub (riemannSum f a b M) (riemannSum f a b N)) ≤ᵣ
      realMul (realOfRat (invSucc k)) (realSub b a) := by
  have hstep_rel : realMul (realOfNat (K + 1)) (stepSize a b M) ≈ᵣ stepSize a b N :=
    stepSize_cancel_mul_aux a b N K M hM1
  have hsr_eq : ∀ n : Nat, ratNatCast (K + 1) * (stepSize a b M).seq n = (stepSize a b N).seq n := by
    intro n
    change ratNatCast (K + 1) * ((b.seq n - a.seq n) * invSucc M) = (b.seq n - a.seq n) * invSucc N
    rw [invSucc_eq_inv, invSucc_eq_inv, hM1, ratNatCast_mul,
        mul_comm (b.seq n - a.seq n), ← mul_assoc,
        mul_comm (ratNatCast (N + 1)) (ratNatCast (K + 1)),
        cc_mul_inv_cancel_left (ratNatCast_ne_zero K) (ratNatCast_ne_zero N), mul_comm]
  have hgrid_eq : ∀ i j : Nat,
      gridPoint a b M (i * (K + 1) + j) ≈ᵣ
      realAdd (gridPoint a b N i) (realMul (realOfNat j) (stepSize a b M)) := by
    intro i j
    unfold gridPoint
    have hmul : realMul (realOfNat (i * (K + 1) + j)) (stepSize a b M) ≈ᵣ
        realAdd (realMul (realOfNat i) (stepSize a b N)) (realMul (realOfNat j) (stepSize a b M)) := by
      intro q; refine ⟨0, fun n _ => ?_⟩
      change ratAbs ((ratNatCast (i * (K + 1) + j) * (stepSize a b M).seq n) -
        (ratNatCast i * (stepSize a b N).seq n + ratNatCast j * (stepSize a b M).seq n)) ≤ invSucc q
      rw [ratNatCast_add, add_mul, ratNatCast_mul, mul_assoc, hsr_eq n, sub_self, ratAbs_zero]
      exact invSucc_nonneg q
    exact realEquiv_trans (realAdd_congr (realEquiv_refl a) hmul) (realEquiv_symm (realAdd_assoc _ _ _))
  let S_M : CauchyReal :=
    realSum (fun i => realSum (fun j => f (gridPoint a b M (i * (K + 1) + j))) (K + 1)) (N + 1)
  let S_N : CauchyReal :=
    realSum (fun i => realSum (fun _ => f (gridPoint a b N i)) (K + 1)) (N + 1)
  let S_diff : CauchyReal :=
    realSum (fun i => realSum (fun j =>
      realSub (f (gridPoint a b M (i * (K + 1) + j))) (f (gridPoint a b N i))) (K + 1)) (N + 1)
  have hrhs_eq : riemannSum f a b N ≈ᵣ realMul S_N (stepSize a b M) := by
    unfold riemannSum
    have hinner : ∀ i, realSum (fun _ => f (gridPoint a b N i)) (K + 1) ≈ᵣ
        realMul (realOfNat (K + 1)) (f (gridPoint a b N i)) := fun i => realSum_const _ (K + 1)
    refine realEquiv_symm ?_
    refine realEquiv_trans (realMul_congr (realSum_congr hinner (N + 1)) (realEquiv_refl _)) ?_
    refine realEquiv_trans (realMul_congr (realSum_mul_left (realOfNat (K + 1)) _ (N + 1)) (realEquiv_refl _)) ?_
    intro q; refine ⟨0, fun n _ => ?_⟩
    change ratAbs (((ratNatCast (K + 1) * (realSum (fun i => f (gridPoint a b N i)) (N + 1)).seq n) *
        (stepSize a b M).seq n) -
      ((realSum (fun i => f (gridPoint a b N i)) (N + 1)).seq n * (stepSize a b N).seq n)) ≤ invSucc q
    have heq : (ratNatCast (K + 1) * (realSum (fun i => f (gridPoint a b N i)) (N + 1)).seq n) *
        (stepSize a b M).seq n =
        (realSum (fun i => f (gridPoint a b N i)) (N + 1)).seq n * (stepSize a b N).seq n := by
      rw [mul_comm (ratNatCast (K + 1)), mul_assoc, hsr_eq n]
    rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg q
  have hMblocks : riemannSum f a b M ≈ᵣ realMul S_M (stepSize a b M) := by
    unfold riemannSum
    have hb := realSum_blocks (fun t => f (gridPoint a b M t)) (K + 1) (N + 1)
    rw [← hM1] at hb
    exact realMul_congr hb (realEquiv_refl _)
  have hsum_sub : S_diff ≈ᵣ realSub S_M S_N :=
    realEquiv_trans
      (realSum_congr (fun i => realSum_sub _ _ (K + 1)) (N + 1))
      (realSum_sub _ _ (N + 1))
  have hdist_mul : realSub (realMul S_M (stepSize a b M)) (realMul S_N (stepSize a b M)) ≈ᵣ
      realMul (realSub S_M S_N) (stepSize a b M) :=
    fun q => ⟨0, fun n _ => by
      change ratAbs ((S_M.seq n * (stepSize a b M).seq n - S_N.seq n * (stepSize a b M).seq n) -
        (S_M.seq n - S_N.seq n) * (stepSize a b M).seq n) ≤ invSucc q
      rw [cc_sub_mul_expand, sub_self, ratAbs_zero]; exact invSucc_nonneg q⟩
  have hdiff_eq : realSub (riemannSum f a b M) (riemannSum f a b N) ≈ᵣ
      realMul S_diff (stepSize a b M) :=
    realEquiv_trans (realSub_congr hMblocks hrhs_eq)
      (realEquiv_trans hdist_mul (realMul_congr (realEquiv_symm hsum_sub) (realEquiv_refl _)))
  have hterm_le : ∀ i j : Nat, i < N + 1 → j < K + 1 →
      realAbs (realSub (f (gridPoint a b M (i * (K + 1) + j))) (f (gridPoint a b N i))) ≤ᵣ
        realOfRat (invSucc k) := by
    intro i j hi hj
    have hxi := gridPoint_in_interval hab N i (Nat.le_of_lt hi)
    have hidx : i * (K + 1) + j ≤ M + 1 := by
      rw [hM1]
      have h1 : i * (K + 1) + j ≤ i * (K + 1) + (K + 1) :=
        Nat.add_le_add_left (Nat.le_of_lt hj) _
      have h2 : i * (K + 1) + (K + 1) = (i + 1) * (K + 1) := (Nat.succ_mul i (K + 1)).symm
      rw [h2] at h1
      exact Nat.le_trans h1 (Nat.mul_le_mul_right (K + 1) (Nat.succ_le_of_lt hi))
    have hy := gridPoint_in_interval hab M (i * (K + 1) + j) hidx
    have hd_eq : realSub (gridPoint a b M (i * (K + 1) + j)) (gridPoint a b N i) ≈ᵣ
        realMul (realOfNat j) (stepSize a b M) :=
      realEquiv_trans (realSub_congr (hgrid_eq i j) (realEquiv_refl _))
        (fun q => ⟨0, fun n _ => by
          change ratAbs ((((gridPoint a b N i).seq n + (realMul (realOfNat j) (stepSize a b M)).seq n) -
            (gridPoint a b N i).seq n) - (realMul (realOfNat j) (stepSize a b M)).seq n) ≤ invSucc q
          rw [add_comm ((gridPoint a b N i).seq n), sub_eq_add_neg ((realMul (realOfNat j) (stepSize a b M)).seq n + _), add_assoc, add_neg_cancel, add_zero, sub_self, ratAbs_zero]
          exact invSucc_nonneg q⟩)
    have habs_nn := realAbs_of_nonneg (realMul_nonneg (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg j) (stepSize_nonneg hab M))
    have hmono_j : realOfNat j ≤ᵣ realOfNat (K + 1) := fun q => ⟨0, fun _ _ =>
      _root_.AxiomaticCircuits.m178_rat_le_trans (ratNatCast_le_mono (Nat.le_of_lt hj)) (by
        have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg q) (ratNatCast (K + 1)); rwa [add_zero] at hh)⟩
    have hdist : realAbs (realSub (gridPoint a b M (i * (K + 1) + j)) (gridPoint a b N i)) ≤ᵣ
        realOfRat (invSucc (ω k)) :=
      realLe_trans
        (realLe_of_equiv (realEquiv_trans (realAbs_congr hd_eq) habs_nn))
        (realLe_trans
          (realLe_congr (realEquiv_refl _) hstep_rel
            (realMul_le_mul_of_nonneg_right (stepSize_nonneg hab M) hmono_j))
          hstep)
    exact hf k _ _ hxi.1 hxi.2 hy.1 hy.2 hdist
  have hsum_bound : realAbs S_diff ≤ᵣ realMul (realOfNat (M + 1)) (realOfRat (invSucc k)) := by
    have houter : ∀ i, i < N + 1 →
        realAbs (realSum (fun j =>
          realSub (f (gridPoint a b M (i * (K + 1) + j))) (f (gridPoint a b N i))) (K + 1)) ≤ᵣ
        realMul (realOfNat (K + 1)) (realOfRat (invSucc k)) :=
      fun i hi => realSum_abs_le_const (K + 1) (fun j hj => hterm_le i j hi hj)
    have h1 := realSum_abs_le_const (N + 1) houter
    refine realLe_congr (realEquiv_refl _) ?_ h1
    intro q; refine ⟨0, fun _ _ => ?_⟩
    change ratAbs ((ratNatCast (N + 1) * (ratNatCast (K + 1) * invSucc k)) -
      (ratNatCast (M + 1) * invSucc k)) ≤ invSucc q
    rw [hM1, ratNatCast_mul, mul_assoc, sub_self, ratAbs_zero]; exact invSucc_nonneg q
  have hcollapse : realMul (realMul (realOfNat (M + 1)) (realOfRat (invSucc k))) (stepSize a b M) ≈ᵣ
      realMul (realOfRat (invSucc k)) (realSub b a) := by
    intro q; refine ⟨0, fun n _ => ?_⟩
    change ratAbs (((ratNatCast (M + 1) * invSucc k) * ((b.seq n - a.seq n) * invSucc M)) -
      (invSucc k * (b.seq n - a.seq n))) ≤ invSucc q
    have heq : (ratNatCast (M + 1) * invSucc k) * ((b.seq n - a.seq n) * invSucc M) =
        invSucc k * (b.seq n - a.seq n) := by
      calc (ratNatCast (M + 1) * invSucc k) * ((b.seq n - a.seq n) * invSucc M)
        _ = (ratNatCast (M + 1) * invSucc M) * (invSucc k * (b.seq n - a.seq n)) := by
            rw [mul_comm (b.seq n - a.seq n) (invSucc M),
                mul_assoc (ratNatCast (M + 1)) (invSucc k),
                ← mul_assoc (invSucc k) (invSucc M),
                mul_comm (invSucc k) (invSucc M),
                mul_assoc (invSucc M) (invSucc k),
                ← mul_assoc (ratNatCast (M + 1)) (invSucc M)]
        _ = 1 * (invSucc k * (b.seq n - a.seq n)) := by
            rw [invSucc_eq_inv, mul_inv_cancel (ratNatCast_ne_zero M)]
        _ = invSucc k * (b.seq n - a.seq n) := one_mul _
    rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg q
  have h1 : realAbs (realSub (riemannSum f a b M) (riemannSum f a b N)) ≈ᵣ
      realMul (realAbs S_diff) (stepSize a b M) :=
    realEquiv_trans (realAbs_congr hdiff_eq)
      (realEquiv_trans (realAbs_mul S_diff (stepSize a b M))
        (realMul_congr (realEquiv_refl _) (realAbs_of_nonneg (stepSize_nonneg hab M))))
  have h2 : realMul (realAbs S_diff) (stepSize a b M) ≤ᵣ
      realMul (realMul (realOfNat (M + 1)) (realOfRat (invSucc k))) (stepSize a b M) :=
    realMul_le_mul_of_nonneg_right (stepSize_nonneg hab M) hsum_bound
  exact realLe_congr (realEquiv_symm h1) hcollapse h2

/-- Key refinement bound: subdividing each of the `N + 1` subintervals into `K + 1` pieces
    changes the Riemann sum by at most `((b - a) / (k + 1))` whenever `stepSize a b N ≤ 1/(ω k + 1)`. -/
theorem riemannSum_refine_bound {f : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ω : Nat → Nat} (hab : a ≤ᵣ b) (hf : UniformlyContinuousOn f a b ω)
    (N K k : Nat) (hstep : stepSize a b N ≤ᵣ realOfRat (invSucc (ω k))) :
    realAbs (realSub (riemannSum f a b ((N + 1) * (K + 1) - 1)) (riemannSum f a b N)) ≤ᵣ
      realMul (realOfRat (invSucc k)) (realSub b a) :=
  riemannSum_refine_bound_aux hab hf N K ((N + 1) * (K + 1) - 1) k
    (_root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos K))) hstep

/-- Computable mesh-size modulus ensuring `stepSize a b N ≤ 1/(ω k + 1)` whenever `N ≥ integralModulus`. -/
def integralModulus (a b : CauchyReal) (ω : Nat → Nat) (k : Nat) : Nat :=
  realBound (realSub b a) * (ω k + 1) - 1

theorem stepSize_le_of_ge_integralModulus {a b : CauchyReal} {ω : Nat → Nat} {k N : Nat}
    (hN : integralModulus a b ω k ≤ N) :
    stepSize a b N ≤ᵣ realOfRat (invSucc (ω k)) := by
  let B := realBound (realSub b a)
  have hBpos : 0 < B := realBound_pos (realSub b a)
  have hba : realSub b a ≤ᵣ realOfNat B := fun j => ⟨(realSub b a).mod 0, fun n hn =>
    _root_.AxiomaticCircuits.m178_rat_le_trans (le_ratAbs_self _) (_root_.AxiomaticCircuits.m178_rat_le_trans (realBound_spec (realSub b a) n hn) (by
      have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (ratNatCast B); rwa [add_zero] at hh))⟩
  have hinv : realOfRat (invSucc N) ≤ᵣ realOfRat (invSucc (integralModulus a b ω k)) :=
    realOfRat_invSucc_le hN
  have hmul := realMul_le_mul_of_nonneg_right (realOfRat_invSucc_nonneg N) hba
  have hmul2 := realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg B) hinv
  have hcancel := realOfNat_mul_invSucc_cancel B hBpos (ω k)
  exact realLe_trans (realLe_trans hmul hmul2) (realLe_of_equiv hcancel)

/-- **Cauchy Convergence of Riemann Sums** for any `UniformlyContinuousOn` function on `[a, b]`. -/
theorem riemannSum_cauchy {f : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ω : Nat → Nat} (hab : a ≤ᵣ b) (hf : UniformlyContinuousOn f a b ω) :
    RealCauchySeq (riemannSum f a b)
      (fun k => integralModulus a b ω (realBound (realSub b a) * (2 * k + 2) - 1)) := by
  intro k m n hm hn
  let B := realBound (realSub b a)
  have hBpos : 0 < B := realBound_pos (realSub b a)
  let k' := B * (2 * k + 2) - 1
  have hm_step := stepSize_le_of_ge_integralModulus hm
  have hn_step := stepSize_le_of_ge_integralModulus hn
  have hr1 := riemannSum_refine_bound hab hf m n k' hm_step
  have hr2 := riemannSum_refine_bound hab hf n m k' hn_step
  have hcomm : (n + 1) * (m + 1) - 1 = (m + 1) * (n + 1) - 1 := by
    rw [Nat.mul_comm (n + 1) (m + 1)]
  rw [hcomm] at hr2
  have htri := realAbs_sub_le (riemannSum f a b m) (riemannSum f a b ((m + 1) * (n + 1) - 1)) (riemannSum f a b n)
  have hr1' := realLe_congr (realAbs_sub_comm _ _) (realEquiv_refl _) hr1
  have hsum := realLe_trans htri (realAdd_le_add hr1' hr2)
  have hba : realSub b a ≤ᵣ realOfNat B := fun j => ⟨(realSub b a).mod 0, fun r hr =>
    _root_.AxiomaticCircuits.m178_rat_le_trans (le_ratAbs_self _) (_root_.AxiomaticCircuits.m178_rat_le_trans (realBound_spec (realSub b a) r hr) (by
      have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (ratNatCast B); rwa [add_zero] at hh))⟩
  have hbound1 := realLe_trans (realMul_le_mul_of_nonneg_left (realOfRat_invSucc_nonneg k') hba)
    (realLe_of_equiv (realEquiv_trans (realMul_comm _ _) (realOfNat_mul_invSucc_cancel B hBpos (2 * k + 1))))
  have h2 := realLe_trans hsum (realAdd_le_add hbound1 hbound1)
  have habs_le : realAbs (realSub (riemannSum f a b m) (riemannSum f a b n)) ≤ᵣ realOfRat (invSucc k) :=
    realLe_congr (realEquiv_refl _) (realOfRat_invSucc_half_add k) h2
  constructor
  · intro q; obtain ⟨P, hP⟩ := habs_le q
    exact ⟨P, fun r hr => _root_.AxiomaticCircuits.m178_rat_le_trans (le_ratAbs_self _) (hP r hr)⟩
  · intro q; obtain ⟨P, hP⟩ := habs_le q
    refine ⟨P, fun r hr => ?_⟩
    have h : ratAbs ((riemannSum f a b m).seq r - (riemannSum f a b n).seq r) ≤
        (realOfRat (invSucc k)).seq r + invSucc q := hP r hr
    rw [ratAbs_sub_comm] at h
    exact _root_.AxiomaticCircuits.m178_rat_le_trans (le_ratAbs_self _) h

/-- **Constructive Definite Riemann Integral** `∫_a^b f(t) dt` for `UniformlyContinuousOn f a b ω`. -/
def constructiveIntegral (f : CauchyReal → CauchyReal) (a b : CauchyReal)
    {ω : Nat → Nat} (hab : a ≤ᵣ b) (hf : UniformlyContinuousOn f a b ω) : CauchyReal :=
  realLim (riemannSum f a b)
    (fun k => integralModulus a b ω (realBound (realSub b a) * (2 * k + 2) - 1))
    (riemannSum_cauchy hab hf)

theorem constructiveIntegral_tendsto {f : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ω : Nat → Nat} (hab : a ≤ᵣ b) (hf : UniformlyContinuousOn f a b ω)
    (k N : Nat) (hN : natMax (integralModulus a b ω (realBound (realSub b a) * (2 * (4 * k + 3) + 2) - 1)) (4 * k + 3) ≤ N) :
    realAbs (realSub (riemannSum f a b N) (constructiveIntegral f a b hab hf)) ≤ᵣ
      realOfRat (invSucc k) := by
  have ⟨h1, h2⟩ := realLim_tendsto (riemannSum f a b) _ (riemannSum_cauchy hab hf) k N hN
  intro j
  obtain ⟨N1, hN1⟩ := h1 j
  obtain ⟨N2, hN2⟩ := h2 j
  refine ⟨natMax N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (le_natMax_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (le_natMax_right _ _) hn)
  apply ratAbs_le_iff.mpr
  constructor
  · have hsub_eq : ((constructiveIntegral f a b hab hf).seq n - (riemannSum f a b N).seq n) =
        -((riemannSum f a b N).seq n - (constructiveIntegral f a b hab hf).seq n) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, add_comm]
    have hb' : ((constructiveIntegral f a b hab hf).seq n - (riemannSum f a b N).seq n) ≤
        (realOfRat (invSucc k)).seq n + invSucc j := hb
    have hc1 := cc_add_le_add_right hb' ((riemannSum f a b N).seq n - (constructiveIntegral f a b hab hf).seq n)
    have hl : ((constructiveIntegral f a b hab hf).seq n - (riemannSum f a b N).seq n) +
        ((riemannSum f a b N).seq n - (constructiveIntegral f a b hab hf).seq n) = 0 := by
      rw [hsub_eq, neg_add_cancel]
    rw [hl] at hc1
    have hc2 := cc_add_le_add_right hc1 (-(invSucc k + invSucc j))
    change 0 + -(invSucc k + invSucc j) ≤
      ((invSucc k + invSucc j) + ((riemannSum f a b N).seq n - (constructiveIntegral f a b hab hf).seq n)) + -(invSucc k + invSucc j) at hc2
    rw [zero_add, add_comm (invSucc k + invSucc j), add_assoc, add_neg_cancel, add_zero] at hc2
    exact hc2
  · exact ha

theorem constructiveIntegral_const (c a b : CauchyReal) (hab : a ≤ᵣ b) :
    constructiveIntegral (fun _ => c) a b hab (const_uniformlyContinuousOn c a b) ≈ᵣ
      realMul c (realSub b a) :=
  realEquiv_of_tendsto (s := riemannSum (fun _ => c) a b)
    (fun k => ⟨_, fun N hN => constructiveIntegral_tendsto hab _ k N hN⟩)
    (fun k => ⟨0, fun N _ =>
      realLe_trans (realLe_of_equiv (realEquiv_trans
        (realAbs_congr (realEquiv_trans (realSub_congr (riemannSum_const c a b N) (realEquiv_refl _))
          (_root_.AxiomaticCircuits.realSub_self _))) realAbs_zero))
        (realOfRat_invSucc_nonneg k)⟩)

theorem constructiveIntegral_congr {f g : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ωf ωg : Nat → Nat} (hab : a ≤ᵣ b)
    (hf : UniformlyContinuousOn f a b ωf) (hg : UniformlyContinuousOn g a b ωg)
    (hfg : ∀ x, a ≤ᵣ x → x ≤ᵣ b → f x ≈ᵣ g x) :
    constructiveIntegral f a b hab hf ≈ᵣ constructiveIntegral g a b hab hg :=
  realEquiv_of_tendsto (s := riemannSum f a b)
    (fun k => ⟨_, fun N hN => constructiveIntegral_tendsto hab hf k N hN⟩)
    (fun k => ⟨_, fun N hN => by
      have hsum_eq : riemannSum f a b N ≈ᵣ riemannSum g a b N := by
        unfold riemannSum
        refine realMul_congr ?_ (realEquiv_refl _)
        have hpt : ∀ i, i < N + 1 → f (gridPoint a b N i) ≈ᵣ g (gridPoint a b N i) :=
          fun i hi => hfg _ (gridPoint_in_interval hab N i (Nat.le_of_lt hi)).1
            (gridPoint_in_interval hab N i (Nat.le_of_lt hi)).2
        have hsum_lt : ∀ m, (∀ i, i < m → f (gridPoint a b N i) ≈ᵣ g (gridPoint a b N i)) →
            realSum (fun i => f (gridPoint a b N i)) m ≈ᵣ
            realSum (fun i => g (gridPoint a b N i)) m :=
          fun m => Nat.rec (fun _ => realEquiv_refl realZero)
            (fun r ih hr => realAdd_congr (ih (fun i hi => hr i (Nat.lt_succ_of_lt hi)))
              (hr r (Nat.lt_succ_self r))) m
        exact hsum_lt (N + 1) hpt
      exact realLe_congr (realEquiv_symm (realAbs_congr (realSub_congr hsum_eq (realEquiv_refl _))))
        (realEquiv_refl _) (constructiveIntegral_tendsto hab hg k N hN)⟩)

theorem realEquiv_of_realAbs_le_zero {x : CauchyReal} (h : realAbs x ≤ᵣ realZero) :
    x ≈ᵣ realZero := fun k => by
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  change ratAbs (x.seq n) ≤ 0 + invSucc k at h1
  rw [zero_add] at h1
  change ratAbs (x.seq n - 0) ≤ invSucc k
  rwa [sub_zero]

theorem hasUniformDeriv_eval_congr {f f' : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ωd : Nat → Nat} (hd : HasUniformDeriv f f' a b ωd)
    {x y : CauchyReal} (hax : a ≤ᵣ x) (hxb : x ≤ᵣ b) (hay : a ≤ᵣ y) (hyb : y ≤ᵣ b)
    (hxy : x ≈ᵣ y) : f x ≈ᵣ f y := by
  have hsub0 : realSub y x ≈ᵣ realZero :=
    realEquiv_trans (realSub_congr (realEquiv_symm hxy) (realEquiv_refl x)) (_root_.AxiomaticCircuits.realSub_self x)
  have habs0 : realAbs (realSub y x) ≈ᵣ realZero :=
    realEquiv_trans (realAbs_congr hsub0) realAbs_zero
  have hd0 := hd 0 x y hax hxb hay hyb
    (realLe_trans (realLe_of_equiv habs0) (realOfRat_invSucc_nonneg (ωd 0)))
  have hrem0 : realSub (realSub (f y) (f x)) (realMul (f' x) (realSub y x)) ≈ᵣ realZero :=
    realEquiv_of_realAbs_le_zero
      (realLe_congr (realEquiv_refl _)
        (realEquiv_trans (realMul_congr (realEquiv_refl _) habs0) (realMul_zero_right _)) hd0)
  have hlin0 : realMul (f' x) (realSub y x) ≈ᵣ realZero :=
    realEquiv_trans (realMul_congr (realEquiv_refl _) hsub0) (realMul_zero_right _)
  have hfy_fx : realSub (f y) (f x) ≈ᵣ realZero :=
    realEquiv_trans
      (by intro k; refine ⟨0, fun n _ => by
            change ratAbs (((f y).seq n - (f x).seq n) -
              ((((f y).seq n - (f x).seq n) - (f' x).seq n * (y.seq n - x.seq n)) +
                (f' x).seq n * (y.seq n - x.seq n))) ≤ invSucc k
            rw [sub_add_cancel, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
      (realEquiv_trans (realAdd_congr hrem0 hlin0) (realAdd_zero realZero))
  exact realEquiv_symm (by
    intro k; obtain ⟨N, hN⟩ := hfy_fx k
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    change ratAbs (((f y).seq n - (f x).seq n) - 0) ≤ invSucc k at this
    rwa [sub_zero] at this)

private theorem invSucc_five_le_one (k : Nat) :
    (invSucc (6 * k + 5) + invSucc (6 * k + 5)) + invSucc (6 * k + 5) +
      (invSucc (6 * k + 5) + invSucc (6 * k + 5)) ≤ invSucc k := by
  have hpos : (0 : FieldLeanRat) < ratNatCast (6 * k + 6) := ratNatCast_pos (6 * k + 5)
  have hsum : (invSucc (6 * k + 5) + invSucc (6 * k + 5)) + invSucc (6 * k + 5) +
      (invSucc (6 * k + 5) + invSucc (6 * k + 5)) = ratNatCast 5 * invSucc (6 * k + 5) := by
    have h1 : invSucc (6 * k + 5) = 1 * invSucc (6 * k + 5) := (one_mul _).symm
    calc (invSucc (6 * k + 5) + invSucc (6 * k + 5)) + invSucc (6 * k + 5) +
          (invSucc (6 * k + 5) + invSucc (6 * k + 5))
      _ = (1 + 1 + 1 + 1 + 1) * invSucc (6 * k + 5) := by
          rw [add_mul, add_mul, add_mul, add_mul, one_mul,
              ← add_assoc (invSucc (6 * k + 5) + invSucc (6 * k + 5) + invSucc (6 * k + 5))]
      _ = ratNatCast 5 * invSucc (6 * k + 5) := by
          rw [← _root_.AxiomaticCircuits.ratNatCast_one, ← ratNatCast_add, ← ratNatCast_add, ← ratNatCast_add, ← ratNatCast_add]
  rw [hsum]
  have h56 : ratNatCast 5 ≤ ratNatCast 6 := ratNatCast_le_mono (by decide)
  have hstep := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right h56 (invSucc_nonneg (6 * k + 5))
  have h6eq : ratNatCast 6 * invSucc (6 * k + 5) = invSucc k := by
    rw [invSucc_eq_inv, invSucc_eq_inv]
    have hmul : 6 * k + 5 + 1 = 6 * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [hmul, ratNatCast_mul]
    exact cc_mul_inv_cancel_left (ratNatCast_ne_zero 5) (ratNatCast_ne_zero k)
  rwa [h6eq] at hstep

theorem constructiveIntegral_mono {f g : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ωf ωg : Nat → Nat} (hab : a ≤ᵣ b)
    (hf : UniformlyContinuousOn f a b ωf) (hg : UniformlyContinuousOn g a b ωg)
    (hfg : ∀ x, a ≤ᵣ x → x ≤ᵣ b → f x ≤ᵣ g x) :
    constructiveIntegral f a b hab hf ≤ᵣ constructiveIntegral g a b hab hg := by
  intro k
  let k6 := 6 * k + 5
  let N := natMax (natMax (integralModulus a b ωf (realBound (realSub b a) * (2 * (4 * k6 + 3) + 2) - 1)) (4 * k6 + 3))
                  (natMax (integralModulus a b ωg (realBound (realSub b a) * (2 * (4 * k6 + 3) + 2) - 1)) (4 * k6 + 3))
  have hf_t := constructiveIntegral_tendsto hab hf k6 N (le_natMax_left _ _)
  have hg_t := constructiveIntegral_tendsto hab hg k6 N (le_natMax_right _ _)
  have hrm : riemannSum f a b N ≤ᵣ riemannSum g a b N :=
    realMul_le_mul_of_nonneg_right (stepSize_nonneg hab N)
      (realSum_le_sum_lt (N + 1) (fun i hi =>
        hfg _ (gridPoint_in_interval hab N i (Nat.le_of_lt hi)).1
              (gridPoint_in_interval hab N i (Nat.le_of_lt hi)).2))
  obtain ⟨Nf, hNf⟩ := hf_t k6
  obtain ⟨Ng, hNg⟩ := hg_t k6
  obtain ⟨Nm, hNm⟩ := hrm k6
  refine ⟨natMax3 Nf Ng Nm, fun n hn => ?_⟩
  have h1 := hNf n (Nat.le_trans (le_natMax3_1 _ _ _) hn)
  have h2 := hNg n (Nat.le_trans (le_natMax3_2 _ _ _) hn)
  have h3 := hNm n (Nat.le_trans (le_natMax3_3 _ _ _) hn)
  have hle_If : (constructiveIntegral f a b hab hf).seq n ≤
      (riemannSum f a b N).seq n + (invSucc k6 + invSucc k6) := by
    have hstep := cc_add_le_add_right (ratAbs_le_iff.mp h1).1
      ((constructiveIntegral f a b hab hf).seq n + (invSucc k6 + invSucc k6))
    have hl : -(invSucc k6 + invSucc k6) + ((constructiveIntegral f a b hab hf).seq n + (invSucc k6 + invSucc k6)) =
        (constructiveIntegral f a b hab hf).seq n := by
      rw [add_comm ((constructiveIntegral f a b hab hf).seq n), ← add_assoc, neg_add_cancel, zero_add]
    have hrr : ((riemannSum f a b N).seq n - (constructiveIntegral f a b hab hf).seq n) +
        ((constructiveIntegral f a b hab hf).seq n + (invSucc k6 + invSucc k6)) =
        (riemannSum f a b N).seq n + (invSucc k6 + invSucc k6) := by
      rw [← add_assoc, sub_add_cancel]
    change -((invSucc k6) + invSucc k6) + ((constructiveIntegral f a b hab hf).seq n + (invSucc k6 + invSucc k6)) ≤
      ((riemannSum f a b N).seq n - (constructiveIntegral f a b hab hf).seq n) +
        ((constructiveIntegral f a b hab hf).seq n + (invSucc k6 + invSucc k6)) at hstep
    rw [hl, hrr] at hstep; exact hstep
  have hle_Ig : (riemannSum g a b N).seq n ≤
      (constructiveIntegral g a b hab hg).seq n + (invSucc k6 + invSucc k6) := by
    have hstep := cc_add_le_add_right (ratAbs_le_iff.mp h2).2 ((constructiveIntegral g a b hab hg).seq n)
    change ((riemannSum g a b N).seq n - (constructiveIntegral g a b hab hg).seq n) + (constructiveIntegral g a b hab hg).seq n ≤
      (invSucc k6 + invSucc k6) + (constructiveIntegral g a b hab hg).seq n at hstep
    rw [sub_add_cancel, add_comm (invSucc k6 + invSucc k6)] at hstep; exact hstep
  have hchain : (constructiveIntegral f a b hab hf).seq n ≤
      (constructiveIntegral g a b hab hg).seq n +
        ((invSucc k6 + invSucc k6) + invSucc k6 + (invSucc k6 + invSucc k6)) := by
    calc (constructiveIntegral f a b hab hf).seq n
      _ ≤ (riemannSum f a b N).seq n + (invSucc k6 + invSucc k6) := hle_If
      _ ≤ ((riemannSum g a b N).seq n + invSucc k6) + (invSucc k6 + invSucc k6) :=
          cc_add_le_add_right h3 _
      _ ≤ (((constructiveIntegral g a b hab hg).seq n + (invSucc k6 + invSucc k6)) + invSucc k6) +
            (invSucc k6 + invSucc k6) :=
          cc_add_le_add_right (cc_add_le_add_right hle_Ig _) _
      _ = (constructiveIntegral g a b hab hg).seq n +
            ((invSucc k6 + invSucc k6) + invSucc k6 + (invSucc k6 + invSucc k6)) := by
          rw [add_assoc ((constructiveIntegral g a b hab hg).seq n),
              add_assoc ((constructiveIntegral g a b hab hg).seq n)]
  exact _root_.AxiomaticCircuits.m178_rat_le_trans hchain (_root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_five_le_one k) _)

theorem constructiveIntegral_scale (c : CauchyReal) {f : CauchyReal → CauchyReal}
    {a b : CauchyReal} {ωf ωcf : Nat → Nat} (hab : a ≤ᵣ b)
    (hf : UniformlyContinuousOn f a b ωf)
    (hcf : UniformlyContinuousOn (fun t => realMul c (f t)) a b ωcf) :
    constructiveIntegral (fun t => realMul c (f t)) a b hab hcf ≈ᵣ
      realMul c (constructiveIntegral f a b hab hf) := by
  let B := realBound c
  have hBpos : 0 < B := realBound_pos c
  refine realEquiv_of_tendsto (s := riemannSum (fun t => realMul c (f t)) a b)
    (fun k => ⟨_, fun N hN => constructiveIntegral_tendsto hab hcf k N hN⟩)
    (fun k => ?_)
  let m := B * (k + 1) - 1
  refine ⟨natMax (integralModulus a b ωf (realBound (realSub b a) * (2 * (4 * m + 3) + 2) - 1)) (4 * m + 3), fun N hN => ?_⟩
  have hscale := riemannSum_scale c f a b N
  have htd := constructiveIntegral_tendsto hab hf m N hN
  have hdiff : realSub (riemannSum (fun t => realMul c (f t)) a b N)
      (realMul c (constructiveIntegral f a b hab hf)) ≈ᵣ
      realMul c (realSub (riemannSum f a b N) (constructiveIntegral f a b hab hf)) :=
    realEquiv_trans (realSub_congr hscale (realEquiv_refl _))
      (fun j => ⟨0, fun n _ => by
        change ratAbs ((c.seq n * (riemannSum f a b N).seq n - c.seq n * (constructiveIntegral f a b hab hf).seq n) -
          c.seq n * ((riemannSum f a b N).seq n - (constructiveIntegral f a b hab hf).seq n)) ≤ invSucc j
        rw [cc_mul_sub_expand, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩)
  exact realLe_congr (realEquiv_refl _) (realOfNat_mul_invSucc_cancel B hBpos k)
    (realLe_trans (realLe_of_equiv (realEquiv_trans (realAbs_congr hdiff) (realAbs_mul _ _)))
      (realMul_le_mul_of_nonneg (realAbs_nonneg c) (realOfRat_invSucc_nonneg m)
        (realAbs_le_realBound c) htd))

/-- **Constructive Fundamental Theorem of Calculus (FTC)**:
    If `f` has uniform derivative `f'` on `[a, b]` with modulus `ωd`, and `f'` is uniformly
    continuous on `[a, b]` with modulus `ωc`, then `∫_a^b f'(t) dt ≈ᵣ f(b) - f(a)`. -/
theorem ftc_constructive {f f' : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ωd ωc : Nat → Nat} (hab : a ≤ᵣ b)
    (hd : HasUniformDeriv f f' a b ωd)
    (hc : UniformlyContinuousOn f' a b ωc) :
    constructiveIntegral f' a b hab hc ≈ᵣ realSub (f b) (f a) := by
  refine realEquiv_of_tendsto (s := riemannSum f' a b)
    (fun k => ⟨_, fun N hN => constructiveIntegral_tendsto hab hc k N hN⟩)
    (fun k => ?_)
  let B := realBound (realSub b a)
  have hBpos : 0 < B := realBound_pos (realSub b a)
  let m := B * (k + 1) - 1
  refine ⟨integralModulus a b ωd m, fun N hN => ?_⟩
  have hstep_le : stepSize a b N ≤ᵣ realOfRat (invSucc (ωd m)) :=
    stepSize_le_of_ge_integralModulus hN
  have hfb_eq : f (gridPoint a b N (N + 1)) ≈ᵣ f b :=
    hasUniformDeriv_eval_congr hd
      (gridPoint_in_interval hab N (N + 1) (Nat.le_refl _)).1
      (gridPoint_in_interval hab N (N + 1) (Nat.le_refl _)).2
      hab (realLe_refl b) (gridPoint_end a b N)
  have hfa_eq : f (gridPoint a b N 0) ≈ᵣ f a :=
    hasUniformDeriv_eval_congr hd
      (gridPoint_in_interval hab N 0 (Nat.zero_le _)).1
      (gridPoint_in_interval hab N 0 (Nat.zero_le _)).2
      (realLe_refl a) hab (gridPoint_zero a b N)
  have htele : realSub (f b) (f a) ≈ᵣ
      realSum (fun i => realSub (f (gridPoint a b N (i + 1))) (f (gridPoint a b N i))) (N + 1) :=
    realEquiv_symm (realEquiv_trans (realSum_telescope (fun i => f (gridPoint a b N i)) (N + 1))
      (realSub_congr hfb_eq hfa_eq))
  have hdiff_eq : realSub (riemannSum f' a b N) (realSub (f b) (f a)) ≈ᵣ
      realNeg (realSum (fun i =>
        realSub (realSub (f (gridPoint a b N (i + 1))) (f (gridPoint a b N i)))
          (realMul (f' (gridPoint a b N i)) (stepSize a b N))) (N + 1)) := by
    have hrsum : riemannSum f' a b N ≈ᵣ
        realSum (fun i => realMul (f' (gridPoint a b N i)) (stepSize a b N)) (N + 1) := by
      unfold riemannSum
      exact realEquiv_trans (realMul_comm _ _)
        (realEquiv_trans (realEquiv_symm (realSum_mul_left (stepSize a b N) _ (N + 1)))
          (realSum_congr (fun i => realMul_comm _ _) (N + 1)))
    refine realEquiv_trans (realSub_congr hrsum htele) ?_
    refine realEquiv_trans (realEquiv_symm (realSum_sub _ _ (N + 1))) ?_
    have hneg_sum : ∀ r, realNeg (realSum (fun i =>
        realSub (realSub (f (gridPoint a b N (i + 1))) (f (gridPoint a b N i)))
          (realMul (f' (gridPoint a b N i)) (stepSize a b N))) r) ≈ᵣ
        realSum (fun i =>
          realSub (realMul (f' (gridPoint a b N i)) (stepSize a b N))
            (realSub (f (gridPoint a b N (i + 1))) (f (gridPoint a b N i)))) r :=
      fun r => Nat.rec realNeg_zero (fun i ih =>
        realEquiv_trans (realNeg_add _ _)
          (realAdd_congr ih (fun q => ⟨0, fun n _ => by
            change ratAbs (-((f (gridPoint a b N (i + 1))).seq n - (f (gridPoint a b N i)).seq n -
              (f' (gridPoint a b N i)).seq n * (stepSize a b N).seq n) -
              ((f' (gridPoint a b N i)).seq n * (stepSize a b N).seq n -
                ((f (gridPoint a b N (i + 1))).seq n - (f (gridPoint a b N i)).seq n))) ≤ invSucc q
            rw [sub_eq_add_neg ((f (gridPoint a b N (i + 1))).seq n - _), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg,
                add_comm (-_), ← sub_eq_add_neg, sub_self, ratAbs_zero]
            exact invSucc_nonneg q⟩))) r
    exact realEquiv_symm (hneg_sum (N + 1))
  have hterm : ∀ i, i < N + 1 →
      realAbs (realSub (realSub (f (gridPoint a b N (i + 1))) (f (gridPoint a b N i)))
        (realMul (f' (gridPoint a b N i)) (stepSize a b N))) ≤ᵣ
      realMul (realOfRat (invSucc m)) (stepSize a b N) := by
    intro i hi
    have hxi := gridPoint_in_interval hab N i (Nat.le_of_lt hi)
    have hxi1 := gridPoint_in_interval hab N (i + 1) (Nat.succ_le_of_lt hi)
    have hdx := gridPoint_diff a b N i
    have hdx_abs : realAbs (realSub (gridPoint a b N (i + 1)) (gridPoint a b N i)) ≈ᵣ stepSize a b N :=
      realEquiv_trans (realAbs_congr hdx) (realAbs_of_nonneg (stepSize_nonneg hab N))
    have hdi := hd m _ _ hxi.1 hxi.2 hxi1.1 hxi1.2
      (realLe_congr (realEquiv_symm hdx_abs) (realEquiv_refl _) hstep_le)
    exact realLe_congr
      (realAbs_congr (realSub_congr (realEquiv_refl _) (realMul_congr (realEquiv_refl _) hdx)))
      (realMul_congr (realEquiv_refl _) hdx_abs) hdi
  have hsum_le := realSum_abs_le_const (N + 1) hterm
  have hba : realSub b a ≤ᵣ realOfNat B := fun j => ⟨(realSub b a).mod 0, fun n hn =>
    _root_.AxiomaticCircuits.m178_rat_le_trans (le_ratAbs_self _) (_root_.AxiomaticCircuits.m178_rat_le_trans (realBound_spec (realSub b a) n hn) (by
      have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (ratNatCast B); rwa [add_zero] at hh))⟩
  have hcollapse : realMul (realOfNat (N + 1)) (realMul (realOfRat (invSucc m)) (stepSize a b N)) ≈ᵣ
      realMul (realOfRat (invSucc m)) (realSub b a) := by
    intro j; refine ⟨0, fun n _ => ?_⟩
    change ratAbs (ratNatCast (N + 1) * (invSucc m * ((b.seq n - a.seq n) * invSucc N)) -
      invSucc m * (b.seq n - a.seq n)) ≤ invSucc j
    have heq : ratNatCast (N + 1) * (invSucc m * ((b.seq n - a.seq n) * invSucc N)) =
        invSucc m * (b.seq n - a.seq n) := by
      calc ratNatCast (N + 1) * (invSucc m * ((b.seq n - a.seq n) * invSucc N))
        _ = (ratNatCast (N + 1) * invSucc N) * (invSucc m * (b.seq n - a.seq n)) := by
            rw [mul_comm (b.seq n - a.seq n) (invSucc N), ← mul_assoc (invSucc m),
                mul_comm (invSucc m) (invSucc N), mul_assoc (invSucc N), ← mul_assoc (ratNatCast (N + 1))]
        _ = 1 * (invSucc m * (b.seq n - a.seq n)) := by
            rw [invSucc_eq_inv, mul_inv_cancel (ratNatCast_ne_zero N)]
        _ = invSucc m * (b.seq n - a.seq n) := one_mul _
    rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg j
  have hbound : realMul (realOfRat (invSucc m)) (realSub b a) ≤ᵣ realOfRat (invSucc k) :=
    realLe_trans (realMul_le_mul_of_nonneg_left (realOfRat_invSucc_nonneg m) hba)
      (realLe_of_equiv (realEquiv_trans (realMul_comm _ _) (realOfNat_mul_invSucc_cancel B hBpos k)))
  exact realLe_trans
    (realLe_of_equiv (realEquiv_trans (realAbs_congr hdiff_eq) (realAbs_neg _)))
    (realLe_trans (realLe_congr (realEquiv_refl _) hcollapse hsum_le) hbound)

/-! ## Section 4a: Constructive Logarithm (`realLn`), Boltzmann Entropy & Clausius Scaling -/

private def ccRealTwo : CauchyReal := realOfRat (ratNatCast 2)

private def ccRealPos_one : RealPos realOne where
  idx := 0
  start := 0
  bound := fun _ _ => by
    change invSucc 0 ≤ (1 : FieldLeanRat)
    rw [invSucc_eq_inv, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one]
    exact le_refl 1

theorem _root_.AxiomaticCircuits.m178_rat_lt_of_lt_of_le {a b c : FieldLeanRat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  cases h2 with
  | inl hlt => exact OrderedField.lt_trans h1 hlt
  | inr heq => rwa [← heq]

private theorem cc_ratMax_sub_le (a b c d : FieldLeanRat) :
    ratAbs (ratMax a b - ratMax c d) ≤ ratAbs (a - c) + ratAbs (b - d) := by
  have hone : ∀ a b c d : FieldLeanRat,
      ratMax a b - ratMax c d ≤ ratAbs (a - c) + ratAbs (b - d) := by
    intro a b c d
    have hle : ratMax a b ≤ ratMax c d + (ratAbs (a - c) + ratAbs (b - d)) :=
      ratMax_le_iff.mpr ⟨
        _root_.AxiomaticCircuits.m178_rat_le_trans (by
          have h1 := le_ratAbs_self (a - c)
          have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left h1 c
          rw [add_comm c (a - c), sub_add_cancel] at h2
          exact h2)
          (_root_.AxiomaticCircuits.m178_rat_add_le_add (le_ratMax_left c d) (by
            have h := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (ratAbs_nonneg (b - d)) (ratAbs (a - c))
            rwa [add_zero] at h)),
        _root_.AxiomaticCircuits.m178_rat_le_trans (by
          have h1 := le_ratAbs_self (b - d)
          have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left h1 d
          rw [add_comm d (b - d), sub_add_cancel] at h2
          exact h2)
          (_root_.AxiomaticCircuits.m178_rat_add_le_add (le_ratMax_right c d) (by
            have h := cc_add_le_add_right (ratAbs_nonneg (a - c)) (ratAbs (b - d))
            rwa [zero_add] at h))⟩
    have hh := cc_add_le_add_right hle (-ratMax c d)
    rwa [← sub_eq_add_neg, add_comm (ratMax c d), add_assoc, add_neg_cancel, add_zero] at hh
  apply ratAbs_le_iff.mpr; constructor
  · have h2 := hone c d a b
    rw [ratAbs_sub_comm c a, ratAbs_sub_comm d b] at h2
    have hh := hyst_neg_le_neg h2
    have heq : -(ratMax c d - ratMax a b) = ratMax a b - ratMax c d := by
      rw [sub_eq_add_neg, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg]
    rwa [heq] at hh
  · exact hone a b c d

def ccRealMax (x y : CauchyReal) : CauchyReal where
  seq := fun n => ratMax (x.seq n) (y.seq n)
  mod := fun k => natMax (x.mod (2 * k + 1)) (y.mod (2 * k + 1))
  cauchy := fun k m n hm hn => by
    have hx := x.cauchy (2 * k + 1) m n
      (Nat.le_trans (le_natMax_left _ _) hm) (Nat.le_trans (le_natMax_left _ _) hn)
    have hy := y.cauchy (2 * k + 1) m n
      (Nat.le_trans (le_natMax_right _ _) hm) (Nat.le_trans (le_natMax_right _ _) hn)
    exact _root_.AxiomaticCircuits.m178_rat_le_trans (cc_ratMax_sub_le (x.seq m) (y.seq m) (x.seq n) (y.seq n))
      (_root_.AxiomaticCircuits.m178_rat_le_trans (_root_.AxiomaticCircuits.m178_rat_add_le_add hx hy) (by
        rw [invSucc_add_invSucc_eq]; exact le_refl _))

private def ccRealMaxPos (c : CauchyReal) (hc : RealPos c) (t : CauchyReal) :
    RealPos (ccRealMax c t) :=
  ⟨hc.idx, hc.start, fun n hn => _root_.AxiomaticCircuits.m178_rat_le_trans (hc.bound n hn) (le_ratMax_left _ _)⟩

theorem cc_le_realMax_left (x y : CauchyReal) : x ≤ᵣ ccRealMax x y := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  exact _root_.AxiomaticCircuits.m178_rat_le_trans (le_ratMax_left (x.seq n) (y.seq n)) (by
    have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (ratMax (x.seq n) (y.seq n))
    rwa [add_zero] at hh)

theorem shared_799_cc_realMax_eq_right {x y : CauchyReal} (hxy : x ≤ᵣ y) : ccRealMax x y ≈ᵣ y := by
  intro k
  obtain ⟨N, hN⟩ := hxy k
  refine ⟨N, fun n hn => ?_⟩
  change ratAbs (ratMax (x.seq n) (y.seq n) - y.seq n) ≤ invSucc k
  have hnn : (0 : FieldLeanRat) ≤ ratMax (x.seq n) (y.seq n) - y.seq n := by
    have hh := cc_add_le_add_right (le_ratMax_right (x.seq n) (y.seq n)) (-y.seq n)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at hh
  rw [ratAbs_of_nonneg hnn]
  have hmax : ratMax (x.seq n) (y.seq n) ≤ y.seq n + invSucc k :=
    ratMax_le_iff.mpr ⟨hN n hn, by
      have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (y.seq n)
      rwa [add_zero] at hh⟩
  have hh := cc_add_le_add_right hmax (-y.seq n)
  rwa [← sub_eq_add_neg, add_comm (y.seq n), add_assoc, add_neg_cancel, add_zero] at hh


private theorem cc_realInvPos_eq_sub {x y : CauchyReal} (hx : RealPos x) (hy : RealPos y) :
    realSub (realInvPos x hx) (realInvPos y hy) ≈ᵣ
      realMul (realSub y x) (realMul (realInvPos x hx) (realInvPos y hy)) := by
  have h1 : realMul (realSub y x) (realMul (realInvPos x hx) (realInvPos y hy)) ≈ᵣ
      realSub (realMul y (realMul (realInvPos x hx) (realInvPos y hy)))
              (realMul x (realMul (realInvPos x hx) (realInvPos y hy))) :=
    fun j => ⟨0, fun n _ => by
      change ratAbs (((y.seq n - x.seq n) * ((realInvPos x hx).seq n * (realInvPos y hy).seq n)) -
        (y.seq n * ((realInvPos x hx).seq n * (realInvPos y hy).seq n) -
         x.seq n * ((realInvPos x hx).seq n * (realInvPos y hy).seq n))) ≤ invSucc j
      rw [cc_sub_mul_expand, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩
  have h2 : realMul y (realMul (realInvPos x hx) (realInvPos y hy)) ≈ᵣ realInvPos x hx :=
    realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_comm _ _))
      (realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
        (realEquiv_trans (realMul_congr (realMul_invPos_cancel y hy) (realEquiv_refl _))
          (realOne_mul _)))
  have h3 : realMul x (realMul (realInvPos x hx) (realInvPos y hy)) ≈ᵣ realInvPos y hy :=
    realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
      (realEquiv_trans (realMul_congr (realMul_invPos_cancel x hx) (realEquiv_refl _))
        (realOne_mul _))
  exact realEquiv_symm (realEquiv_trans h1 (realSub_congr h2 h3))

private theorem cc_realInvPos_nonneg {x : CauchyReal} (hx : RealPos x) :
    realZero ≤ᵣ realInvPos x hx :=
  fun k => ⟨0, fun n _ => by
    have hpos : (0 : FieldLeanRat) < x.seq (natMax hx.start n) :=
      _root_.AxiomaticCircuits.m178_rat_lt_of_lt_of_le (invSucc_pos hx.idx) (hx.bound _ (le_natMax_left _ _))
    have hinv : (0 : FieldLeanRat) ≤ inv (x.seq (natMax hx.start n)) :=
      le_of_lt (inv_pos hpos)
    exact _root_.AxiomaticCircuits.m178_rat_le_trans hinv (by
      have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (inv (x.seq (natMax hx.start n)))
      rwa [add_zero] at hh)⟩

private theorem cc_realInvPos_le_invSucc {x : CauchyReal} (hx : RealPos x) :
    realInvPos x hx ≤ᵣ realOfNat (hx.idx + 1) := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  have hge : invSucc hx.idx ≤ x.seq (natMax hx.start n) := hx.bound _ (le_natMax_left _ _)
  have hinv_le : inv (x.seq (natMax hx.start n)) ≤ inv (invSucc hx.idx) := by
    have hp1 : (0 : FieldLeanRat) < invSucc hx.idx := invSucc_pos hx.idx
    have hp2 : (0 : FieldLeanRat) < x.seq (natMax hx.start n) :=
      _root_.AxiomaticCircuits.m178_rat_lt_of_lt_of_le hp1 hge
    have hm := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left hge (le_of_lt (inv_pos hp1))
    rw [mul_comm (inv (invSucc hx.idx)), mul_inv_cancel (ne_of_gt hp1)] at hm
    have hm2 := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right hm (le_of_lt (inv_pos hp2))
    rw [one_mul, mul_assoc, mul_inv_cancel (ne_of_gt hp2), mul_one] at hm2
    exact hm2
  have hinv_inv : inv (invSucc hx.idx) = ratNatCast (hx.idx + 1) := by
    rw [invSucc_eq_inv]
    have hne : ratNatCast (hx.idx + 1) ≠ 0 := ratNatCast_ne_zero hx.idx
    have h1 : inv (ratNatCast (hx.idx + 1)) * inv (inv (ratNatCast (hx.idx + 1))) = 1 :=
      mul_inv_cancel (ne_of_gt (inv_pos (ratNatCast_pos hx.idx)))
    have h2 := congrArg (fun t => ratNatCast (hx.idx + 1) * t) h1
    dsimp only at h2
    rw [← mul_assoc, mul_inv_cancel hne, one_mul, mul_one] at h2
    exact h2
  rw [hinv_inv] at hinv_le
  exact _root_.AxiomaticCircuits.m178_rat_le_trans hinv_le (by
    have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (ratNatCast (hx.idx + 1))
    rwa [add_zero] at hh)

private theorem cc_realInvPos_antitone {x y : CauchyReal} (hx : RealPos x) (hy : RealPos y)
    (hxy : x ≤ᵣ y) : realInvPos y hy ≤ᵣ realInvPos x hx := by
  have heq := cc_realInvPos_eq_sub hx hy
  have hdiff_nn : realZero ≤ᵣ realSub y x := fun k => by
    obtain ⟨N, hN⟩ := hxy k
    refine ⟨N, fun n hn => ?_⟩
    have hh := cc_add_le_add_right (hN n hn) (-x.seq n)
    change x.seq n + -x.seq n ≤ (y.seq n + invSucc k) + -x.seq n at hh
    rw [add_neg_cancel, add_comm (y.seq n), add_assoc, ← sub_eq_add_neg, add_comm (invSucc k)] at hh
    exact hh
  have hrhs_nn : realZero ≤ᵣ realMul (realSub y x) (realMul (realInvPos x hx) (realInvPos y hy)) :=
    realMul_nonneg hdiff_nn (realMul_nonneg (cc_realInvPos_nonneg hx) (cc_realInvPos_nonneg hy))
  have hsub_nn : realZero ≤ᵣ realSub (realInvPos x hx) (realInvPos y hy) :=
    realLe_congr (realEquiv_refl _) (realEquiv_symm heq) hrhs_nn
  intro k; obtain ⟨N, hN⟩ := hsub_nn k
  refine ⟨N, fun n hn => ?_⟩
  have hh := cc_add_le_add_right (hN n hn) ((realInvPos y hy).seq n)
  change 0 + (realInvPos y hy).seq n ≤
    ((realInvPos x hx).seq n - (realInvPos y hy).seq n + invSucc k) + (realInvPos y hy).seq n at hh
  rw [zero_add, add_comm ((realInvPos x hx).seq n - (realInvPos y hy).seq n),
      add_assoc, sub_add_cancel, add_comm (invSucc k)] at hh
  exact hh

/-- Clamped constructive reciprocal `t ↦ 1 / max(c, t)` for strictly positive `c`. -/
def realInvFrom (c : CauchyReal) (hc : RealPos c) (t : CauchyReal) : CauchyReal :=
  realInvPos (ccRealMax c t) (ccRealMaxPos c hc t)

theorem realInvFrom_congr (c : CauchyReal) (hc : RealPos c) {x y : CauchyReal}
    (hxc : c ≤ᵣ x) (hyc : c ≤ᵣ y) (hxy : x ≈ᵣ y) :
    realInvFrom c hc x ≈ᵣ realInvFrom c hc y :=
  _root_.AxiomaticCircuits.realInvPos_congr _ _ (realEquiv_trans (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hxc)
    (realEquiv_trans hxy (realEquiv_symm (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hyc))))

theorem realInvFrom_eq_invPos (c : CauchyReal) (hc : RealPos c) {x : CauchyReal}
    (hx : RealPos x) (hxc : c ≤ᵣ x) :
    realInvFrom c hc x ≈ᵣ realInvPos x hx :=
  _root_.AxiomaticCircuits.realInvPos_congr _ hx (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hxc)

theorem shared_754_realZero_le_one : realZero ≤ᵣ realOne :=
  fun k => ⟨0, fun _ _ => _root_.AxiomaticCircuits.m178_rat_le_trans (le_of_lt OrderedField.zero_lt_one) (by
    have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (1 : FieldLeanRat)
    rwa [add_zero] at hh)⟩

private theorem cc_realInvPos_diff_le (c : CauchyReal) (hc : RealPos c)
    (u v : CauchyReal) (hu : RealPos u) (hv : RealPos v)
    (hcu : c ≤ᵣ u) (hcv : c ≤ᵣ v) (k : Nat)
    (huv : realAbs (realSub u v) ≤ᵣ realOfRat (invSucc ((hc.idx + 1) * (hc.idx + 1) * (k + 1) - 1))) :
    realAbs (realSub (realInvPos u hu) (realInvPos v hv)) ≤ᵣ realOfRat (invSucc k) := by
  have hsub := cc_realInvPos_eq_sub hu hv
  have hinvu_le : realInvPos u hu ≤ᵣ realOfNat (hc.idx + 1) :=
    realLe_trans (cc_realInvPos_antitone hc hu hcu) (cc_realInvPos_le_invSucc hc)
  have hinvv_le : realInvPos v hv ≤ᵣ realOfNat (hc.idx + 1) :=
    realLe_trans (cc_realInvPos_antitone hc hv hcv) (cc_realInvPos_le_invSucc hc)
  have hprod_le : realMul (realInvPos u hu) (realInvPos v hv) ≤ᵣ
      realOfNat ((hc.idx + 1) * (hc.idx + 1)) :=
    realLe_congr (realEquiv_refl _)
      (fun j => ⟨0, fun _ _ => by
        show ratAbs (ratNatCast (hc.idx + 1) * ratNatCast (hc.idx + 1) -
          ratNatCast ((hc.idx + 1) * (hc.idx + 1))) ≤ invSucc j
        rw [ratNatCast_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩)
      (realMul_le_mul_of_nonneg (cc_realInvPos_nonneg hu)
        (realLe_trans (cc_realInvPos_nonneg hv) hinvv_le) hinvu_le hinvv_le)
  have habs_sub : realAbs (realSub (realInvPos u hu) (realInvPos v hv)) ≈ᵣ
      realMul (realAbs (realSub v u)) (realMul (realInvPos u hu) (realInvPos v hv)) :=
    realEquiv_trans (realAbs_congr hsub)
      (realEquiv_trans (realAbs_mul _ _)
        (realMul_congr (realEquiv_refl _)
          (realAbs_of_nonneg (realMul_nonneg (cc_realInvPos_nonneg hu) (cc_realInvPos_nonneg hv)))))
  have hMpos : 0 < (hc.idx + 1) * (hc.idx + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hvu_le : realAbs (realSub v u) ≤ᵣ
      realOfRat (invSucc ((hc.idx + 1) * (hc.idx + 1) * (k + 1) - 1)) :=
    realLe_congr (realAbs_sub_comm u v) (realEquiv_refl _) huv
  have hbound := realMul_le_mul_of_nonneg (realAbs_nonneg _)
    (realLe_trans (realMul_nonneg (cc_realInvPos_nonneg hu) (cc_realInvPos_nonneg hv)) hprod_le)
    hvu_le hprod_le
  exact realLe_congr (realEquiv_symm habs_sub)
    (realEquiv_trans (realMul_comm _ _) (realOfNat_mul_invSucc_cancel _ hMpos k)) hbound

theorem realInvFrom_uniformlyContinuousOn (c : CauchyReal) (hc : RealPos c)
    (a b : CauchyReal) (hca : c ≤ᵣ a) :
    UniformlyContinuousOn (realInvFrom c hc) a b
      (fun k => (hc.idx + 1) * (hc.idx + 1) * (k + 1) - 1) := by
  intro k x y hax _ hay _ hxy
  have hmx : ccRealMax c x ≈ᵣ x := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right (realLe_trans hca hax)
  have hmy : ccRealMax c y ≈ᵣ y := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right (realLe_trans hca hay)
  exact realLe_congr (realAbs_sub_comm _ _) (realEquiv_refl _)
    (cc_realInvPos_diff_le c hc (ccRealMax c x) (ccRealMax c y)
      (ccRealMaxPos c hc x) (ccRealMaxPos c hc y)
      (cc_le_realMax_left c x) (cc_le_realMax_left c y) k
      (realLe_congr
        (realAbs_congr (realSub_congr (realEquiv_symm hmx) (realEquiv_symm hmy)))
        (realEquiv_refl _)
        (realLe_congr (realAbs_sub_comm y x) (realEquiv_refl _) hxy)))

private theorem realInvFrom_one_le_of_le {t u : CauchyReal}
    (ht : realOne ≤ᵣ t) (hu : realOne ≤ᵣ u) (htu : t ≤ᵣ u) :
    realInvFrom realOne ccRealPos_one u ≤ᵣ realInvFrom realOne ccRealPos_one t := by
  have hle : ccRealMax realOne t ≤ᵣ ccRealMax realOne u :=
    realLe_congr (realEquiv_symm (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right ht))
      (realEquiv_symm (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hu)) htu
  exact cc_realInvPos_antitone (ccRealMaxPos realOne ccRealPos_one t)
    (ccRealMaxPos realOne ccRealPos_one u) hle

/-- **Constructive Natural Logarithm** `ln(x) = ∫₁ˣ (1/t) dt` defined for `x ≥ᵣ 1`. -/
def realLn (x : CauchyReal) (hx : realOne ≤ᵣ x) : CauchyReal :=
  constructiveIntegral (realInvFrom realOne ccRealPos_one) realOne x hx
    (realInvFrom_uniformlyContinuousOn realOne ccRealPos_one realOne x (realLe_refl realOne))

/-- **`ln(1) = 0`**, proved directly from the degenerate definite integral. -/
theorem realLn_one : realLn realOne (realLe_refl realOne) ≈ᵣ realZero := by
  unfold realLn
  refine realEquiv_of_tendsto
    (s := riemannSum (realInvFrom realOne ccRealPos_one) realOne realOne)
    (fun k => ⟨_, fun N hN => constructiveIntegral_tendsto (realLe_refl realOne) _ k N hN⟩)
    (fun k => ⟨0, fun N _ => ?_⟩)
  have hzero : riemannSum (realInvFrom realOne ccRealPos_one) realOne realOne N ≈ᵣ realZero := by
    unfold riemannSum stepSize
    intro j; refine ⟨0, fun n _ => ?_⟩
    change ratAbs ((realSum _ (N + 1)).seq n * ((1 - 1) * invSucc N) - 0) ≤ invSucc j
    rw [sub_self, zero_mul, mul_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg j
  exact realLe_trans
    (realLe_of_equiv (realEquiv_trans (realAbs_congr (realSub_congr hzero (realEquiv_refl _)))
      (realEquiv_trans (realAbs_congr (_root_.AxiomaticCircuits.realSub_self realZero)) realAbs_zero)))
    (realOfRat_invSucc_nonneg k)

/-- **Fundamental inequality `ln(x) ≤ x - 1`** for `x ≥ᵣ 1`, since `1/t ≤ 1` on `[1, x]`. -/
theorem realLn_le_sub_one (x : CauchyReal) (hx : realOne ≤ᵣ x) :
    realLn x hx ≤ᵣ realSub x realOne := by
  unfold realLn
  have hmono : constructiveIntegral (realInvFrom realOne ccRealPos_one) realOne x hx
        (realInvFrom_uniformlyContinuousOn realOne ccRealPos_one realOne x (realLe_refl realOne)) ≤ᵣ
      constructiveIntegral (fun _ => realOne) realOne x hx (const_uniformlyContinuousOn realOne realOne x) :=
    constructiveIntegral_mono hx _ _ (fun t _ _ =>
      realLe_congr (realEquiv_refl _)
        (realInvPos_one_eq_one)
        (cc_realInvPos_antitone ccRealPos_one (ccRealMaxPos realOne ccRealPos_one t)
          (cc_le_realMax_left realOne t)))
  exact realLe_congr (realEquiv_refl _)
    (realEquiv_trans (constructiveIntegral_const realOne realOne x hx) (realOne_mul _)) hmono
where
  realInvPos_one_eq_one : realInvPos realOne ccRealPos_one ≈ᵣ realOne :=
    fun k => ⟨0, fun _ _ => by
      change ratAbs (inv (1 : FieldLeanRat) - 1) ≤ invSucc k
      rw [_root_.AxiomaticCircuits.m178_rat_inv_one, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

private theorem cc_mul_inv_60 {a c : Nat} (ha : a ≠ 0) (hac : a * c = 60) :
    inv (ratNatCast a) = ratNatCast c * inv (ratNatCast 60) := by
  have ha' : ratNatCast a ≠ (0 : FieldLeanRat) := by
    cases a with | zero => exact False.elim (ha rfl) | succ m => exact ratNatCast_ne_zero m
  have heq : ratNatCast a * (ratNatCast c * inv (ratNatCast 60)) = 1 := by
    rw [← mul_assoc, ← ratNatCast_mul, hac, mul_inv_cancel (ratNatCast_ne_zero 59)]
  have hh := congrArg (fun t => inv (ratNatCast a) * t) heq
  dsimp only at hh
  rw [← mul_assoc, mul_comm (inv (ratNatCast a)), mul_inv_cancel ha', one_mul, mul_one] at hh
  exact hh.symm

/-- Exact 3-step right-endpoint lower bound: `7/12 = 35/60 < 37/60 = 1/4 + 1/5 + 1/6`. -/
private theorem rat_37_60_ge_7_12 :
    ratNatCast 7 * inv (ratNatCast 12) ≤
      inv (ratNatCast 4) + inv (ratNatCast 5) + inv (ratNatCast 6) := by
  rw [cc_mul_inv_60 (by decide : 4 ≠ 0) (by decide : 4 * 15 = 60),
      cc_mul_inv_60 (by decide : 5 ≠ 0) (by decide : 5 * 12 = 60),
      cc_mul_inv_60 (by decide : 6 ≠ 0) (by decide : 6 * 10 = 60),
      cc_mul_inv_60 (by decide : 12 ≠ 0) (by decide : 12 * 5 = 60),
      ← mul_assoc, ← ratNatCast_mul, ← add_mul, ← add_mul, ← ratNatCast_add, ← ratNatCast_add]
  exact _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right (ratNatCast_le_mono (by decide : 7 * 5 ≤ 15 + 12 + 10))
    (le_of_lt (inv_pos (ratNatCast_pos 59)))

theorem realOne_le_two : realOne ≤ᵣ ccRealTwo :=
  fun k => ⟨0, fun _ _ => _root_.AxiomaticCircuits.m178_rat_le_trans (by
    change (1 : FieldLeanRat) ≤ ratNatCast 2
    rw [← _root_.AxiomaticCircuits.ratNatCast_one]; exact ratNatCast_le_mono (by decide))
    (by have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (ratNatCast 2); rwa [add_zero] at hh)⟩

private theorem cc_inv_ratNat_mul (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (ratNatCast (a * b)) = inv (ratNatCast a) * inv (ratNatCast b) := by
  have ha' : ratNatCast a ≠ (0 : FieldLeanRat) := by
    cases a with | zero => exact False.elim (ha rfl) | succ m => exact ratNatCast_ne_zero m
  have hb' : ratNatCast b ≠ (0 : FieldLeanRat) := by
    cases b with | zero => exact False.elim (hb rfl) | succ m => exact ratNatCast_ne_zero m
  have hab' : ratNatCast (a * b) ≠ (0 : FieldLeanRat) := by
    rw [ratNatCast_mul]
    intro h0
    have h1 : inv (ratNatCast a) * (ratNatCast a * ratNatCast b) = 0 := by
      rw [h0, mul_zero]
    rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel ha', one_mul] at h1
    exact hb' h1
  have hmul : ratNatCast (a * b) * (inv (ratNatCast a) * inv (ratNatCast b)) = 1 := by
    rw [ratNatCast_mul, mul_assoc (ratNatCast a), ← mul_assoc (ratNatCast b),
        mul_comm (ratNatCast b), mul_assoc (inv (ratNatCast a)),
        mul_inv_cancel hb', mul_one, mul_inv_cancel ha']
  have hh := congrArg (fun t => inv (ratNatCast (a * b)) * t) hmul
  dsimp only at hh
  rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel hab', one_mul, mul_one] at hh
  exact hh.symm

private theorem cc_realLn_two_sub12 (K : Nat) :
    let f := realInvFrom realOne ccRealPos_one
    let M := 3 * (K + 1) - 1
    (∀ j, j < K + 1 →
      realOfRat (ratNatCast 3 * inv (ratNatCast 4)) ≤ᵣ f (gridPoint realOne ccRealTwo M (0 * (K + 1) + j))) ∧
    (∀ j, j < K + 1 →
      realOfRat (ratNatCast 3 * inv (ratNatCast 5)) ≤ᵣ f (gridPoint realOne ccRealTwo M (1 * (K + 1) + j))) := by
  have h1_43 : realOne ≤ᵣ realOfRat (ratNatCast 4 * inv (ratNatCast 3)) :=
    fun k => ⟨0, fun _ _ => by
      have h3p : (0 : FieldLeanRat) < ratNatCast 3 := ratNatCast_pos 2
      have hle : (1 : FieldLeanRat) ≤ ratNatCast 4 * inv (ratNatCast 3) := by
        have hm := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right (ratNatCast_le_mono (by decide : 3 ≤ 4)) (le_of_lt (inv_pos h3p))
        rwa [mul_inv_cancel (ne_of_gt h3p)] at hm
      exact _root_.AxiomaticCircuits.m178_rat_le_trans hle (by
        have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (ratNatCast 4 * inv (ratNatCast 3))
        rwa [add_zero] at hh)⟩
  have h43_53 : realOfRat (ratNatCast 4 * inv (ratNatCast 3)) ≤ᵣ
      realOfRat (ratNatCast 5 * inv (ratNatCast 3)) :=
    fun k => ⟨0, fun _ _ => _root_.AxiomaticCircuits.m178_rat_le_trans
      (_root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right (ratNatCast_le_mono (by decide : 4 ≤ 5)) (le_of_lt (inv_pos (ratNatCast_pos 2))))
      (by have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (ratNatCast 5 * inv (ratNatCast 3))
          rwa [add_zero] at hh)⟩
  have h53_ge1 : realOne ≤ᵣ realOfRat (ratNatCast 5 * inv (ratNatCast 3)) :=
    realLe_trans h1_43 h43_53
  let f := realInvFrom realOne ccRealPos_one
  have h21 : ratNatCast 2 - (1 : FieldLeanRat) = 1 := by
    rw [← _root_.AxiomaticCircuits.ratNatCast_one, show (2 : Nat) = 1 + 1 by decide, ratNatCast_add,
        add_sub_cancel]
  let M := 3 * (K + 1) - 1
  have hM1 : M + 1 = 3 * (K + 1) := _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos (by decide) (Nat.succ_pos K))
  refine ⟨?_, ?_⟩
  · intro j hj
    have hidx : 0 * (K + 1) + j ≤ K + 1 := by rw [Nat.zero_mul, Nat.zero_add]; exact Nat.le_of_lt hj
    have hpt_le : gridPoint realOne ccRealTwo M (0 * (K + 1) + j) ≤ᵣ
        realOfRat (ratNatCast 4 * inv (ratNatCast 3)) := by
      intro q; refine ⟨0, fun _ _ => ?_⟩
      change (1 : FieldLeanRat) + ratNatCast (0 * (K + 1) + j) * ((ratNatCast 2 - 1) * invSucc M) ≤
        ratNatCast 4 * inv (ratNatCast 3) + invSucc q
      rw [h21, one_mul, Nat.zero_mul, Nat.zero_add, invSucc_eq_inv, hM1, ratNatCast_mul]
      have hjm : ratNatCast j * inv (ratNatCast 3 * ratNatCast (K + 1)) ≤ inv (ratNatCast 3) := by
        have h1 := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right (ratNatCast_le_mono (Nat.le_of_lt hj))
          (le_of_lt (inv_pos (OrderedField.mul_pos (ratNatCast_pos 2) (ratNatCast_pos K))))
        have h2 : ratNatCast (K + 1) * inv (ratNatCast 3 * ratNatCast (K + 1)) = inv (ratNatCast 3) := by
          rw [mul_comm (ratNatCast 3) (ratNatCast (K + 1))]
          exact cc_mul_inv_cancel_left (ratNatCast_ne_zero K) (ratNatCast_ne_zero 2)
        exact h2 ▸ h1
      have hsum : (1 : FieldLeanRat) + inv (ratNatCast 3) = ratNatCast 4 * inv (ratNatCast 3) := by
        rw [show (4 : Nat) = 3 + 1 by decide, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one,
            add_mul, mul_inv_cancel (ratNatCast_ne_zero 2), one_mul]
      refine _root_.AxiomaticCircuits.m178_rat_le_trans (_root_.AxiomaticCircuits.m178_rat_add_le_add_left hjm 1) ?_
      rw [hsum]
      have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg q) (ratNatCast 4 * inv (ratNatCast 3))
      rwa [add_zero] at hh
    have hge1 := (gridPoint_in_interval realOne_le_two M (0 * (K + 1) + j)
      (Nat.le_trans hidx (by rw [hM1]; exact Nat.le_mul_of_pos_left _ (by decide)))).1
    have hinv43 : realOfRat (ratNatCast 3 * inv (ratNatCast 4)) ≈ᵣ
        f (realOfRat (ratNatCast 4 * inv (ratNatCast 3))) := by
      refine realEquiv_trans ?_ (realEquiv_symm (realInvFrom_eq_invPos realOne ccRealPos_one
        (⟨0, 0, fun _ _ => _root_.AxiomaticCircuits.m178_rat_le_trans (by
          change invSucc 0 ≤ (1 : FieldLeanRat)
          rw [invSucc_eq_inv, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one]; exact le_refl 1)
          (by
            have h3p : (0 : FieldLeanRat) < ratNatCast 3 := ratNatCast_pos 2
            have hm := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right (ratNatCast_le_mono (by decide : 3 ≤ 4)) (le_of_lt (inv_pos h3p))
            rwa [mul_inv_cancel (ne_of_gt h3p)] at hm)⟩) h1_43))
      intro q; refine ⟨0, fun _ _ => ?_⟩
      change ratAbs (ratNatCast 3 * inv (ratNatCast 4) - inv (ratNatCast 4 * inv (ratNatCast 3))) ≤ invSucc q
      have hmul : (ratNatCast 4 * inv (ratNatCast 3)) * (ratNatCast 3 * inv (ratNatCast 4)) = 1 := by
        rw [mul_assoc (ratNatCast 4), ← mul_assoc (inv (ratNatCast 3)),
            mul_comm (inv (ratNatCast 3)), mul_inv_cancel (ratNatCast_ne_zero 2),
            one_mul, mul_inv_cancel (ratNatCast_ne_zero 3)]
      have hh := congrArg (fun t => inv (ratNatCast 4 * inv (ratNatCast 3)) * t) hmul
      dsimp only at hh
      rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel (ne_of_gt
        (OrderedField.mul_pos (ratNatCast_pos 3) (inv_pos (ratNatCast_pos 2)))),
        one_mul, mul_one] at hh
      rw [hh, sub_self, ratAbs_zero]; exact invSucc_nonneg q
    exact realLe_congr hinv43 (realEquiv_refl _) (realInvFrom_one_le_of_le hge1 h1_43 hpt_le)
  · intro j hj
    have hidx : 1 * (K + 1) + j ≤ 2 * (K + 1) := by
      rw [Nat.succ_mul 1 (K + 1), Nat.one_mul]
      exact Nat.add_le_add_left (Nat.le_of_lt hj) _
    have hpt_le : gridPoint realOne ccRealTwo M (1 * (K + 1) + j) ≤ᵣ
        realOfRat (ratNatCast 5 * inv (ratNatCast 3)) := by
      intro q; refine ⟨0, fun _ _ => ?_⟩
      change (1 : FieldLeanRat) + ratNatCast (1 * (K + 1) + j) * ((ratNatCast 2 - 1) * invSucc M) ≤
        ratNatCast 5 * inv (ratNatCast 3) + invSucc q
      rw [h21, one_mul, invSucc_eq_inv, hM1, ratNatCast_mul]
      have hjm : ratNatCast (1 * (K + 1) + j) * inv (ratNatCast 3 * ratNatCast (K + 1)) ≤
          ratNatCast 2 * inv (ratNatCast 3) := by
        have h1 := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right (ratNatCast_le_mono hidx)
          (le_of_lt (inv_pos (OrderedField.mul_pos (ratNatCast_pos 2) (ratNatCast_pos K))))
        have h2 : ratNatCast (2 * (K + 1)) * inv (ratNatCast 3 * ratNatCast (K + 1)) =
            ratNatCast 2 * inv (ratNatCast 3) := by
          rw [ratNatCast_mul, mul_assoc (ratNatCast 2), mul_comm (ratNatCast 3) (ratNatCast (K + 1)),
              cc_mul_inv_cancel_left (ratNatCast_ne_zero K) (ratNatCast_ne_zero 2)]
        exact h2 ▸ h1
      have hsum : (1 : FieldLeanRat) + ratNatCast 2 * inv (ratNatCast 3) = ratNatCast 5 * inv (ratNatCast 3) := by
        rw [show (5 : Nat) = 3 + 2 by decide, ratNatCast_add,
            add_mul, mul_inv_cancel (ratNatCast_ne_zero 2)]
      refine _root_.AxiomaticCircuits.m178_rat_le_trans (_root_.AxiomaticCircuits.m178_rat_add_le_add_left hjm 1) ?_
      rw [hsum]
      have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg q) (ratNatCast 5 * inv (ratNatCast 3))
      rwa [add_zero] at hh
    have hge1 := (gridPoint_in_interval realOne_le_two M (1 * (K + 1) + j)
      (Nat.le_trans hidx (by rw [hM1]; exact Nat.mul_le_mul_right _ (by decide)))).1
    have hinv53 : realOfRat (ratNatCast 3 * inv (ratNatCast 5)) ≈ᵣ
        f (realOfRat (ratNatCast 5 * inv (ratNatCast 3))) := by
      refine realEquiv_trans ?_ (realEquiv_symm (realInvFrom_eq_invPos realOne ccRealPos_one
        (⟨0, 0, fun _ _ => _root_.AxiomaticCircuits.m178_rat_le_trans (by
          change invSucc 0 ≤ (1 : FieldLeanRat)
          rw [invSucc_eq_inv, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one]; exact le_refl 1)
          (by
            have h3p : (0 : FieldLeanRat) < ratNatCast 3 := ratNatCast_pos 2
            have hm := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right (ratNatCast_le_mono (by decide : 3 ≤ 5)) (le_of_lt (inv_pos h3p))
            rwa [mul_inv_cancel (ne_of_gt h3p)] at hm)⟩) h53_ge1))
      intro q; refine ⟨0, fun _ _ => ?_⟩
      change ratAbs (ratNatCast 3 * inv (ratNatCast 5) - inv (ratNatCast 5 * inv (ratNatCast 3))) ≤ invSucc q
      have hmul : (ratNatCast 5 * inv (ratNatCast 3)) * (ratNatCast 3 * inv (ratNatCast 5)) = 1 := by
        rw [mul_assoc (ratNatCast 5), ← mul_assoc (inv (ratNatCast 3)),
            mul_comm (inv (ratNatCast 3)), mul_inv_cancel (ratNatCast_ne_zero 2),
            one_mul, mul_inv_cancel (ratNatCast_ne_zero 4)]
      have hh := congrArg (fun t => inv (ratNatCast 5 * inv (ratNatCast 3)) * t) hmul
      dsimp only at hh
      rw [← mul_assoc, mul_comm (inv _), mul_inv_cancel (ne_of_gt
        (OrderedField.mul_pos (ratNatCast_pos 4) (inv_pos (ratNatCast_pos 2)))),
        one_mul, mul_one] at hh
      rw [hh, sub_self, ratAbs_zero]; exact invSucc_nonneg q
    exact realLe_congr hinv53 (realEquiv_refl _) (realInvFrom_one_le_of_le hge1 h53_ge1 hpt_le)

private theorem cc_realLn_two_lower_N (K : Nat) :
    realOfRat (ratNatCast 7 * inv (ratNatCast 12)) ≤ᵣ
      riemannSum (realInvFrom realOne ccRealPos_one) realOne ccRealTwo (3 * (K + 1) - 1) := by
  let f := realInvFrom realOne ccRealPos_one
  have h21 : ratNatCast 2 - (1 : FieldLeanRat) = 1 := by
    rw [← _root_.AxiomaticCircuits.ratNatCast_one, show (2 : Nat) = 1 + 1 by decide, ratNatCast_add,
        add_sub_cancel]
  let M := 3 * (K + 1) - 1
  have hM1 : M + 1 = 3 * (K + 1) := _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos (by decide) (Nat.succ_pos K))
  have hblk := realSum_blocks (fun t => f (gridPoint realOne ccRealTwo M t)) (K + 1) 3
  rw [← hM1] at hblk
  have hsub1 := (cc_realLn_two_sub12 K).1
  have hsub2 := (cc_realLn_two_sub12 K).2
  have hsub3 : ∀ j, j < K + 1 →
      realOfRat (inv (ratNatCast 2)) ≤ᵣ f (gridPoint realOne ccRealTwo M (2 * (K + 1) + j)) := by
    intro j hj
    have hidx : 2 * (K + 1) + j ≤ M + 1 := by
      rw [hM1, Nat.succ_mul 2 (K + 1)]
      exact Nat.add_le_add_left (Nat.le_of_lt hj) _
    have hi := gridPoint_in_interval realOne_le_two M (2 * (K + 1) + j) hidx
    have hinv2 : realOfRat (inv (ratNatCast 2)) ≈ᵣ f ccRealTwo := by
      refine realEquiv_trans ?_ (realEquiv_symm (realInvFrom_eq_invPos realOne ccRealPos_one
        (⟨0, 0, fun _ _ => _root_.AxiomaticCircuits.m178_rat_le_trans (by
          change invSucc 0 ≤ (1 : FieldLeanRat)
          rw [invSucc_eq_inv, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one]; exact le_refl 1)
          (by rw [← _root_.AxiomaticCircuits.ratNatCast_one]; exact ratNatCast_le_mono (by decide : 1 ≤ 2))⟩) realOne_le_two))
      intro q; refine ⟨0, fun _ _ => ?_⟩
      change ratAbs (inv (ratNatCast 2) - inv (ratNatCast 2)) ≤ invSucc q
      rw [sub_self, ratAbs_zero]; exact invSucc_nonneg q
    exact realLe_congr hinv2 (realEquiv_refl _) (realInvFrom_one_le_of_le hi.1 realOne_le_two hi.2)
  have hs1 : realMul (realOfNat (K + 1)) (realOfRat (ratNatCast 3 * inv (ratNatCast 4))) ≤ᵣ
      realSum (fun j => f (gridPoint realOne ccRealTwo M (0 * (K + 1) + j))) (K + 1) :=
    realLe_congr (realSum_const _ (K + 1)) (realEquiv_refl _) (realSum_le_sum_lt (K + 1) hsub1)
  have hs2 : realMul (realOfNat (K + 1)) (realOfRat (ratNatCast 3 * inv (ratNatCast 5))) ≤ᵣ
      realSum (fun j => f (gridPoint realOne ccRealTwo M (1 * (K + 1) + j))) (K + 1) :=
    realLe_congr (realSum_const _ (K + 1)) (realEquiv_refl _) (realSum_le_sum_lt (K + 1) hsub2)
  have hs3 : realMul (realOfNat (K + 1)) (realOfRat (inv (ratNatCast 2))) ≤ᵣ
      realSum (fun j => f (gridPoint realOne ccRealTwo M (2 * (K + 1) + j))) (K + 1) :=
    realLe_congr (realSum_const _ (K + 1)) (realEquiv_refl _) (realSum_le_sum_lt (K + 1) hsub3)
  have htotal : realAdd (realAdd (realMul (realOfNat (K + 1)) (realOfRat (ratNatCast 3 * inv (ratNatCast 4))))
                                 (realMul (realOfNat (K + 1)) (realOfRat (ratNatCast 3 * inv (ratNatCast 5)))))
                        (realMul (realOfNat (K + 1)) (realOfRat (inv (ratNatCast 2)))) ≤ᵣ
      realSum (fun t => f (gridPoint realOne ccRealTwo M t)) (M + 1) := by
    refine realLe_congr (realEquiv_refl _) (realEquiv_symm hblk) ?_
    change _ ≤ᵣ realAdd (realAdd (realAdd realZero _) _) _
    have h00 : realSum (fun j => f (gridPoint realOne ccRealTwo M (0 * (K + 1) + j))) (K + 1) ≈ᵣ
        realAdd realZero (realSum (fun j => f (gridPoint realOne ccRealTwo M (0 * (K + 1) + j))) (K + 1)) :=
      realEquiv_symm (realEquiv_trans (realAdd_comm _ _) (realAdd_zero _))
    exact realAdd_le_add (realAdd_le_add (realLe_congr (realEquiv_refl _) h00 hs1) hs2) hs3
  have hmul_step := realMul_le_mul_of_nonneg_right (stepSize_nonneg realOne_le_two M) htotal
  refine realLe_trans ?_ hmul_step
  intro q; refine ⟨0, fun _ _ => ?_⟩
  have h37 : ratNatCast 7 * inv (ratNatCast 12) ≤
      ((ratNatCast (K + 1) * (ratNatCast 3 * inv (ratNatCast 4)) +
        ratNatCast (K + 1) * (ratNatCast 3 * inv (ratNatCast 5))) +
        ratNatCast (K + 1) * inv (ratNatCast 2)) * ((ratNatCast 2 - 1) * invSucc M) := by
    rw [h21, one_mul, invSucc_eq_inv, hM1, ratNatCast_mul, add_mul, add_mul]
    have h_13 : ratNatCast (K + 1) * inv (ratNatCast 3 * ratNatCast (K + 1)) = inv (ratNatCast 3) := by
      rw [mul_comm (ratNatCast 3) (ratNatCast (K + 1))]
      exact cc_mul_inv_cancel_left (ratNatCast_ne_zero K) (ratNatCast_ne_zero 2)
    have hcancel3 : ∀ r : FieldLeanRat,
        (ratNatCast (K + 1) * (ratNatCast 3 * r)) * inv (ratNatCast 3 * ratNatCast (K + 1)) = r := by
      intro r
      have h1 : (ratNatCast (K + 1) * (ratNatCast 3 * r)) * inv (ratNatCast 3 * ratNatCast (K + 1)) =
          (ratNatCast 3 * (ratNatCast (K + 1) * inv (ratNatCast 3 * ratNatCast (K + 1)))) * r := by
        rw [mul_comm (ratNatCast 3) r, ← mul_assoc (ratNatCast (K + 1)) r,
            mul_comm (ratNatCast (K + 1)) r, mul_assoc r,
            mul_comm (ratNatCast (K + 1)) (ratNatCast 3),
            mul_assoc r, mul_comm r, mul_assoc (ratNatCast 3)]
      rw [h1, h_13, mul_inv_cancel (ratNatCast_ne_zero 2), one_mul]
    have h_6 : (ratNatCast (K + 1) * inv (ratNatCast 2)) *
        inv (ratNatCast 3 * ratNatCast (K + 1)) = inv (ratNatCast 6) := by
      rw [mul_comm (ratNatCast (K + 1)), mul_assoc, h_13,
          show (6 : Nat) = 2 * 3 by decide,
          cc_inv_ratNat_mul 2 3 (by decide) (by decide)]
    rw [hcancel3 _, hcancel3 _, h_6]
    exact rat_37_60_ge_7_12
  exact _root_.AxiomaticCircuits.m178_rat_le_trans h37 (by
    have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg q)
      (((ratNatCast (K + 1) * (ratNatCast 3 * inv (ratNatCast 4)) +
         ratNatCast (K + 1) * (ratNatCast 3 * inv (ratNatCast 5))) +
         ratNatCast (K + 1) * inv (ratNatCast 2)) * ((ratNatCast 2 - 1) * invSucc M))
    rwa [add_zero] at hh)

/-- **`ln(2) ≥ 7/12`**: proved from the 3-step right-endpoint Riemann lower bound
    `(1/3) · (3/4 + 3/5 + 1/2) = 1/4 + 1/5 + 1/6 = 37/60 ≥ 7/12 = 35/60`. -/
theorem realLn_two_ge_7_12 :
    realOfRat (ratNatCast 7 * inv (ratNatCast 12)) ≤ᵣ realLn ccRealTwo realOne_le_two := by
  let f := realInvFrom realOne ccRealPos_one
  have huc := realInvFrom_uniformlyContinuousOn realOne ccRealPos_one realOne ccRealTwo (realLe_refl realOne)
  have hlower_N := cc_realLn_two_lower_N
  intro k
  let k2 := 2 * k + 1
  let w_12 := fun m => (ccRealPos_one.idx + 1) * (ccRealPos_one.idx + 1) * (m + 1) - 1
  let K := natMax (integralModulus realOne ccRealTwo w_12 (realBound (realSub ccRealTwo realOne) * (2 * (4 * k2 + 3) + 2) - 1)) (4 * k2 + 3)
  let N := 3 * (K + 1) - 1
  have hKN : K ≤ N := by
    have hM1 : N + 1 = 3 * (K + 1) := _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos (by decide) (Nat.succ_pos K))
    have hle : K + 1 ≤ 3 * (K + 1) := by
      have hh := Nat.mul_le_mul_right (K + 1) (by decide : 1 ≤ 3)
      rwa [Nat.one_mul] at hh
    rw [← hM1] at hle
    exact Nat.le_of_succ_le_succ hle
  have htd := constructiveIntegral_tendsto realOne_le_two huc k2 N hKN
  have hlo := hlower_N K
  let q := 4 * k + 3
  obtain ⟨N1, hN1⟩ := hlo q
  obtain ⟨N2, hN2⟩ := htd q
  refine ⟨natMax N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (le_natMax_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (le_natMax_right _ _) hn)
  have h2' := (ratAbs_le_iff.mp h2).2
  have hstep1 : (riemannSum f realOne ccRealTwo N).seq n ≤
      (realLn ccRealTwo realOne_le_two).seq n + (invSucc k2 + invSucc q) := by
    have hh := cc_add_le_add_right h2' ((realLn ccRealTwo realOne_le_two).seq n)
    change ((riemannSum f realOne ccRealTwo N).seq n - (realLn ccRealTwo realOne_le_two).seq n) +
      (realLn ccRealTwo realOne_le_two).seq n ≤
      (invSucc k2 + invSucc q) + (realLn ccRealTwo realOne_le_two).seq n at hh
    rwa [sub_add_cancel, add_comm (invSucc k2 + invSucc q)] at hh
  have hsum : (realOfRat (ratNatCast 7 * inv (ratNatCast 12))).seq n ≤
      (realLn ccRealTwo realOne_le_two).seq n + ((invSucc k2 + invSucc q) + invSucc q) := by
    have hh := _root_.AxiomaticCircuits.m178_rat_le_trans h1 (cc_add_le_add_right hstep1 (invSucc q))
    rwa [add_assoc] at hh
  have heps : (invSucc k2 + invSucc q) + invSucc q = invSucc k := by
    rw [add_assoc, show q = 2 * k2 + 1 by
          dsimp only [q, k2]
          rw [Nat.mul_add, Nat.mul_one, ← _root_.FieldLean.Core.uNat_mul_assoc_aux, show 2 * 2 = 4 by decide],
        invSucc_add_invSucc_eq k2, invSucc_add_invSucc_eq k]
  rwa [heps] at hsum

private theorem cc_rat_le_seq_of_realLe (r : FieldLeanRat) (y : CauchyReal)
    (h : realOfRat r ≤ᵣ y) (k : Nat) :
    ∀ n, y.mod (2 * k + 1) ≤ n → r ≤ y.seq n + invSucc k := by
  intro n hn
  obtain ⟨N, hN⟩ := h (2 * k + 1)
  let m := natMax N n
  have h1 : r ≤ y.seq m + invSucc (2 * k + 1) := hN m (le_natMax_left N n)
  have h2 : ratAbs (y.seq m - y.seq n) ≤ invSucc (2 * k + 1) :=
    y.cauchy (2 * k + 1) m n (Nat.le_trans hn (le_natMax_right N n)) hn
  have h2' : y.seq m - y.seq n ≤ invSucc (2 * k + 1) := (ratAbs_le_iff.mp h2).2
  have h3 : y.seq m ≤ y.seq n + invSucc (2 * k + 1) := by
    have hh := cc_add_le_add_right h2' (y.seq n)
    rwa [sub_add_cancel, add_comm (invSucc _)] at hh
  have h4 := _root_.AxiomaticCircuits.m178_rat_le_trans h1 (cc_add_le_add_right h3 (invSucc (2 * k + 1)))
  rwa [add_assoc, invSucc_add_invSucc_eq k] at h4

/-- **`ln(2) > 1/2`** strictly, via `7/12 - 1/2 = 1/12` and `realLn_two_ge_7_12`. -/
def realLn_two_gt_half :
    realOfRat (inv (ratNatCast 2)) <ᵣ realLn ccRealTwo realOne_le_two := by
  refine ⟨23, (realLn ccRealTwo realOne_le_two).mod (2 * 23 + 1), fun n hn => ?_⟩
  have h1 := cc_rat_le_seq_of_realLe (ratNatCast 7 * inv (ratNatCast 12))
    (realLn ccRealTwo realOne_le_two) realLn_two_ge_7_12 23 n hn
  have hdiff : inv (ratNatCast 2) + inv (ratNatCast 12) = ratNatCast 7 * inv (ratNatCast 12) := by
    have h6 : inv (ratNatCast 2) = ratNatCast 6 * inv (ratNatCast 12) := by
      have heq : ratNatCast 2 * (ratNatCast 6 * inv (ratNatCast 12)) = 1 := by
        rw [← mul_assoc, ← ratNatCast_mul, mul_inv_cancel (ratNatCast_ne_zero 11)]
      have hh := congrArg (fun t => inv (ratNatCast 2) * t) heq
      dsimp only at hh
      rw [← mul_assoc, mul_comm (inv (ratNatCast 2)), mul_inv_cancel (ratNatCast_ne_zero 1),
          one_mul, mul_one] at hh
      exact hh.symm
    rw [h6, show (7 : Nat) = 6 + 1 by decide, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one, add_mul, one_mul]
  have hhalf : invSucc 23 + invSucc 23 = invSucc 11 := invSucc_add_invSucc_eq 11
  have h12 : inv (ratNatCast 12) = invSucc 11 := (invSucc_eq_inv 11).symm
  have hle : (inv (ratNatCast 2) + invSucc 23) + invSucc 23 ≤
      (realLn ccRealTwo realOne_le_two).seq n + invSucc 23 := by
    rw [add_assoc, hhalf, ← h12, hdiff]
    exact h1
  have hh := cc_add_le_add_right hle (-invSucc 23)
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at hh
  have hh2 := cc_add_le_add_right hh (-(inv (ratNatCast 2)))
  change invSucc 23 ≤ (realLn ccRealTwo realOne_le_two).seq n + -(inv (ratNatCast 2))
  rwa [add_comm (inv (ratNatCast 2)), add_assoc, add_neg_cancel, add_zero] at hh2

def realLn_two_pos : RealPos (realLn ccRealTwo realOne_le_two) :=
  let h := realLn_two_gt_half
  ⟨h.idx, h.start, fun n hn => by
    have h1 := h.bound n hn
    have hnn : (0 : FieldLeanRat) ≤ inv (ratNatCast 2) := le_of_lt (inv_pos (ratNatCast_pos 1))
    have hh := cc_add_le_add_right h1 (inv (ratNatCast 2))
    change invSucc h.idx + inv (ratNatCast 2) ≤
      ((realLn ccRealTwo realOne_le_two).seq n + -(inv (ratNatCast 2))) + inv (ratNatCast 2) at hh
    rw [add_assoc, neg_add_cancel, add_zero] at hh
    exact _root_.AxiomaticCircuits.m178_rat_le_trans (by
      have h0 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left hnn (invSucc h.idx); rwa [add_zero] at h0) hh⟩

private def cc_realPos_mul {x y : CauchyReal} (hx : RealPos x) (hy : RealPos y) :
    RealPos (realMul x y) :=
  ⟨(hx.idx + 1) * (hy.idx + 1) - 1, natMax hx.start hy.start, fun n hn => by
    have h1 := hx.bound n (Nat.le_trans (le_natMax_left _ _) hn)
    have h2 := hy.bound n (Nat.le_trans (le_natMax_right _ _) hn)
    have hpos : (0 : FieldLeanRat) ≤ invSucc hx.idx := invSucc_nonneg hx.idx
    have hy0 : (0 : FieldLeanRat) ≤ y.seq n := _root_.AxiomaticCircuits.m178_rat_le_trans (invSucc_nonneg hy.idx) h2
    have hprod := _root_.AxiomaticCircuits.m178_rat_le_trans (_root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left h2 hpos)
      (_root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right h1 hy0)
    have heq : invSucc ((hx.idx + 1) * (hy.idx + 1) - 1) = invSucc hx.idx * invSucc hy.idx := by
      rw [invSucc_eq_inv, invSucc_eq_inv, invSucc_eq_inv,
          _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)),
          cc_inv_ratNat_mul (hx.idx + 1) (hy.idx + 1) (cc_nat_succ_ne_zero _) (cc_nat_succ_ne_zero _)]
    rwa [heq]⟩

private theorem cc_scale_grid_rat (a b c d : FieldLeanRat) :
    a + (a * c * b - a * c) * d = a + (a * b - a) * d * c := by
  have h1 : a * c * b - a * c = (a * b - a) * c := by
    rw [sub_mul, mul_assoc a c b, mul_comm c b, ← mul_assoc a b c]
  rw [h1, mul_assoc (a * b - a) c d, mul_comm c d, ← mul_assoc (a * b - a) d c]

private theorem cc_realInvPos_mul_cancel {x y : CauchyReal}
    (hx : RealPos x) (hy : RealPos y) :
    realMul (realInvPos (realMul x y) (cc_realPos_mul hx hy)) x ≈ᵣ realInvPos y hy := by
  let pProd := cc_realPos_mul hx hy
  have hmul_a : realMul (realMul (realInvPos (realMul x y) pProd) x) y ≈ᵣ realOne :=
    realEquiv_trans (realMul_assoc _ _ _)
      (realEquiv_trans (realMul_comm _ _)
        (realMul_invPos_cancel (realMul x y) pProd))
  exact realEquiv_trans
    (realEquiv_symm (realEquiv_trans (realMul_congr (realEquiv_refl _)
      (realMul_invPos_cancel y hy)) (realMul_one _)))
    (realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
      (realEquiv_trans (realMul_congr hmul_a (realEquiv_refl _)) (realOne_mul _)))

private theorem cc_realLn_scale_grid (a b : CauchyReal) (N i : Nat) :
    gridPoint a (realMul a b) N i ≈ᵣ realMul a (gridPoint realOne b N i) := by
  unfold gridPoint stepSize
  intro q; refine ⟨0, fun n _ => ?_⟩
  change ratAbs ((a.seq n + ratNatCast i * ((a.seq n * b.seq n - a.seq n) * invSucc N)) -
    a.seq n * (1 + ratNatCast i * ((b.seq n - 1) * invSucc N))) ≤ invSucc q
  have h1 : a.seq n * (1 + ratNatCast i * ((b.seq n - 1) * invSucc N)) =
      a.seq n + ratNatCast i * ((a.seq n * b.seq n - a.seq n) * invSucc N) := by
    rw [mul_add, mul_one, ← mul_assoc (a.seq n) (ratNatCast i),
        mul_comm (a.seq n) (ratNatCast i), mul_assoc (ratNatCast i) (a.seq n),
        ← mul_assoc (a.seq n) (b.seq n - 1), cc_mul_sub_expand, mul_one]
  rw [h1, sub_self, ratAbs_zero]; exact invSucc_nonneg q

private theorem cc_realLn_scale_step (a b : CauchyReal) (N : Nat) :
    stepSize a (realMul a b) N ≈ᵣ realMul a (stepSize realOne b N) := by
  unfold stepSize
  intro q; refine ⟨0, fun n _ => ?_⟩
  change ratAbs (((a.seq n * b.seq n - a.seq n) * invSucc N) -
    a.seq n * ((b.seq n - 1) * invSucc N)) ≤ invSucc q
  have h1 : a.seq n * ((b.seq n - 1) * invSucc N) = (a.seq n * b.seq n - a.seq n) * invSucc N := by
    rw [← mul_assoc, cc_mul_sub_expand, mul_one]
  rw [h1, sub_self, ratAbs_zero]; exact invSucc_nonneg q

private theorem cc_realLn_scale_term (a b : CauchyReal) (ha : realOne ≤ᵣ a) (hb : realOne ≤ᵣ b)
    (N i : Nat) (hi : i < N + 1) :
    realMul a (realInvFrom realOne ccRealPos_one (gridPoint a (realMul a b) N i)) ≈ᵣ
      realInvFrom realOne ccRealPos_one (gridPoint realOne b N i) := by
  have hab_le : a ≤ᵣ realMul a b :=
    realLe_trans (realLe_of_equiv (realEquiv_symm (realMul_one a)))
      (realMul_le_mul_of_nonneg_left (realLe_trans _root_.AxiomaticCircuits.shared_754_realZero_le_one ha) hb)
  have hgp1 := (gridPoint_in_interval hb N i (Nat.le_of_lt hi)).1
  have hgp_a := realLe_trans ha (gridPoint_in_interval hab_le N i (Nat.le_of_lt hi)).1
  let mA := ccRealMax realOne a
  let mG := ccRealMax realOne (gridPoint realOne b N i)
  let pA := ccRealMaxPos realOne ccRealPos_one a
  let pG := ccRealMaxPos realOne ccRealPos_one (gridPoint realOne b N i)
  have heq_arg : ccRealMax realOne (gridPoint a (realMul a b) N i) ≈ᵣ realMul mA mG :=
    realEquiv_trans (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hgp_a)
      (realEquiv_trans (cc_realLn_scale_grid a b N i)
        (realMul_congr (realEquiv_symm (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right ha))
                       (realEquiv_symm (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hgp1))))
  have heq_inv : realInvFrom realOne ccRealPos_one (gridPoint a (realMul a b) N i) ≈ᵣ
      realInvPos (realMul mA mG) (cc_realPos_mul pA pG) :=
    _root_.AxiomaticCircuits.realInvPos_congr _ (cc_realPos_mul pA pG) heq_arg
  exact realEquiv_trans
    (realMul_comm a _)
    (realEquiv_trans
      (realMul_congr heq_inv (realEquiv_symm (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right ha)))
      (cc_realInvPos_mul_cancel pA pG))

private theorem cc_realSum_congr_lt {g₁ g₂ : Nat → CauchyReal} :
    ∀ n, (∀ i, i < n → g₁ i ≈ᵣ g₂ i) → realSum g₁ n ≈ᵣ realSum g₂ n
  | 0, _ => realEquiv_refl realZero
  | n + 1, h =>
    realAdd_congr
      (cc_realSum_congr_lt n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

private theorem cc_riemannSum_scale_of_term (f : CauchyReal → CauchyReal)
    (a b : CauchyReal) (N : Nat)
    (hterm : ∀ i, i < N + 1 →
      realMul a (f (gridPoint a (realMul a b) N i)) ≈ᵣ f (gridPoint realOne b N i)) :
    riemannSum f a (realMul a b) N ≈ᵣ riemannSum f realOne b N := by
  let g_ab := fun i => f (gridPoint a (realMul a b) N i)
  let g_1b := fun i => f (gridPoint realOne b N i)
  let s_ab := realSum g_ab (N + 1)
  let s_1b := realSum g_1b (N + 1)
  have h1 : realMul s_ab (stepSize a (realMul a b) N) ≈ᵣ
      realMul s_ab (realMul a (stepSize realOne b N)) :=
    realMul_congr (realEquiv_refl s_ab) (cc_realLn_scale_step a b N)
  have h2 : realMul s_ab (realMul a (stepSize realOne b N)) ≈ᵣ
      realMul (realMul a s_ab) (stepSize realOne b N) :=
    realEquiv_trans (realEquiv_symm (realMul_assoc s_ab a (stepSize realOne b N)))
      (realMul_congr (realMul_comm s_ab a) (realEquiv_refl _))
  have h3 : realMul a s_ab ≈ᵣ s_1b :=
    realEquiv_trans (realEquiv_symm (realSum_mul_left a g_ab (N + 1)))
      (cc_realSum_congr_lt (N + 1) hterm)
  exact realEquiv_trans h1 (realEquiv_trans h2 (realMul_congr h3 (realEquiv_refl _)))

/-- Scaling invariance of the logarithm Riemann sum:
    `riemannSum (1/t) a (a·b) N ≈ᵣ riemannSum (1/t) 1 b N`. -/
theorem realLn_scale_riemannSum (a b : CauchyReal) (ha : realOne ≤ᵣ a) (hb : realOne ≤ᵣ b) (N : Nat) :
    riemannSum (realInvFrom realOne ccRealPos_one) a (realMul a b) N ≈ᵣ
      riemannSum (realInvFrom realOne ccRealPos_one) realOne b N :=
  cc_riemannSum_scale_of_term (realInvFrom realOne ccRealPos_one) a b N
    (cc_realLn_scale_term a b ha hb N)

/-- **Scaling Invariance of the Constructive Logarithm Integral**:
    `∫_a^{a·b} (1/t) dt ≈ᵣ ln(b)` for all `a ≥ᵣ 1`, `b ≥ᵣ 1`. -/
theorem realLn_scale_integral (a b : CauchyReal) (ha : realOne ≤ᵣ a) (hb : realOne ≤ᵣ b) :
    constructiveIntegral (realInvFrom realOne ccRealPos_one) a (realMul a b)
      (realLe_trans (realLe_of_equiv (realEquiv_symm (realMul_one a)))
        (realMul_le_mul_of_nonneg_left (realLe_trans _root_.AxiomaticCircuits.shared_754_realZero_le_one ha) hb))
      (realInvFrom_uniformlyContinuousOn realOne ccRealPos_one a (realMul a b) ha) ≈ᵣ
    realLn b hb := by
  unfold realLn
  let f := realInvFrom realOne ccRealPos_one
  let hab : a ≤ᵣ realMul a b :=
    realLe_trans (realLe_of_equiv (realEquiv_symm (realMul_one a)))
      (realMul_le_mul_of_nonneg_left (realLe_trans _root_.AxiomaticCircuits.shared_754_realZero_le_one ha) hb)
  let w_ab := fun k => (ccRealPos_one.idx + 1) * (ccRealPos_one.idx + 1) * (k + 1) - 1
  let huc_ab := realInvFrom_uniformlyContinuousOn realOne ccRealPos_one a (realMul a b) ha
  let huc_1b := realInvFrom_uniformlyContinuousOn realOne ccRealPos_one realOne b (realLe_refl realOne)
  refine realEquiv_of_tendsto (s := riemannSum f a (realMul a b))
    (fun k => ⟨natMax (integralModulus a (realMul a b) w_ab (realBound (realSub (realMul a b) a) * (2 * (4 * k + 3) + 2) - 1)) (4 * k + 3),
      fun N hN => constructiveIntegral_tendsto hab huc_ab k N hN⟩)
    (fun k => ⟨natMax (integralModulus realOne b w_ab (realBound (realSub b realOne) * (2 * (4 * k + 3) + 2) - 1)) (4 * k + 3),
      fun N hN => ?_⟩)
  have htd := constructiveIntegral_tendsto hb huc_1b k N hN
  have hsr := realLn_scale_riemannSum a b ha hb N
  exact realLe_congr (realAbs_congr (realSub_congr (realEquiv_symm hsr) (realEquiv_refl _)))
    (realEquiv_refl _) htd

/-- **Constructive Boltzmann Entropy** `S(Ω) = k_B · ln(Ω)` for `Ω ≥ᵣ 1`. -/
def boltzmannEntropy (kB : CauchyReal) (Omega : CauchyReal) (hOmega : realOne ≤ᵣ Omega) : CauchyReal :=
  realMul kB (realLn Omega hOmega)

theorem boltzmann_entropy_doubling_ge_7_12_kB (kB : CauchyReal) (hkB : realZero ≤ᵣ kB) :
    realMul kB (realOfRat (ratNatCast 7 * inv (ratNatCast 12))) ≤ᵣ
      boltzmannEntropy kB ccRealTwo realOne_le_two :=
  realMul_le_mul_of_nonneg_left hkB realLn_two_ge_7_12

theorem shared_343_cc_realLe_of_realLt {x y : CauchyReal} (h : x <ᵣ y) : x ≤ᵣ y :=
  fun k => ⟨h.start, fun n hn => by
    have h1 := h.bound n hn
    have hh := cc_add_le_add_right h1 (x.seq n)
    change invSucc h.idx + x.seq n ≤ (y.seq n + -(x.seq n)) + x.seq n at hh
    rw [add_assoc, neg_add_cancel, add_zero] at hh
    have h2 : x.seq n ≤ y.seq n :=
      _root_.AxiomaticCircuits.m178_rat_le_trans (by
        have h0 := cc_add_le_add_right (invSucc_nonneg h.idx) (x.seq n)
        rwa [zero_add] at h0) hh
    exact _root_.AxiomaticCircuits.m178_rat_le_trans h2 (by
      have h0 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (y.seq n)
      rwa [add_zero] at h0)⟩

theorem boltzmann_entropy_doubling_ge_half_kB (kB : CauchyReal) (hkB : realZero ≤ᵣ kB) :
    realMul kB (realOfRat (inv (ratNatCast 2))) ≤ᵣ
      boltzmannEntropy kB ccRealTwo realOne_le_two :=
  realMul_le_mul_of_nonneg_left hkB (_root_.AxiomaticCircuits.shared_343_cc_realLe_of_realLt realLn_two_gt_half)

private theorem cc_scale_uc_of_uc (C_th : CauchyReal) {f : CauchyReal → CauchyReal}
    {a b : CauchyReal} {ω : Nat → Nat} (hf : UniformlyContinuousOn f a b ω) :
    UniformlyContinuousOn (fun t => realMul C_th (f t)) a b
      (fun k => ω (realBound C_th * (k + 1) - 1)) := by
  intro k x y hx1 hx2 hy1 hy2 hxy
  have hBpos : 0 < realBound C_th := realBound_pos C_th
  have hdiff : realSub (realMul C_th (f y)) (realMul C_th (f x)) ≈ᵣ
      realMul C_th (realSub (f y) (f x)) :=
    fun q => ⟨0, fun n _ => by
      change ratAbs ((C_th.seq n * (f y).seq n - C_th.seq n * (f x).seq n) -
        C_th.seq n * ((f y).seq n - (f x).seq n)) ≤ invSucc q
      rw [cc_mul_sub_expand, sub_self, ratAbs_zero]; exact invSucc_nonneg q⟩
  have hfx := hf (realBound C_th * (k + 1) - 1) x y hx1 hx2 hy1 hy2 hxy
  have hmul := realMul_le_mul_of_nonneg
    (realAbs_nonneg C_th) (realOfRat_invSucc_nonneg (realBound C_th * (k + 1) - 1))
    (realAbs_le_realBound C_th) hfx
  exact realLe_congr
    (realEquiv_symm (realEquiv_trans (realAbs_congr hdiff) (realAbs_mul C_th (realSub (f y) (f x)))))
    (realOfNat_mul_invSucc_cancel (realBound C_th) hBpos k)
    hmul

/-- **Constructive Clausius Entropy Scaling**:
    `∫_{T_i}^{T_i · r} (C_th / T) dT ≈ᵣ C_th · ln(r)` for `C_th`, `T_i ≥ᵣ 1`, `r ≥ᵣ 1`. -/
theorem clausius_integral_scale (C_th Ti r : CauchyReal) (hTi : realOne ≤ᵣ Ti) (hr : realOne ≤ᵣ r) :
    constructiveIntegral (fun T => realMul C_th (realInvFrom realOne ccRealPos_one T))
      Ti (realMul Ti r)
      (realLe_trans (realLe_of_equiv (realEquiv_symm (realMul_one Ti)))
        (realMul_le_mul_of_nonneg_left (realLe_trans _root_.AxiomaticCircuits.shared_754_realZero_le_one hTi) hr))
      (cc_scale_uc_of_uc C_th (realInvFrom_uniformlyContinuousOn realOne ccRealPos_one Ti (realMul Ti r) hTi)) ≈ᵣ
    realMul C_th (realLn r hr) := by
  let hTi_r : Ti ≤ᵣ realMul Ti r :=
    realLe_trans (realLe_of_equiv (realEquiv_symm (realMul_one Ti)))
      (realMul_le_mul_of_nonneg_left (realLe_trans _root_.AxiomaticCircuits.shared_754_realZero_le_one hTi) hr)
  let huc := realInvFrom_uniformlyContinuousOn realOne ccRealPos_one Ti (realMul Ti r) hTi
  have hsc := constructiveIntegral_scale C_th hTi_r huc (cc_scale_uc_of_uc C_th huc)
  exact realEquiv_trans hsc (realMul_congr (realEquiv_refl C_th) (realLn_scale_integral Ti r hTi hr))

/-! ## Section 4b: Constructive Cast Bridge Helper -/



/-! ## Section 4a2: Full Positive-Ray Logarithm `realLnPos`, Gibbs Inequality & FTC Instantiation -/

private theorem cc_le_antisymm {a b : FieldLeanRat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases (le_iff_lt_or_eq a b).mp h1 with
  | inl hlt1 =>
    cases (le_iff_lt_or_eq b a).mp h2 with
    | inl hlt2 => exact False.elim (OrderedField.lt_irrefl a (OrderedField.lt_trans hlt1 hlt2))
    | inr heq2 => exact heq2.symm
  | inr heq1 => exact heq1

private theorem cc_lt_of_not_le {a b : FieldLeanRat} (h : ¬ a ≤ b) : b < a := by
  cases OrderedField.lt_trichotomy b a with
  | inl hlt => exact hlt
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (h ((le_iff_lt_or_eq a b).mpr (Or.inr heq.symm)))
    | inr hgt => exact False.elim (h ((le_iff_lt_or_eq a b).mpr (Or.inl hgt)))

theorem _root_.AxiomaticCircuits.m178_rat_inv_inv {a : FieldLeanRat} (ha : a ≠ 0) : inv (inv a) = a := by
  have hinv_ne : inv a ≠ 0 := by
    intro h0
    have h1 : a * inv a = 1 := mul_inv_cancel ha
    rw [h0, mul_zero] at h1
    have h01 : (0 : FieldLeanRat) < 1 := OrderedField.zero_lt_one
    rw [← h1] at h01
    exact OrderedField.lt_irrefl (0 : FieldLeanRat) h01
  have h2 : inv a * inv (inv a) = 1 := mul_inv_cancel hinv_ne
  have h3 := congrArg (fun t => a * t) h2
  dsimp only at h3
  rw [← mul_assoc, mul_inv_cancel ha, one_mul, mul_one] at h3
  exact h3


private theorem cc_natMax_eq_right {a b : Nat} (h : a ≤ b) : natMax a b = b := by
  unfold natMax
  exact if_pos h

/-- The reciprocal of a strictly positive `CauchyReal` is strictly positive. -/
def realInvPos_pos (x : CauchyReal) (hx : RealPos x) : RealPos (realInvPos x hx) where
  idx := realBound x - 1
  start := natMax hx.start (x.mod 0)
  bound := fun n hn => by
    have hsm : hx.start ≤ natMax hx.start n :=
      Nat.le_trans (le_natMax_left hx.start (x.mod 0))
        (Nat.le_trans hn (le_natMax_right hx.start n))
    have hcm : x.mod 0 ≤ natMax hx.start n :=
      Nat.le_trans (le_natMax_right hx.start (x.mod 0))
        (Nat.le_trans hn (le_natMax_right hx.start n))
    have hpos : 0 < x.seq (natMax hx.start n) :=
      _root_.AxiomaticCircuits.m178_rat_lt_of_lt_of_le (invSucc_pos hx.idx) (hx.bound _ hsm)
    have hub : x.seq (natMax hx.start n) ≤ ratNatCast (realBound x) :=
      _root_.AxiomaticCircuits.m178_rat_le_trans (le_ratAbs_self _) (realBound_spec x _ hcm)
    have hBpos : 0 < realBound x := realBound_pos x
    have hB_eq : (realBound x - 1) + 1 = realBound x := _root_.AxiomaticCircuits.nat_sub_add_cancel hBpos
    have hinv := _root_.AxiomaticCircuits.m178_rat_inv_le_inv hpos hub
    change invSucc (realBound x - 1) ≤ inv (x.seq (natMax hx.start n))
    rw [invSucc_eq_inv, hB_eq]
    exact hinv

private theorem cc_realMax_congr {x₁ x₂ y₁ y₂ : CauchyReal}
    (hx : x₁ ≈ᵣ x₂) (hy : y₁ ≈ᵣ y₂) : ccRealMax x₁ y₁ ≈ᵣ ccRealMax x₂ y₂ := by
  intro k
  obtain ⟨Nx, hNx⟩ := hx (2 * k + 1)
  obtain ⟨Ny, hNy⟩ := hy (2 * k + 1)
  refine ⟨natMax Nx Ny, fun n hn => ?_⟩
  have h1 := hNx n (Nat.le_trans (le_natMax_left _ _) hn)
  have h2 := hNy n (Nat.le_trans (le_natMax_right _ _) hn)
  exact _root_.AxiomaticCircuits.m178_rat_le_trans (cc_ratMax_sub_le (x₁.seq n) (y₁.seq n) (x₂.seq n) (y₂.seq n))
    (_root_.AxiomaticCircuits.m178_rat_le_trans (_root_.AxiomaticCircuits.m178_rat_add_le_add h1 h2) (by rw [invSucc_add_invSucc_eq]; exact le_refl _))

private theorem cc_realMax_eq_left {x y : CauchyReal} (hyx : y ≤ᵣ x) : ccRealMax x y ≈ᵣ x := by
  intro k
  obtain ⟨N, hN⟩ := hyx k
  refine ⟨N, fun n hn => ?_⟩
  change ratAbs (ratMax (x.seq n) (y.seq n) - x.seq n) ≤ invSucc k
  have hnn : (0 : FieldLeanRat) ≤ ratMax (x.seq n) (y.seq n) - x.seq n := by
    have hh := cc_add_le_add_right (le_ratMax_left (x.seq n) (y.seq n)) (-x.seq n)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at hh
  rw [ratAbs_of_nonneg hnn]
  have hmax : ratMax (x.seq n) (y.seq n) ≤ x.seq n + invSucc k :=
    ratMax_le_iff.mpr ⟨by
      have hh := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (x.seq n)
      rwa [add_zero] at hh, hN n hn⟩
  have hh := cc_add_le_add_right hmax (-x.seq n)
  rwa [← sub_eq_add_neg, add_comm (x.seq n), add_assoc, add_neg_cancel, add_zero] at hh

private theorem cc_realInvPos_one_eq_one : realInvPos realOne ccRealPos_one ≈ᵣ realOne :=
  fun k => ⟨0, fun _ _ => by
    change ratAbs (inv (1 : FieldLeanRat) - 1) ≤ invSucc k
    rw [_root_.AxiomaticCircuits.m178_rat_inv_one, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

private theorem cc_realInvPos_invPos (x : CauchyReal) (hx : RealPos x) :
    realInvPos (realInvPos x hx) (realInvPos_pos x hx) ≈ᵣ x := by
  let px := realInvPos_pos x hx
  intro k
  refine ⟨natMax hx.start px.start, fun n hn => ?_⟩
  have h1 : px.start ≤ n := Nat.le_trans (le_natMax_right _ _) hn
  have h2 : hx.start ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hm1 : natMax px.start n = n := cc_natMax_eq_right h1
  have hm2 : natMax hx.start n = n := cc_natMax_eq_right h2
  have hpos : (0 : FieldLeanRat) < x.seq n := _root_.AxiomaticCircuits.m178_rat_lt_of_lt_of_le (invSucc_pos hx.idx) (hx.bound n h2)
  change ratAbs (inv (inv (x.seq (natMax hx.start (natMax px.start n)))) - x.seq n) ≤ invSucc k
  rw [hm1, hm2, _root_.AxiomaticCircuits.m178_rat_inv_inv (ne_of_gt hpos), sub_self, ratAbs_zero]
  exact invSucc_nonneg k

private theorem cc_rat_max_add_inv_max_inv {q : FieldLeanRat} (hq : 0 < q) :
    ratMax 1 q + inv (ratMax 1 (inv q)) = 1 + q := by
  have h1pos : (0 : FieldLeanRat) < 1 := OrderedField.zero_lt_one
  unfold ratMax
  cases h1 : instDecidableLeFieldLeanRat 1 q with
  | isTrue hone_le_q =>
    have hinv_le_one : inv q ≤ 1 := by
      have hh := _root_.AxiomaticCircuits.m178_rat_inv_le_inv h1pos hone_le_q
      rwa [_root_.AxiomaticCircuits.m178_rat_inv_one] at hh
    cases h2 : instDecidableLeFieldLeanRat 1 (inv q) with
    | isTrue hone_le_inv =>
      have heq : inv q = 1 := cc_le_antisymm hinv_le_one hone_le_inv
      have hq1 : q = 1 := by
        have h3 : inv (inv q) = inv (1 : FieldLeanRat) := congrArg inv heq
        rw [_root_.AxiomaticCircuits.m178_rat_inv_inv (ne_of_gt hq), _root_.AxiomaticCircuits.m178_rat_inv_one] at h3
        exact h3
      change q + inv (inv q) = 1 + q
      rw [heq, _root_.AxiomaticCircuits.m178_rat_inv_one, hq1]
    | isFalse _ =>
      change q + inv 1 = 1 + q
      rw [_root_.AxiomaticCircuits.m178_rat_inv_one, add_comm]
  | isFalse hnot =>
    have hq_lt_one : q < 1 := cc_lt_of_not_le hnot
    have hone_le_inv : 1 ≤ inv q := by
      have hh := _root_.AxiomaticCircuits.m178_rat_inv_le_inv hq (le_of_lt hq_lt_one)
      rwa [_root_.AxiomaticCircuits.m178_rat_inv_one] at hh
    cases h2 : instDecidableLeFieldLeanRat 1 (inv q) with
    | isTrue _ =>
      change (1 : FieldLeanRat) + inv (inv q) = 1 + q
      rw [_root_.AxiomaticCircuits.m178_rat_inv_inv (ne_of_gt hq)]
    | isFalse h2n => exact False.elim (h2n hone_le_inv)

private theorem cc_realMax_add_inv_realMax_inv (x : CauchyReal) (hx : RealPos x) :
    realAdd (ccRealMax realOne x)
      (realInvPos (ccRealMax realOne (realInvPos x hx))
        (ccRealMaxPos realOne ccRealPos_one (realInvPos x hx))) ≈ᵣ
    realAdd realOne x := by
  intro k
  refine ⟨hx.start, fun n hn => ?_⟩
  have hpos : 0 < x.seq n := _root_.AxiomaticCircuits.m178_rat_lt_of_lt_of_le (invSucc_pos hx.idx) (hx.bound n hn)
  have hmax_n : natMax hx.start n = n := cc_natMax_eq_right hn
  have hmax0 : natMax 0 n = n := cc_natMax_eq_right (Nat.zero_le n)
  change ratAbs ((ratMax 1 (x.seq n) + inv (ratMax 1 (inv (x.seq (natMax hx.start (natMax 0 n)))))) -
    (1 + x.seq n)) ≤ invSucc k
  rw [hmax0, hmax_n, cc_rat_max_add_inv_max_inv hpos, sub_self, ratAbs_zero]
  exact invSucc_nonneg k

/-- Setoid congruence for `realLn`: `x ≈ᵣ y → realLn x hx ≈ᵣ realLn y hy`. -/
theorem realLn_congr {x y : CauchyReal} (hx : realOne ≤ᵣ x) (hy : realOne ≤ᵣ y)
    (hxy : x ≈ᵣ y) : realLn x hx ≈ᵣ realLn y hy := by
  unfold realLn
  let f := realInvFrom realOne ccRealPos_one
  exact realEquiv_of_tendsto (s := riemannSum f realOne x)
    (fun k => ⟨_, fun N hN => constructiveIntegral_tendsto hx _ k N hN⟩)
    (fun k => ⟨_, fun N hN => by
      have hstep : stepSize realOne x N ≈ᵣ stepSize realOne y N :=
        realMul_congr (realSub_congr hxy (realEquiv_refl _)) (realEquiv_refl _)
      have hgp : ∀ i, i < N + 1 →
          f (gridPoint realOne x N i) ≈ᵣ f (gridPoint realOne y N i) :=
        fun i hi => realInvFrom_congr realOne ccRealPos_one
          (gridPoint_in_interval hx N i (Nat.le_of_lt hi)).1
          (gridPoint_in_interval hy N i (Nat.le_of_lt hi)).1
          (realAdd_congr (realEquiv_refl _) (realMul_congr (realEquiv_refl _) hstep))
      have hsum : riemannSum f realOne x N ≈ᵣ riemannSum f realOne y N := by
        unfold riemannSum
        exact realMul_congr (cc_realSum_congr_lt (N + 1) hgp) hstep
      exact realLe_congr (realEquiv_symm (realAbs_congr (realSub_congr hsum (realEquiv_refl _))))
        (realEquiv_refl _) (constructiveIntegral_tendsto hy _ k N hN)⟩)

/-- **Constructive Natural Logarithm on the ENTIRE Positive Real Ray `(0, ∞)`**.
    Defined via the 100% constructive, case-split-free Bishop–Bridges formula:
    `realLnPos x hx := ln(max(1, x)) - ln(max(1, 1/x))`.
    Requires ZERO decidability assumptions and ZERO `Classical.choice`. -/
def realLnPos (x : CauchyReal) (hx : RealPos x) : CauchyReal :=
  realSub
    (realLn (ccRealMax realOne x) (cc_le_realMax_left realOne x))
    (realLn (ccRealMax realOne (realInvPos x hx)) (cc_le_realMax_left realOne (realInvPos x hx)))

/-- **`realLnPos 1 ≈ᵣ 0`**. -/
theorem realLnPos_one : realLnPos realOne ccRealPos_one ≈ᵣ realZero := by
  unfold realLnPos
  have h1 : realLn (ccRealMax realOne realOne) (cc_le_realMax_left realOne realOne) ≈ᵣ
      realLn realOne (realLe_refl realOne) :=
    realLn_congr _ _ (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right (realLe_refl realOne))
  have h2 : realLn (ccRealMax realOne (realInvPos realOne ccRealPos_one))
        (cc_le_realMax_left realOne (realInvPos realOne ccRealPos_one)) ≈ᵣ
      realLn realOne (realLe_refl realOne) :=
    realLn_congr _ _ (cc_realMax_eq_left (realLe_of_equiv cc_realInvPos_one_eq_one))
  exact realEquiv_trans (realSub_congr h1 h2) (_root_.AxiomaticCircuits.realSub_self _)

/-- Agreement on `[1, ∞)`: `realLnPos x hx ≈ᵣ realLn x hx1` for `realOne ≤ᵣ x`. -/
theorem realLnPos_eq_realLn_of_ge_one {x : CauchyReal} (hx : RealPos x)
    (hx1 : realOne ≤ᵣ x) : realLnPos x hx ≈ᵣ realLn x hx1 := by
  unfold realLnPos
  have h1 : realLn (ccRealMax realOne x) (cc_le_realMax_left realOne x) ≈ᵣ realLn x hx1 :=
    realLn_congr _ _ (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hx1)
  have hinv_le : realInvPos x hx ≤ᵣ realOne :=
    realLe_congr (realEquiv_refl _) cc_realInvPos_one_eq_one
      (cc_realInvPos_antitone ccRealPos_one hx hx1)
  have h2 : realLn (ccRealMax realOne (realInvPos x hx))
        (cc_le_realMax_left realOne (realInvPos x hx)) ≈ᵣ realZero :=
    realEquiv_trans (realLn_congr _ (realLe_refl realOne) (cc_realMax_eq_left hinv_le)) realLn_one
  exact realEquiv_trans (realSub_congr h1 h2) (realSub_zero (realLn x hx1))

/-- **Reciprocal law on all `(0, ∞)`**: `realLnPos (1/x) ≈ᵣ -realLnPos x`. -/
theorem realLnPos_inv (x : CauchyReal) (hx : RealPos x) :
    realLnPos (realInvPos x hx) (realInvPos_pos x hx) ≈ᵣ realNeg (realLnPos x hx) := by
  unfold realLnPos
  have h2 : realLn (ccRealMax realOne (realInvPos (realInvPos x hx) (realInvPos_pos x hx)))
        (cc_le_realMax_left realOne _) ≈ᵣ
      realLn (ccRealMax realOne x) (cc_le_realMax_left realOne x) :=
    realLn_congr _ _ (cc_realMax_congr (realEquiv_refl realOne) (cc_realInvPos_invPos x hx))
  refine realEquiv_trans (realSub_congr (realEquiv_refl _) h2) (fun k => ⟨0, fun n _ => ?_⟩)
  change ratAbs ((((realLn (ccRealMax realOne (realInvPos x hx)) _).seq n -
    (realLn (ccRealMax realOne x) _).seq n)) -
    (-((realLn (ccRealMax realOne x) _).seq n -
       (realLn (ccRealMax realOne (realInvPos x hx)) _).seq n))) ≤ invSucc k
  rw [sub_eq_add_neg ((realLn (ccRealMax realOne x) _).seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg,
      add_comm, ← sub_eq_add_neg, sub_self, ratAbs_zero]
  exact invSucc_nonneg k

/-- Lower bound `1 - 1/b ≤ ln(b)` for all `b ≥ᵣ 1` with positivity witness `pb : RealPos b`,
    since `1/b ≤ 1/t` on `[1, b]`. -/
theorem realLn_ge_one_sub_inv (b : CauchyReal) (hb : realOne ≤ᵣ b) (pb : RealPos b) :
    realSub realOne (realInvPos b pb) ≤ᵣ realLn b hb := by
  let invB := realInvPos b pb
  have hmono : constructiveIntegral (fun _ => invB) realOne b hb
        (const_uniformlyContinuousOn invB realOne b) ≤ᵣ
      constructiveIntegral (realInvFrom realOne ccRealPos_one) realOne b hb
        (realInvFrom_uniformlyContinuousOn realOne ccRealPos_one realOne b (realLe_refl realOne)) :=
    constructiveIntegral_mono hb _ _ (fun t _ htb => by
      have hmax_le : ccRealMax realOne t ≤ᵣ b := by
        intro k
        obtain ⟨N1, hN1⟩ := hb k
        obtain ⟨N2, hN2⟩ := htb k
        refine ⟨natMax N1 N2, fun n hn =>
          ratMax_le_iff.mpr ⟨hN1 n (Nat.le_trans (le_natMax_left _ _) hn),
                             hN2 n (Nat.le_trans (le_natMax_right _ _) hn)⟩⟩
      exact cc_realInvPos_antitone (ccRealMaxPos realOne ccRealPos_one t) pb hmax_le)
  have hconst : constructiveIntegral (fun _ => invB) realOne b hb
        (const_uniformlyContinuousOn invB realOne b) ≈ᵣ
      realSub realOne invB := by
    have h1 := constructiveIntegral_const invB realOne b hb
    have h2 : realMul invB (realSub b realOne) ≈ᵣ realSub realOne invB :=
      realEquiv_trans (fun j => ⟨0, fun n _ => by
        change ratAbs (invB.seq n * (b.seq n - 1) - (invB.seq n * b.seq n - invB.seq n)) ≤ invSucc j
        rw [cc_mul_sub_expand, mul_one, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩)
        (realSub_congr (realEquiv_trans (realMul_comm invB b) (realMul_invPos_cancel b pb))
          (realEquiv_refl invB))
    exact realEquiv_trans h1 h2
  exact realLe_congr hconst (realEquiv_refl _) hmono

/-- **Fundamental Gibbs Inequality on the ENTIRE Positive Real Ray `(0, ∞)`**:
    `realLnPos x hx ≤ᵣ x - 1` for EVERY `x > 0`, proved constructively with ZERO case-splitting
    on `x ≤ 1 ∨ 1 ≤ x` using `ln(a) ≤ a - 1`, `ln(b) ≥ 1 - 1/b`, and `a + 1/b ≈ᵣ 1 + x`. -/
theorem realLnPos_le_sub_one (x : CauchyReal) (hx : RealPos x) :
    realLnPos x hx ≤ᵣ realSub x realOne := by
  let a := ccRealMax realOne x
  let b := ccRealMax realOne (realInvPos x hx)
  have ha : realOne ≤ᵣ a := cc_le_realMax_left realOne x
  have hb : realOne ≤ᵣ b := cc_le_realMax_left realOne (realInvPos x hx)
  let pI : RealPos b := ccRealMaxPos realOne ccRealPos_one (realInvPos x hx)
  have h1 : realLn a ha ≤ᵣ realSub a realOne := realLn_le_sub_one a ha
  have h2 : realNeg (realLn b hb) ≤ᵣ realSub (realInvPos b pI) realOne := by
    have hge := realLn_ge_one_sub_inv b hb pI
    have hneg : realNeg (realLn b hb) ≤ᵣ realNeg (realSub realOne (realInvPos b pI)) :=
      fun k => by
        obtain ⟨N, hN⟩ := hge k
        refine ⟨N, fun n hn => ?_⟩
        change -(realLn b hb).seq n ≤ -(1 - (realInvPos b pI).seq n) + invSucc k
        have hNn : (1 : FieldLeanRat) - (realInvPos b pI).seq n ≤ (realLn b hb).seq n + invSucc k := hN n hn
        have hh := cc_add_le_add_right hNn (-(realLn b hb).seq n + -(1 - (realInvPos b pI).seq n))
        have hl : (1 - (realInvPos b pI).seq n) + (-(realLn b hb).seq n + -(1 - (realInvPos b pI).seq n)) =
            -(realLn b hb).seq n := by
          rw [add_comm (-(realLn b hb).seq n), ← add_assoc, add_neg_cancel, zero_add]
        have hr : ((realLn b hb).seq n + invSucc k) + (-(realLn b hb).seq n + -(1 - (realInvPos b pI).seq n)) =
            -(1 - (realInvPos b pI).seq n) + invSucc k := by
          rw [add_comm ((realLn b hb).seq n), add_assoc (invSucc k), ← add_assoc ((realLn b hb).seq n),
              add_neg_cancel, zero_add, add_comm]
        rwa [hl, hr] at hh
    exact realLe_congr (realEquiv_refl _) (fun q => ⟨0, fun n _ => by
      change ratAbs (-(1 - (realInvPos b pI).seq n) - ((realInvPos b pI).seq n - 1)) ≤ invSucc q
      have hsub_neg : -((1 : FieldLeanRat) - (realInvPos b pI).seq n) = (realInvPos b pI).seq n - 1 := by
        rw [sub_eq_add_neg (1 : FieldLeanRat), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, add_comm (-1 : FieldLeanRat), ← sub_eq_add_neg]
      rw [hsub_neg, sub_self, ratAbs_zero]
      exact invSucc_nonneg q⟩) hneg
  have hsum : realLnPos x hx ≤ᵣ realAdd (realSub a realOne) (realSub (realInvPos b pI) realOne) := by
    unfold realLnPos
    exact realLe_congr (fun q => ⟨0, fun n _ => by
      change ratAbs (((realLn a ha).seq n + -(realLn b hb).seq n) -
        ((realLn a ha).seq n - (realLn b hb).seq n)) ≤ invSucc q
      rw [← sub_eq_add_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg q⟩)
      (realEquiv_refl _) (realAdd_le_add h1 h2)
  have hrhs : realAdd (realSub a realOne) (realSub (realInvPos b pI) realOne) ≈ᵣ realSub x realOne := by
    have hs1 : realAdd (realSub a realOne) (realSub (realInvPos b pI) realOne) ≈ᵣ
        realSub (realAdd a (realInvPos b pI)) (realAdd realOne realOne) :=
      fun q => ⟨0, fun n _ => by
        change ratAbs (((a.seq n - 1) + ((realInvPos b pI).seq n - 1)) -
          ((a.seq n + (realInvPos b pI).seq n) - (1 + 1))) ≤ invSucc q
        have heq : (a.seq n - 1) + ((realInvPos b pI).seq n - 1) =
            (a.seq n + (realInvPos b pI).seq n) - (1 + 1) := by
          rw [sub_eq_add_neg (a.seq n) 1, sub_eq_add_neg ((realInvPos b pI).seq n) 1,
              sub_eq_add_neg (a.seq n + (realInvPos b pI).seq n) (1 + 1), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev,
              add_assoc (a.seq n), add_comm (-1 : FieldLeanRat), add_assoc ((realInvPos b pI).seq n),
              ← add_assoc (a.seq n)]
        rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg q⟩
    have hs2 := realSub_congr (cc_realMax_add_inv_realMax_inv x hx) (realEquiv_refl (realAdd realOne realOne))
    have hs3 : realSub (realAdd realOne x) (realAdd realOne realOne) ≈ᵣ realSub x realOne :=
      fun q => ⟨0, fun n _ => by
        change ratAbs (((1 + x.seq n) - (1 + 1)) - (x.seq n - 1)) ≤ invSucc q
        have heq : (1 + x.seq n) - (1 + 1) = x.seq n - 1 := by
          rw [sub_eq_add_neg, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, add_comm (1 : FieldLeanRat) (x.seq n),
              add_assoc (x.seq n), ← add_assoc (1 : FieldLeanRat), add_neg_cancel, zero_add,
              ← sub_eq_add_neg]
        rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg q⟩
    exact realEquiv_trans hs1 (realEquiv_trans hs2 hs3)
  exact realLe_congr (realEquiv_refl _) hrhs hsum

/-- **Unrestricted Positive-Temperature Clausius Entropy Difference**
    `ΔS(T₁, T₂) = ln(T₂) - ln(T₁)` for ANY strictly positive temperatures `T₁, T₂ > 0`,
    including cooling (`T₂ < T₁`) and sub-unit temperatures (`T₁, T₂ < 1`). -/
def clausiusEntropyDiff (T₁ T₂ : CauchyReal) (hT₁ : RealPos T₁) (hT₂ : RealPos T₂) : CauchyReal :=
  realSub (realLnPos T₂ hT₂) (realLnPos T₁ hT₁)

/-- Exact path additivity of Clausius entropy across ANY three positive temperatures `T₁, T₂, T₃ > 0`. -/
theorem clausius_entropy_all_pos_temps_add (T₁ T₂ T₃ : CauchyReal)
    (hT₁ : RealPos T₁) (hT₂ : RealPos T₂) (hT₃ : RealPos T₃) :
    realAdd (clausiusEntropyDiff T₁ T₂ hT₁ hT₂) (clausiusEntropyDiff T₂ T₃ hT₂ hT₃) ≈ᵣ
      clausiusEntropyDiff T₁ T₃ hT₁ hT₃ := by
  unfold clausiusEntropyDiff
  intro k; refine ⟨0, fun n _ => ?_⟩
  change ratAbs ((((realLnPos T₂ hT₂).seq n - (realLnPos T₁ hT₁).seq n) +
    ((realLnPos T₃ hT₃).seq n - (realLnPos T₂ hT₂).seq n)) -
    ((realLnPos T₃ hT₃).seq n - (realLnPos T₁ hT₁).seq n)) ≤ invSucc k
  have heq : ((realLnPos T₂ hT₂).seq n - (realLnPos T₁ hT₁).seq n) +
      ((realLnPos T₃ hT₃).seq n - (realLnPos T₂ hT₂).seq n) =
      (realLnPos T₃ hT₃).seq n - (realLnPos T₁ hT₁).seq n := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_comm ((realLnPos T₂ hT₂).seq n), add_assoc (-(realLnPos T₁ hT₁).seq n),
        add_comm ((realLnPos T₃ hT₃).seq n), ← add_assoc ((realLnPos T₂ hT₂).seq n),
        add_neg_cancel, zero_add, add_comm]
  rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg k

/-- Exact cycle vanishing of Clausius entropy for ANY two positive temperatures `T₁, T₂ > 0`. -/
theorem clausius_entropy_all_pos_temps_cycle (T₁ T₂ : CauchyReal)
    (hT₁ : RealPos T₁) (hT₂ : RealPos T₂) :
    realAdd (clausiusEntropyDiff T₁ T₂ hT₁ hT₂) (clausiusEntropyDiff T₂ T₁ hT₂ hT₁) ≈ᵣ
      realZero :=
  realEquiv_trans (clausius_entropy_all_pos_temps_add T₁ T₂ T₁ hT₁ hT₂ hT₁)
    (_root_.AxiomaticCircuits.realSub_self (realLnPos T₁ hT₁))

/-- Explicit zero-axiom instantiation of `ftc_constructive` on the identity antiderivative:
    `∫_a^b 1 dt ≈ᵣ b - a`. -/
theorem ftc_constructive_id {a b : CauchyReal} (hab : a ≤ᵣ b) :
    constructiveIntegral (fun _ => realOne) a b hab (const_uniformlyContinuousOn realOne a b) ≈ᵣ
      realSub b a :=
  ftc_constructive hab (hasUniformDeriv_id a b) (const_uniformlyContinuousOn realOne a b)

/-- Explicit zero-axiom instantiation of `ftc_constructive` on a constant antiderivative:
    `∫_a^b 0 dt ≈ᵣ c - c`. -/
theorem ftc_constructive_const (c : CauchyReal) {a b : CauchyReal} (hab : a ≤ᵣ b) :
    constructiveIntegral (fun _ => realZero) a b hab (const_uniformlyContinuousOn realZero a b) ≈ᵣ
      realSub c c :=
  ftc_constructive hab (hasUniformDeriv_const c a b) (const_uniformlyContinuousOn realZero a b)


/-- **Setoid Congruence of `realLnPos`** across the entire positive real ray `(0, ∞)`. -/
theorem realLnPos_congr {x y : CauchyReal} (hx : RealPos x) (hy : RealPos y)
    (hxy : x ≈ᵣ y) : realLnPos x hx ≈ᵣ realLnPos y hy := by
  unfold realLnPos
  have h1 := realLn_congr (cc_le_realMax_left realOne x) (cc_le_realMax_left realOne y)
    (cc_realMax_congr (realEquiv_refl realOne) hxy)
  have h2 := realLn_congr
    (cc_le_realMax_left realOne (realInvPos x hx))
    (cc_le_realMax_left realOne (realInvPos y hy))
    (cc_realMax_congr (realEquiv_refl realOne) (_root_.AxiomaticCircuits.realInvPos_congr hx hy hxy))
  exact realSub_congr h1 h2

/-- Uniform continuity of `x ↦ 2 * x` (`realAdd x x`) on `[a, b]` with explicit modulus `2*k + 1`. -/
theorem double_uniformlyContinuousOn (a b : CauchyReal) :
    UniformlyContinuousOn (fun x => realAdd x x) a b (fun k => 2 * k + 1) := by
  intro k x y _ _ _ _ hxy
  have hrearr : realSub (realAdd y y) (realAdd x x) ≈ᵣ realAdd (realSub y x) (realSub y x) :=
    fun j => ⟨0, fun n _ => by
      change ratAbs (((y.seq n + y.seq n) - (x.seq n + x.seq n)) -
        ((y.seq n - x.seq n) + (y.seq n - x.seq n))) ≤ invSucc j
      have heq : (y.seq n + y.seq n) - (x.seq n + x.seq n) =
          (y.seq n - x.seq n) + (y.seq n - x.seq n) := by
        rw [sub_eq_add_neg (y.seq n + y.seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev,
            sub_eq_add_neg (y.seq n), add_add_add_comm (y.seq n) (y.seq n) (-(x.seq n)) (-(x.seq n))]
      rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩
  have hsum := realLe_trans (realLe_of_equiv (realAbs_congr hrearr))
    (realLe_trans (realAbs_add_le _ _) (realAdd_le_add hxy hxy))
  exact realLe_congr (realEquiv_refl _) (realOfRat_invSucc_half_add k) hsum

/-- Uniform derivative `(x²)' = 2x` (`realAdd x x`) on `[a, b]` with linear modulus `ω(k) = k`. -/
theorem hasUniformDeriv_sq (a b : CauchyReal) :
    HasUniformDeriv (fun x => realMul x x) (fun x => realAdd x x) a b (fun k => k) := by
  intro k x y _ _ _ _ hxy
  have hident :
      realSub (realSub (realMul y y) (realMul x x)) (realMul (realAdd x x) (realSub y x)) ≈ᵣ
      realMul (realSub y x) (realSub y x) :=
    fun j => ⟨0, fun n _ => by
      change ratAbs (((y.seq n * y.seq n - x.seq n * x.seq n) -
        (x.seq n + x.seq n) * (y.seq n - x.seq n)) -
        (y.seq n - x.seq n) * (y.seq n - x.seq n)) ≤ invSucc j
      have heq : (y.seq n * y.seq n - x.seq n * x.seq n) -
          (x.seq n + x.seq n) * (y.seq n - x.seq n) =
          (y.seq n - x.seq n) * (y.seq n - x.seq n) := by
        rw [add_mul, cc_mul_sub_expand (x.seq n), cc_sub_mul_expand, cc_mul_sub_expand,
            cc_mul_sub_expand, mul_comm (x.seq n) (y.seq n)]
        let yy := y.seq n * y.seq n
        let yx := y.seq n * x.seq n
        let xx := x.seq n * x.seq n
        change (yy - xx) - ((yx - xx) + (yx - xx)) = (yy - yx) - (yx - xx)
        have h1 : (yy - xx) - ((yx - xx) + (yx - xx)) = ((yy - xx) - (yx - xx)) - (yx - xx) := by
          rw [sub_eq_add_neg (yy - xx), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, ← add_assoc,
              ← sub_eq_add_neg, ← sub_eq_add_neg]
        have h2 : (yy - xx) - (yx - xx) = yy - yx := by
          rw [sub_eq_add_neg (yy - xx), sub_eq_add_neg yy, sub_eq_add_neg yx,
              _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, add_assoc yy (-xx),
              add_comm (-yx) xx, ← add_assoc (-xx) xx (-yx),
              neg_add_cancel, zero_add, ← sub_eq_add_neg]
        rw [h1, h2]
      rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩
  have habs_mul : realAbs (realMul (realSub y x) (realSub y x)) ≈ᵣ
      realMul (realAbs (realSub y x)) (realAbs (realSub y x)) :=
    realAbs_mul (realSub y x) (realSub y x)
  exact realLe_trans
    (realLe_of_equiv (realEquiv_trans (realAbs_congr hident) habs_mul))
    (realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _) hxy (realLe_refl _))

/-- Non-trivial polynomial instantiation of `ftc_constructive`:
    `∫_a^b (2t) dt ≈ᵣ b² - a²` for all `a ≤ᵣ b` over `CauchyReal`. -/
theorem ftc_constructive_sq {a b : CauchyReal} (hab : a ≤ᵣ b) :
    constructiveIntegral (fun x => realAdd x x) a b hab (double_uniformlyContinuousOn a b) ≈ᵣ
      realSub (realMul b b) (realMul a a) :=
  ftc_constructive hab (hasUniformDeriv_sq a b) (double_uniformlyContinuousOn a b)



private theorem cc_mul_left_comm (a b c : FieldLeanRat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]


private theorem cc_not_le_of_gt {a b : FieldLeanRat} (hlt : b < a) : ¬ a ≤ b := by
  intro hle
  exact OrderedField.lt_irrefl b (ord_lt_of_lt_of_le hlt hle)


private theorem cc_ratNatCast_ne_zero_of_pos {m : Nat} (hm : 0 < m) :
    (ratNatCast m : FieldLeanRat) ≠ 0 := by
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl 0 hm)
  | succ n => exact ne_of_gt (ratNatCast_pos n)


private theorem cc_ring_add_cancel_right (u v t : FieldLeanRat) :
    (u + t) - (v + t) = u - v := by
  rw [sub_eq_add_neg (u + t) (v + t), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev v t, add_comm (-v) (-t),
      add_assoc u t (-t + -v), ← add_assoc t (-t) (-v), add_neg_cancel, zero_add,
      ← sub_eq_add_neg]

private theorem cc_ring_add_cancel_left (t u v : FieldLeanRat) :
    (t + u) - (t + v) = u - v := by
  rw [add_comm t u, add_comm t v]
  exact cc_ring_add_cancel_right u v t

private theorem cc_ring_neg_sub (u v : FieldLeanRat) : -(u - v) = v - u := by
  rw [sub_eq_add_neg u v, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, add_comm (-u) v, ← sub_eq_add_neg]

private theorem cc_ring_secant_num (a b c w : FieldLeanRat) :
    ((b * ((1 + a * c) * (1 + a * c)) - a * ((1 + b * c) * (1 + a * c))) -
      (1 + b * c) * (b - a)) * w =
    -(c * (((b - a) * (b - a)) * w)) := by
  have h1 : b * ((1 + a * c) * (1 + a * c)) - a * ((1 + b * c) * (1 + a * c)) =
      (b - a) * (1 + a * c) := by
    rw [← mul_assoc b (1 + a * c), ← mul_assoc a (1 + b * c), ← cc_sub_mul_expand]
    have hinner : b * (1 + a * c) - a * (1 + b * c) = b - a := by
      rw [mul_add, mul_add, mul_one, mul_one, ← mul_assoc a b c, mul_comm a b, mul_assoc b a c]
      exact cc_ring_add_cancel_right b a (b * (a * c))
    rw [hinner]
  rw [h1, mul_comm (1 + b * c) (b - a), ← cc_mul_sub_expand (b - a),
      cc_ring_add_cancel_left 1 (a * c) (b * c)]
  have h2 : a * c - b * c = -(c * (b - a)) := by
    rw [← cc_ring_neg_sub (b * c) (a * c), ← cc_sub_mul_expand, mul_comm (b - a) c]
  rw [h2, mul_neg, neg_mul,
      ← mul_assoc (b - a) c (b - a), mul_comm (b - a) c, mul_assoc c (b - a) (b - a),
      mul_assoc c ((b - a) * (b - a)) w]

private theorem cc_ring_diff_sq (a b : FieldLeanRat) :
    a * a - b * b = (a + b) * (a - b) := by
  rw [add_mul, cc_mul_sub_expand, cc_mul_sub_expand, mul_comm b a,
      sub_eq_add_neg (a * a) (a * b),
      add_assoc (a * a) (-(a * b)) (a * b - b * b),
      sub_eq_add_neg (a * b) (b * b),
      ← add_assoc (-(a * b)) (a * b) (-(b * b)),
      neg_add_cancel, zero_add, ← sub_eq_add_neg]

private theorem cc_ring_four_split (Ly Lx D Ry Rx K : FieldLeanRat) :
    (Ly - Lx) - D = (((Ry - Rx) - K) + (Ly - Ry)) + ((Rx - Lx) + (K - D)) := by
  have h1 : ((Ry - Rx) - K) + (Ly - Ry) = (Ly - Rx) - K := by
    rw [add_comm ((Ry - Rx) - K) (Ly - Ry),
        sub_eq_add_neg (Ry - Rx) K, sub_eq_add_neg Ry Rx, sub_eq_add_neg Ly Ry,
        ← add_assoc (Ly + -Ry) (Ry + -Rx) (-K),
        add_assoc Ly (-Ry) (Ry + -Rx),
        ← add_assoc (-Ry) Ry (-Rx), neg_add_cancel, zero_add,
        ← sub_eq_add_neg Ly Rx, ← sub_eq_add_neg (Ly - Rx) K]
  have h2 : ((Ly - Rx) - K) + ((Rx - Lx) + (K - D)) = (Ly - Lx) - D := by
    rw [add_comm (Rx - Lx) (K - D), ← add_assoc ((Ly - Rx) - K) (K - D) (Rx - Lx)]
    have hk : ((Ly - Rx) - K) + (K - D) = (Ly - Rx) - D := by
      rw [sub_eq_add_neg (Ly - Rx) K, sub_eq_add_neg K D,
          add_assoc (Ly - Rx) (-K) (K + -D),
          ← add_assoc (-K) K (-D), neg_add_cancel, zero_add, ← sub_eq_add_neg]
    rw [hk, sub_eq_add_neg (Ly - Rx) D, add_comm (Ly - Rx) (-D),
        add_assoc (-D) (Ly - Rx) (Rx - Lx)]
    have hx : (Ly - Rx) + (Rx - Lx) = Ly - Lx := by
      rw [sub_eq_add_neg Ly Rx, sub_eq_add_neg Rx Lx,
          add_assoc Ly (-Rx) (Rx + -Lx),
          ← add_assoc (-Rx) Rx (-Lx), neg_add_cancel, zero_add, ← sub_eq_add_neg]
    rw [hx, add_comm (-D) (Ly - Lx), ← sub_eq_add_neg]
  rw [h1, h2]

private theorem cc_ring_gibbs_num (x y p : FieldLeanRat) :
    ((x * y) * p - (x * x) * p) + -((y * y) * p - (x * y) * p) =
    -(((y - x) * (y - x)) * p) := by
  rw [← cc_sub_mul_expand (x * y) (x * x) p,
      ← cc_sub_mul_expand (y * y) (x * y) p,
      ← neg_mul, ← add_mul, ← sub_eq_add_neg]
  have hxy : (x * y - x * x) - (y * y - x * y) = -((y - x) * (y - x)) := by
    rw [← cc_mul_sub_expand x y x, ← cc_sub_mul_expand y x y,
        mul_comm (y - x) y, ← cc_sub_mul_expand x y (y - x),
        ← cc_ring_neg_sub y x, neg_mul]
  rw [hxy, neg_mul]

private theorem cc_ring_trig_sin (sx cx ch sh h : FieldLeanRat) :
    ((sx * ch + cx * sh) - sx) - cx * h = sx * (ch - 1) + cx * (sh - h) := by
  rw [cc_mul_sub_expand, mul_one, cc_mul_sub_expand,
      sub_eq_add_neg (sx * ch) sx, sub_eq_add_neg (cx * sh) (cx * h),
      ← add_assoc (sx * ch + -sx) (cx * sh) (-(cx * h)),
      add_assoc (sx * ch) (-sx) (cx * sh), add_comm (-sx) (cx * sh),
      ← add_assoc (sx * ch) (cx * sh) (-sx),
      ← sub_eq_add_neg (sx * ch + cx * sh) sx,
      ← sub_eq_add_neg ((sx * ch + cx * sh) - sx) (cx * h)]

private theorem cc_ring_trig_cos (cx sx ch sh h : FieldLeanRat) :
    ((cx * ch - sx * sh) - cx) - (-sx) * h = cx * (ch - 1) + -(sx * (sh - h)) := by
  rw [cc_mul_sub_expand, mul_one, cc_mul_sub_expand, cc_ring_neg_sub (sx * sh) (sx * h),
      neg_mul, sub_eq_add_neg _ (-(sx * h)), neg_neg,
      sub_eq_add_neg (cx * ch) cx, sub_eq_add_neg (sx * h) (sx * sh),
      add_comm (sx * h) (-(sx * sh)),
      ← add_assoc (cx * ch + -cx) (-(sx * sh)) (sx * h),
      add_assoc (cx * ch) (-cx) (-(sx * sh)), add_comm (-cx) (-(sx * sh)),
      ← add_assoc (cx * ch) (-(sx * sh)) (-cx),
      ← sub_eq_add_neg (cx * ch) (sx * sh),
      ← sub_eq_add_neg (cx * ch - sx * sh) cx]

private theorem cc_ring_energy_cancel (v x w2 : FieldLeanRat) :
    (v + v) * -(w2 * x) + w2 * ((x + x) * v) = 0 := by
  have heq : w2 * ((x + x) * v) = (v + v) * (w2 * x) := by
    rw [add_mul x x v, mul_add w2 (x * v) (x * v),
        ← mul_assoc w2 x v, mul_comm (w2 * x) v, ← add_mul v v (w2 * x)]
  rw [heq, mul_neg, neg_add_cancel]

/-!
## Section 5: Constructive Interval Hulls, Order/Ring Discharges & Zero-Derivative FTC Constancy
-/

theorem shared_3_cc_le_realMax_right (x y : CauchyReal) : y ≤ᵣ ccRealMax x y := by
  intro k
  obtain ⟨N, hN⟩ := realLe_refl (ccRealMax x y) k
  exact ⟨N, fun n hn => (ratMax_le_iff.mp (hN n hn)).2⟩

theorem shared_926_cc_realMax_le {x y z : CauchyReal} (hxz : x ≤ᵣ z) (hyz : y ≤ᵣ z) :
    ccRealMax x y ≤ᵣ z := by
  intro k
  obtain ⟨N1, hN1⟩ := hxz k
  obtain ⟨N2, hN2⟩ := hyz k
  exact ⟨natMax N1 N2, fun n hn =>
    ratMax_le_iff.mpr ⟨hN1 n (Nat.le_trans (le_natMax_left N1 N2) hn),
                       hN2 n (Nat.le_trans (le_natMax_right N1 N2) hn)⟩⟩

/-- Constructive minimum `min(x, y) := -max(-x, -y)` on `CauchyReal` (zero decidable order split). -/
def ccRealMin (x y : CauchyReal) : CauchyReal :=
  realNeg (ccRealMax (realNeg x) (realNeg y))

theorem cc_realMin_le_left (x y : CauchyReal) : ccRealMin x y ≤ᵣ x :=
  realLe_congr (realEquiv_refl (ccRealMin x y)) (realNeg_neg x)
    (realLe_neg_iff.mp (cc_le_realMax_left (realNeg x) (realNeg y)))

theorem cc_realMin_le_right (x y : CauchyReal) : ccRealMin x y ≤ᵣ y :=
  realLe_congr (realEquiv_refl (ccRealMin x y)) (realNeg_neg y)
    (realLe_neg_iff.mp (_root_.AxiomaticCircuits.shared_3_cc_le_realMax_right (realNeg x) (realNeg y)))

theorem cc_le_realMin {z x y : CauchyReal} (hzx : z ≤ᵣ x) (hzy : z ≤ᵣ y) :
    z ≤ᵣ ccRealMin x y :=
  realLe_congr (realNeg_neg z) (realEquiv_refl (ccRealMin x y))
    (realLe_neg_iff.mp (_root_.AxiomaticCircuits.shared_926_cc_realMax_le (realLe_neg_iff.mp hzx) (realLe_neg_iff.mp hzy)))

/-- Strictly positive rational floor `1 / (hu.idx + 1)` extracted from `hu : RealPos u` (`Type`). -/
def posFloorOfRealPos (u : CauchyReal) (hu : RealPos u) : CauchyReal :=
  realOfRat (invSucc hu.idx)

/-- Computable `RealPos` witness for `posFloorOfRealPos u hu`. -/
def posFloor_realPos (u : CauchyReal) (hu : RealPos u) : RealPos (posFloorOfRealPos u hu) where
  idx := hu.idx
  start := 0
  bound := fun _ _ => invSucc_le_invSucc (Nat.le_refl hu.idx)

private theorem cc_posFloor_le_one (u : CauchyReal) (hu : RealPos u) :
    posFloorOfRealPos u hu ≤ᵣ realOne := by
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  have h1 : invSucc hu.idx ≤ invSucc 0 := invSucc_le_invSucc (Nat.zero_le hu.idx)
  rw [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h1
  have h0 : invSucc hu.idx ≤ invSucc hu.idx + invSucc k := by
    have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (invSucc hu.idx)
    rw [add_zero] at hp
    exact hp
  exact _root_.AxiomaticCircuits.m178_rat_le_trans h0 (cc_add_le_add_right h1 (invSucc k))

private theorem cc_posFloor_le_self (u : CauchyReal) (hu : RealPos u) :
    posFloorOfRealPos u hu ≤ᵣ u := by
  intro k
  refine ⟨hu.start, fun n hn => ?_⟩
  have h1 : invSucc hu.idx ≤ u.seq n := hu.bound n hn
  have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (u.seq n)
  rw [add_zero] at h2
  exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2

private theorem cc_posFloor_le_min_one (u : CauchyReal) (hu : RealPos u) :
    posFloorOfRealPos u hu ≤ᵣ ccRealMin realOne u :=
  cc_le_realMin (cc_posFloor_le_one u hu) (cc_posFloor_le_self u hu)

theorem shared_274_cc_sub_eq_zero_of_equiv {x y : CauchyReal} (h : x ≈ᵣ y) :
    realSub x y ≈ᵣ realZero :=
  realEquiv_trans (realSub_congr h (realEquiv_refl y)) (realSub_self y)

theorem shared_797_cc_sub_zero_imp_equiv {x y : CauchyReal} (h : realSub x y ≈ᵣ realZero) :
    x ≈ᵣ y := by
  have hyx : y ≤ᵣ x :=
    realLe_of_realSub_nonneg (realLe_of_equiv (realEquiv_symm h))
  have hneg_sub : realSub y x ≈ᵣ realZero := by
    have h1 : realSub y x ≈ᵣ realNeg (realSub x y) :=
      fun j => ⟨0, fun n _ => by
        change ratAbs ((y.seq n - x.seq n) - (-(x.seq n - y.seq n))) ≤ invSucc j
        rw [sub_eq_add_neg (x.seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, add_comm (-(x.seq n)) (y.seq n),
            ← sub_eq_add_neg, sub_self, ratAbs_zero]
        exact invSucc_nonneg j⟩
    exact realEquiv_trans h1 (realEquiv_trans (realNeg_congr h) realNeg_zero)
  have hxy : x ≤ᵣ y :=
    realLe_of_realSub_nonneg (realLe_of_equiv (realEquiv_symm hneg_sub))
  exact realLe_antisymm hxy hyx

private theorem cc_neg_le_neg_rat {p q : FieldLeanRat} (hpq : p ≤ q) : -q ≤ -p := by
  have h1 := cc_add_le_add_right (_root_.AxiomaticCircuits.m178_rat_add_le_add_left hpq (-q)) (-p)
  rw [add_comm (-q) p, add_assoc p (-q) (-p), add_comm (-q) (-p), ← add_assoc p (-p) (-q),
      add_neg_cancel, zero_add, neg_add_cancel, zero_add] at h1
  exact h1

private theorem cc_abs_le_imp_bounds {z : CauchyReal} {B : Nat}
    (hz : realAbs z ≤ᵣ realOfNat B) :
    realNeg (realOfNat B) ≤ᵣ z ∧ z ≤ᵣ realOfNat B := by
  have hself : ∀ q : FieldLeanRat, ratAbs q ≤ ratAbs q :=
    fun q => _root_.AxiomaticCircuits.shared_415_cae_le_of_eq (ratAbs_neg q |> fun h => h.symm.trans (ratAbs_neg q))
  constructor
  · intro k
    obtain ⟨N, hN⟩ := hz k
    refine ⟨N, fun n hn => ?_⟩
    have h1 : -(ratAbs (z.seq n)) ≤ z.seq n := (ratAbs_le_iff.mp (hself (z.seq n))).1
    have h2 : -((realOfNat B).seq n + invSucc k) ≤ -(ratAbs (z.seq n)) :=
      cc_neg_le_neg_rat (hN n hn)
    have h3 := _root_.AxiomaticCircuits.m178_rat_le_trans h2 h1
    rw [_root_.AxiomaticCircuits.shared_966_ct_neg_add_rev] at h3
    have h4 := cc_add_le_add_right h3 (invSucc k)
    rw [add_assoc, neg_add_cancel, add_zero] at h4
    exact h4
  · intro k
    obtain ⟨N, hN⟩ := hz k
    refine ⟨N, fun n hn => ?_⟩
    have h1 : z.seq n ≤ ratAbs (z.seq n) := (ratAbs_le_iff.mp (hself (z.seq n))).2
    exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 (hN n hn)

private theorem cc_abs_neg_le_of_abs_le {z : CauchyReal} {B : Nat}
    (hz : realAbs z ≤ᵣ realOfNat B) :
    realAbs (realNeg z) ≤ᵣ realOfNat B :=
  realLe_congr (realEquiv_symm (realAbs_neg z)) (realEquiv_refl (realOfNat B)) hz

private theorem cc_abs_le_imp_neg_bounds {z : CauchyReal} {B : Nat}
    (hz : realAbs z ≤ᵣ realOfNat B) :
    realNeg (realOfNat B) ≤ᵣ realNeg z ∧ realNeg z ≤ᵣ realOfNat B :=
  cc_abs_le_imp_bounds (cc_abs_neg_le_of_abs_le hz)

theorem shared_500_cc_realOfNat_add (a b : Nat) :
    realAdd (realOfNat a) (realOfNat b) ≈ᵣ realOfNat (a + b) := by
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  change ratAbs ((ratNatCast a + ratNatCast b) - ratNatCast (a + b)) ≤ invSucc k
  rw [← ratNatCast_add, sub_self, ratAbs_zero]
  exact invSucc_nonneg k

theorem shared_947_cc_abs_sub_bound {u v : CauchyReal} {Bu Bv : Nat}
    (hu : realAbs u ≤ᵣ realOfNat Bu) (hv : realAbs v ≤ᵣ realOfNat Bv) :
    realAbs (realSub u v) ≤ᵣ realOfNat (Bu + Bv) := by
  have h1 : realAbs (realSub u v) ≤ᵣ realAdd (realAbs u) (realAbs v) :=
    realLe_trans
      (realLe_of_equiv (realAbs_congr (realSub_eq_add_neg u v)))
      (realLe_congr (realEquiv_refl _)
        (realAdd_congr (realEquiv_refl (realAbs u)) (realAbs_neg v))
        (realAbs_add_le u (realNeg v)))
  exact realLe_congr (realEquiv_refl _) (_root_.AxiomaticCircuits.shared_500_cc_realOfNat_add Bu Bv)
    (realLe_trans h1 (realAdd_le_add hu hv))

private theorem cc_realMul_le_mul_of_nonneg {a b c d : CauchyReal}
    (ha : realZero ≤ᵣ a) (hc : realZero ≤ᵣ c) (hab : a ≤ᵣ b) (hcd : c ≤ᵣ d) :
    realMul a c ≤ᵣ realMul b d :=
  realMul_le_mul_of_nonneg ha (realLe_trans hc hcd) hab hcd

theorem shared_575_cc_realEquiv_of_seq_eq {x y : CauchyReal} (h : ∀ n, x.seq n = y.seq n) :
    x ≈ᵣ y :=
  fun j => ⟨0, fun n _ => by rw [h n, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩


private theorem cc_realMul_pair_sq (s u v i1 i2 : CauchyReal) :
    realMul (realMul s (realMul u v)) (realMul i2 (realMul i1 i1)) ≈ᵣ
    realMul (realMul s i2) (realMul (realMul u i1) (realMul v i1)) :=
  realEquiv_trans (_root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 s (realMul u v) i2 (realMul i1 i1))
    (realMul_congr (realEquiv_refl _) (_root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 u v i1 i1))

private theorem cc_le_two_mul_succ (k : Nat) : k ≤ 2 * k + 1 := by
  rw [Nat.two_mul]
  exact Nat.le_succ_of_le (Nat.le_add_left k k)

private theorem cc_realMul_pair_cross (s u v i1 i2 : CauchyReal) :
    realMul (realMul s (realMul u v)) (realMul i2 (realMul i1 i1)) ≈ᵣ
    realMul (realMul s i1) (realMul (realMul u i2) (realMul v i1)) :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    let sn := s.seq n; let un := u.seq n; let vn := v.seq n
    let a1 := i1.seq n; let a2 := i2.seq n
    change (sn * (un * vn)) * (a2 * (a1 * a1)) = (sn * a1) * ((un * a2) * (vn * a1))
    have h1 : a2 * (a1 * a1) = a1 * (a2 * a1) :=
      calc a2 * (a1 * a1)
        _ = (a2 * a1) * a1 := (mul_assoc a2 a1 a1).symm
        _ = (a1 * a2) * a1 := by rw [mul_comm a2 a1]
        _ = a1 * (a2 * a1) := mul_assoc a1 a2 a1
    rw [h1, mul_assoc sn (un * vn), ← mul_assoc (un * vn) a1 (a2 * a1),
        mul_comm (un * vn) a1, mul_assoc a1 (un * vn) (a2 * a1), ← mul_assoc sn a1,
        mul_assoc un vn (a2 * a1), ← mul_assoc vn a2 a1, mul_comm vn a2,
        mul_assoc a2 vn a1, ← mul_assoc un a2]

private theorem cc_realMul_pair_drop (a b i1 i2 : CauchyReal) :
    realMul (realMul a b) (realMul i2 (realMul i1 i1)) ≈ᵣ
    realMul (realMul (realMul i1 i1) b) (realMul a i2) :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    let an := a.seq n; let bn := b.seq n; let a1 := i1.seq n; let a2 := i2.seq n
    change (an * bn) * (a2 * (a1 * a1)) = ((a1 * a1) * bn) * (an * a2)
    rw [mul_comm (an * bn), mul_assoc a2 (a1 * a1) (an * bn),
        mul_comm a2 ((a1 * a1) * (an * bn)), mul_assoc (a1 * a1) (an * bn) a2,
        mul_comm an bn, mul_assoc bn an a2, ← mul_assoc (a1 * a1) bn (an * a2)]

private theorem cc_realMul_pair_drop2 (a b i1 i2 : CauchyReal) :
    realMul (realMul a b) (realMul i2 (realMul i1 i1)) ≈ᵣ
    realMul (realMul a (realMul i1 i1)) (realMul b i2) :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    let an := a.seq n; let bn := b.seq n; let a1 := i1.seq n; let a2 := i2.seq n
    change (an * bn) * (a2 * (a1 * a1)) = (an * (a1 * a1)) * (bn * a2)
    rw [mul_comm a2 (a1 * a1), mul_assoc an bn ((a1 * a1) * a2),
        ← mul_assoc bn (a1 * a1) a2, mul_comm bn (a1 * a1),
        mul_assoc (a1 * a1) bn a2, ← mul_assoc an (a1 * a1)]

private theorem cc_realSub_sub_mul_right (a b c w : CauchyReal) :
    realMul (realSub (realSub a b) c) w ≈ᵣ
    realSub (realSub (realMul a w) (realMul b w)) (realMul c w) :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    change ((a.seq n - b.seq n) - c.seq n) * w.seq n =
           (a.seq n * w.seq n - b.seq n * w.seq n) - c.seq n * w.seq n
    rw [cc_sub_mul_expand, cc_sub_mul_expand]

private theorem cc_realMul_sub_sub_left (k u v w : CauchyReal) :
    realSub (realSub (realMul k u) (realMul k v)) (realMul k w) ≈ᵣ
    realMul k (realSub (realSub u v) w) :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    change (k.seq n * u.seq n - k.seq n * v.seq n) - k.seq n * w.seq n =
           k.seq n * ((u.seq n - v.seq n) - w.seq n)
    rw [cc_mul_sub_expand, cc_mul_sub_expand]

private theorem cc_realAdd_sub_cancel (a b : CauchyReal) :
    realAdd (realSub a b) b ≈ᵣ a :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    change (a.seq n - b.seq n) + b.seq n = a.seq n
    exact sub_add_cancel (a.seq n) (b.seq n)

private theorem cc_realSub_add_cancel (a b : CauchyReal) :
    realSub (realAdd a b) b ≈ᵣ a :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    change (a.seq n + b.seq n) - b.seq n = a.seq n
    rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

private theorem cc_realMul_sub_right (a b c : CauchyReal) :
    realSub (realMul a c) (realMul b c) ≈ᵣ realMul c (realSub a b) :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    change a.seq n * c.seq n - b.seq n * c.seq n = c.seq n * (a.seq n - b.seq n)
    rw [← cc_sub_mul_expand, mul_comm]

private theorem cc_realMul_sub_left (a b c : CauchyReal) :
    realSub (realMul a b) (realMul a c) ≈ᵣ realMul a (realSub b c) :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    change a.seq n * b.seq n - a.seq n * c.seq n = a.seq n * (b.seq n - c.seq n)
    rw [← cc_mul_sub_expand]

private theorem cc_double_bound_on_box (Bf : Nat) (u : CauchyReal)
    (hlo : realNeg (realOfNat Bf) ≤ᵣ u) (hhi : u ≤ᵣ realOfNat Bf) :
    realAbs (realAdd u u) ≤ᵣ realOfNat (2 * Bf + 1) := by
  intro k
  obtain ⟨N1, hN1⟩ := hlo (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hhi (2 * k + 1)
  refine ⟨natMax N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (le_natMax_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (le_natMax_right N1 N2) hn)
  have h01 : (0 : FieldLeanRat) ≤ 1 := by
    have h := invSucc_nonneg 0
    rwa [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h
  have h_hi : u.seq n + u.seq n ≤ ratNatCast (2 * Bf + 1) + invSucc k := by
    have hsum := _root_.AxiomaticCircuits.m178_rat_add_le_add h2 h2
    rw [add_add_add_comm, invSucc_add_invSucc_eq k] at hsum
    have hcast : ratNatCast Bf + ratNatCast Bf ≤ ratNatCast (2 * Bf + 1) := by
      rw [Nat.two_mul, ratNatCast_add, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one]
      have hle := _root_.AxiomaticCircuits.m178_rat_add_le_add_left h01 (ratNatCast Bf + ratNatCast Bf)
      rw [add_zero] at hle
      exact hle
    exact _root_.AxiomaticCircuits.m178_rat_le_trans hsum (cc_add_le_add_right hcast (invSucc k))
  have h_lo : -(ratNatCast (2 * Bf + 1) + invSucc k) ≤ u.seq n + u.seq n := by
    have hsum := _root_.AxiomaticCircuits.m178_rat_add_le_add h1 h1
    change (-(ratNatCast Bf) + -(ratNatCast Bf)) ≤
      (u.seq n + invSucc (2 * k + 1)) + (u.seq n + invSucc (2 * k + 1)) at hsum
    rw [add_add_add_comm, invSucc_add_invSucc_eq k] at hsum
    have hsub_k := cc_add_le_add_right hsum (-(invSucc k))
    rw [add_assoc (u.seq n + u.seq n), add_neg_cancel, add_zero] at hsub_k
    have hneg_step : -(ratNatCast (2 * Bf + 1) + invSucc k) ≤
        (-(ratNatCast Bf) + -(ratNatCast Bf)) + -(invSucc k) := by
      rw [_root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, Nat.two_mul, ratNatCast_add, ratNatCast_add,
          _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, _root_.AxiomaticCircuits.ratNatCast_one]
      have hm1 : (-1 : FieldLeanRat) ≤ 0 := by
        have hm := cc_add_le_add_right h01 (-1)
        rw [zero_add, add_neg_cancel] at hm
        exact hm
      have hl := _root_.AxiomaticCircuits.m178_rat_add_le_add_left hm1 (-(ratNatCast Bf) + -(ratNatCast Bf))
      rw [add_zero] at hl
      exact cc_add_le_add_right hl (-(invSucc k))
    exact _root_.AxiomaticCircuits.m178_rat_le_trans hneg_step hsub_k
  exact ratAbs_le_iff.mpr ⟨h_lo, h_hi⟩

private theorem cc_add_nonneg_eq_zero_left {u v : CauchyReal}
    (hu : realZero ≤ᵣ u) (hv : realZero ≤ᵣ v) (huv : realAdd u v ≈ᵣ realZero) :
    u ≈ᵣ realZero :=
  realLe_antisymm
    (realLe_congr (realAdd_zero u) huv (realAdd_le_add (realLe_refl u) hv))
    hu

private theorem cc_add_nonneg_eq_zero_right {u v : CauchyReal}
    (hu : realZero ≤ᵣ u) (hv : realZero ≤ᵣ v) (huv : realAdd u v ≈ᵣ realZero) :
    v ≈ᵣ realZero :=
  cc_add_nonneg_eq_zero_left hv hu (realEquiv_trans (realAdd_comm v u) huv)

private theorem cc_pos_sq_mul_eq_zero_imp_zero {ω x : CauchyReal}
    (hω : RealPos ω)
    (h : realMul (realMul ω ω) (realMul x x) ≈ᵣ realZero) :
    x ≈ᵣ realZero := by
  let invW := realInvPos ω hω
  let invW2 := realMul invW invW
  have hw_inv : realMul invW ω ≈ᵣ realOne :=
    realEquiv_trans (realMul_comm invW ω) (realMul_invPos_cancel ω hω)
  have hw2_inv : realMul invW2 (realMul ω ω) ≈ᵣ realOne := by
    have hrearr : realMul invW2 (realMul ω ω) ≈ᵣ realMul (realMul invW ω) (realMul invW ω) :=
      _root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 invW invW ω ω
    exact realEquiv_trans hrearr
      (realEquiv_trans (realMul_congr hw_inv hw_inv) (realMul_one realOne))
  have h_cancel : realMul invW2 (realMul (realMul ω ω) (realMul x x)) ≈ᵣ realMul x x :=
    realEquiv_trans
      (realEquiv_symm (realMul_assoc invW2 (realMul ω ω) (realMul x x)))
      (realEquiv_trans (realMul_congr hw2_inv (realEquiv_refl (realMul x x)))
        (realEquiv_trans (realMul_comm realOne (realMul x x)) (realMul_one (realMul x x))))
  have hx2_zero : realMul x x ≈ᵣ realZero :=
    realEquiv_trans (realEquiv_symm h_cancel)
      (realEquiv_trans (realMul_congr (realEquiv_refl invW2) h) (realMul_zero_right invW2))
  exact _root_.AxiomaticCircuits.realSq_eq_zero_imp hx2_zero

/-- Monotonic restriction of `HasUniformDeriv` to any subinterval `[a', b'] ⊆ [a, b]`. -/
theorem hasUniformDeriv_subinterval {f f' : CauchyReal → CauchyReal}
    {a b a' b' : CauchyReal} {ω : Nat → Nat}
    (haa' : a ≤ᵣ a') (hb'b : b' ≤ᵣ b)
    (hd : HasUniformDeriv f f' a b ω) :
    HasUniformDeriv f f' a' b' ω := by
  intro k x y ha'x hxb' ha'y hyb' hxy
  exact hd k x y
    (realLe_trans haa' ha'x) (realLe_trans hxb' hb'b)
    (realLe_trans haa' ha'y) (realLe_trans hyb' hb'b)
    hxy

/-- **Constructive Zero-Derivative Constancy (Endpoint Form)**.
    Proved directly from `ftc_constructive` (`L1653`) and `ftc_constructive_const` (`L3333`). -/
theorem ftc_zero_deriv_eq_left
    {G : CauchyReal → CauchyReal} {a b : CauchyReal} {ω : Nat → Nat}
    (hab : a ≤ᵣ b)
    (hd : HasUniformDeriv G (fun _ => realZero) a b ω) :
    G b ≈ᵣ G a := by
  have h_ftcG :
      constructiveIntegral (fun _ => realZero) a b hab
        (const_uniformlyContinuousOn realZero a b) ≈ᵣ
      realSub (G b) (G a) :=
    ftc_constructive hab hd (const_uniformlyContinuousOn realZero a b)
  have h_ftc0 :
      constructiveIntegral (fun _ => realZero) a b hab
        (const_uniformlyContinuousOn realZero a b) ≈ᵣ
      realSub realZero realZero :=
    ftc_constructive_const realZero hab
  have h_diff_zero : realSub (G b) (G a) ≈ᵣ realZero :=
    realEquiv_trans
      (realEquiv_trans (realEquiv_symm h_ftcG) h_ftc0)
      (realSub_self realZero)
  exact _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv h_diff_zero

/-- **Constructive Zero-Derivative Constancy (Two-Point Interior Form)**. -/
theorem ftc_zero_deriv_const
    {G : CauchyReal → CauchyReal} {a b x y : CauchyReal} {ω : Nat → Nat}
    (hax : a ≤ᵣ x) (hxb : x ≤ᵣ b)
    (hay : a ≤ᵣ y) (hyb : y ≤ᵣ b)
    (hd : HasUniformDeriv G (fun _ => realZero) a b ω) :
    G x ≈ᵣ G y := by
  have hGx : G x ≈ᵣ G a :=
    ftc_zero_deriv_eq_left hax (hasUniformDeriv_subinterval (realLe_refl a) hxb hd)
  have hGy : G y ≈ᵣ G a :=
    ftc_zero_deriv_eq_left hay (hasUniformDeriv_subinterval (realLe_refl a) hyb hd)
  exact realEquiv_trans hGx (realEquiv_symm hGy)

/-- General Lipschitz-to-`UniformlyContinuousOn` combinator from `hasUniformDeriv_lipschitz_of_bound` (`L840`). -/
theorem hasUniformDeriv_uniformlyContinuousOn_of_bound
    {f f' : CauchyReal → CauchyReal} {a b : CauchyReal} {ωf : Nat → Nat} {M : Nat}
    (hf : HasUniformDeriv f f' a b ωf)
    (hM : ∀ x, a ≤ᵣ x → x ≤ᵣ b → realAbs (f' x) ≤ᵣ realOfNat M) :
    UniformlyContinuousOn f a b (fun k => natMax (ωf 0) ((M + 1) * (k + 1) - 1)) := by
  intro k x y hax hxb hay hyb hxy
  have hxy0 : realAbs (realSub y x) ≤ᵣ realOfRat (invSucc (ωf 0)) :=
    realLe_trans hxy (by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      have h1 := invSucc_le_invSucc (le_natMax_left (ωf 0) ((M + 1) * (k + 1) - 1))
      have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (invSucc (ωf 0))
      rw [add_zero] at h2
      exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2)
  have hxyM : realAbs (realSub y x) ≤ᵣ realOfRat (invSucc ((M + 1) * (k + 1) - 1)) :=
    realLe_trans hxy (by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      have h1 := invSucc_le_invSucc (le_natMax_right (ωf 0) ((M + 1) * (k + 1) - 1))
      have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (invSucc ((M + 1) * (k + 1) - 1))
      rw [add_zero] at h2
      exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2)
  have hlip := hasUniformDeriv_lipschitz_of_bound hf hM hax hxb hay hyb hxy0
  have hscale : realMul (realOfNat (M + 1))
      (realOfRat (invSucc ((M + 1) * (k + 1) - 1))) ≤ᵣ realOfRat (invSucc k) := by
    intro j; refine ⟨0, fun _ _ => ?_⟩
    change ratNatCast (M + 1) * invSucc ((M + 1) * (k + 1) - 1) ≤ invSucc k + invSucc j
    have hpos : 1 ≤ (M + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos M) (Nat.succ_pos k)
    have hexact : ratNatCast (M + 1) * invSucc ((M + 1) * (k + 1) - 1) = invSucc k := by
      rw [invSucc_eq_inv ((M + 1) * (k + 1) - 1), _root_.AxiomaticCircuits.nat_sub_add_cancel hpos, ratNatCast_mul,
          cc_mul_inv_cancel_left (cc_ratNatCast_ne_zero_of_pos (Nat.succ_pos M))
                                 (cc_ratNatCast_ne_zero_of_pos (Nat.succ_pos k)),
          ← invSucc_eq_inv k]
    rw [hexact]
    have hpad := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (invSucc k)
    rw [add_zero] at hpad
    exact hpad
  have hm_nn : realZero ≤ᵣ realOfNat (M + 1) := by
    intro j; refine ⟨0, fun _ _ => ?_⟩
    have h1 := ratNatCast_nonneg (M + 1)
    have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (ratNatCast (M + 1))
    rw [add_zero] at h2
    exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2
  exact realLe_trans hlip (realLe_trans (realMul_le_mul_of_nonneg_left hm_nn hxyM) hscale)

/-!
## Section 6: Two-Sided Gibbs Sandwich, `hasUniformDeriv_exp`, `hasUniformDeriv_lnFrom` & Mutual Inverses
-/

/-- Clamped total natural logarithm on `[c, ∞)` (`hc : RealPos c`), matching `realInvFrom c hc` (`L1936`). -/
def realLnFrom (c : CauchyReal) (hc : RealPos c) (t : CauchyReal) : CauchyReal :=
  realLnPos (ccRealMax c t) (ccRealMaxPos c hc t)

/-- Agreement of `realLnFrom c hc t` with `realLnPos t ht` whenever `c ≤ᵣ t`. -/
theorem realLnFrom_eq_lnPos (c : CauchyReal) (hc : RealPos c) {t : CauchyReal}
    (ht : RealPos t) (hct : c ≤ᵣ t) :
    realLnFrom c hc t ≈ᵣ realLnPos t ht :=
  realLnPos_congr (ccRealMaxPos c hc t) ht (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hct)

/-- **Global Gibbs Lower Bound on `(0, ∞)`**: `1 - 1/u ≤ᵣ realLnPos u hu` for every `u > 0`,
    derived directly from `realLnPos_le_sub_one` (`L3228`) on `1/u` and `realLnPos_inv` (`L3178`). -/
theorem realLnPos_ge_one_sub_inv (u : CauchyReal) (hu : RealPos u) :
    realSub realOne (realInvPos u hu) ≤ᵣ realLnPos u hu := by
  have h_upper_inv :
      realLnPos (realInvPos u hu) (realInvPos_pos u hu) ≤ᵣ
      realSub (realInvPos u hu) realOne :=
    realLnPos_le_sub_one (realInvPos u hu) (realInvPos_pos u hu)
  have h_neg_ln : realNeg (realLnPos u hu) ≤ᵣ realSub (realInvPos u hu) realOne :=
    realLe_congr (realLnPos_inv u hu) (realEquiv_refl _) h_upper_inv
  have h_flip : realNeg (realSub (realInvPos u hu) realOne) ≤ᵣ
      realNeg (realNeg (realLnPos u hu)) :=
    realLe_neg_iff.mp h_neg_ln
  have h_lhs : realNeg (realSub (realInvPos u hu) realOne) ≈ᵣ
      realSub realOne (realInvPos u hu) :=
    fun j => ⟨0, fun n _ => by
      change ratAbs ((-((realInvPos u hu).seq n - 1)) - (1 - (realInvPos u hu).seq n)) ≤ invSucc j
      rw [sub_eq_add_neg ((realInvPos u hu).seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg,
          add_comm (-(realInvPos u hu).seq n) 1, ← sub_eq_add_neg, sub_self, ratAbs_zero]
      exact invSucc_nonneg j⟩
  exact realLe_congr h_lhs (realNeg_neg (realLnPos u hu)) h_flip

/-- Non-strict monotonicity of `realExp`: `x ≤ᵣ y → realExp x ≤ᵣ realExp y`. -/
theorem realExp_le_of_le {x y : CauchyReal} (hxy : x ≤ᵣ y) :
    realExp x ≤ᵣ realExp y := by
  let d := ccRealMax realZero (realSub y x)
  have hd_seq : ∀ m : Nat, (0 : FieldLeanRat) ≤ d.seq m :=
    fun _ => (ratMax_le_iff.mp (_root_.AxiomaticCircuits.shared_415_cae_le_of_eq rfl)).1
  have h1_le_ed : realOne ≤ᵣ realExp d := by
    have h0_le_d : realZero ≤ᵣ d := cc_le_realMax_left realZero (realSub y x)
    have h1_le : realOne ≤ᵣ realAdd realOne d :=
      realLe_congr (realAdd_zero realOne) (realEquiv_refl _)
        (realAdd_le_add (realLe_refl realOne) h0_le_d)
    exact realLe_trans h1_le (realExp_one_add_le_of_seq_nonneg d hd_seq)
  have hex_nonneg : realZero ≤ᵣ realExp x := by
    have hp := realExp_pos x
    intro k
    refine ⟨hp.start, fun n hn => ?_⟩
    have h1 := _root_.AxiomaticCircuits.m178_rat_le_trans (invSucc_nonneg hp.idx) (hp.bound n hn)
    have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) ((realExp x).seq n)
    rw [add_zero] at h2
    exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2
  have hmul : realMul (realExp x) realOne ≤ᵣ realMul (realExp x) (realExp d) :=
    realMul_le_mul_of_nonneg_left hex_nonneg h1_le_ed
  have hd_eq : d ≈ᵣ realSub y x :=
    _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right (realSub_nonneg_of_realLe hxy)
  have hxd_eq_y : realAdd x d ≈ᵣ y := by
    have h1 : realAdd x (realSub y x) ≈ᵣ y :=
      fun j => ⟨0, fun n _ => by
        change ratAbs ((x.seq n + (y.seq n - x.seq n)) - y.seq n) ≤ invSucc j
        rw [sub_eq_add_neg (y.seq n) (x.seq n), add_comm (y.seq n) (-(x.seq n)),
            ← add_assoc (x.seq n) (-(x.seq n)) (y.seq n), add_neg_cancel, zero_add,
            sub_self, ratAbs_zero]
        exact invSucc_nonneg j⟩
    exact realEquiv_trans (realAdd_congr (realEquiv_refl x) hd_eq) h1
  have hrhs : realMul (realExp x) (realExp d) ≈ᵣ realExp y :=
    realEquiv_trans (realEquiv_symm (realExp_add x d)) (realExp_congr hxd_eq_y)
  exact realLe_congr (realMul_one (realExp x)) hrhs hmul

private def ccClampUnit (z : CauchyReal) : CauchyReal :=
  ccRealMax (realNeg realOne) (ccRealMin realOne z)

private theorem ccClampUnit_abs_seq_le_one (z : CauchyReal) (m : Nat) :
    ratAbs ((ccClampUnit z).seq m) ≤ fieldNatCast 1 := by
  change ratAbs (ratMax (-1) (-(ratMax (-1) (-(z.seq m))))) ≤ fieldNatCast 1
  rw [_root_.AxiomaticCircuits.shared_684_cae_fieldNatCast_eq_ratNatCast, _root_.AxiomaticCircuits.ratNatCast_one]
  have hlo : (-1 : FieldLeanRat) ≤ ratMax (-1) (-(ratMax (-1) (-(z.seq m)))) :=
    (ratMax_le_iff.mp (_root_.AxiomaticCircuits.shared_415_cae_le_of_eq rfl)).1
  have h01 : (0 : FieldLeanRat) ≤ 1 := by
    have h := invSucc_nonneg 0
    rwa [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h
  have hm1_le_1 : (-1 : FieldLeanRat) ≤ 1 :=
    _root_.AxiomaticCircuits.m178_rat_le_trans (by
      have hp := cc_neg_le_neg_rat h01
      rwa [neg_zero] at hp) h01
  have hinner_le_1 : -(ratMax (-1) (-(z.seq m))) ≤ 1 := by
    have hl : (-1 : FieldLeanRat) ≤ ratMax (-1) (-(z.seq m)) :=
      (ratMax_le_iff.mp (_root_.AxiomaticCircuits.shared_415_cae_le_of_eq rfl)).1
    have hp := cc_neg_le_neg_rat hl
    rwa [neg_neg] at hp
  have hhi : ratMax (-1) (-(ratMax (-1) (-(z.seq m)))) ≤ 1 :=
    ratMax_le_iff.mpr ⟨hm1_le_1, hinner_le_1⟩
  exact ratAbs_le_iff.mpr ⟨hlo, hhi⟩

private theorem ccClampUnit_abs_seq_le_one_rat (z : CauchyReal) (m : Nat) :
    ratAbs ((ccClampUnit z).seq m) ≤ 1 := by
  have h := ccClampUnit_abs_seq_le_one z m
  rwa [_root_.AxiomaticCircuits.shared_684_cae_fieldNatCast_eq_ratNatCast, _root_.AxiomaticCircuits.ratNatCast_one] at h

private theorem ccClampUnit_eq_of_abs_le_one {z : CauchyReal}
    (hz : realAbs z ≤ᵣ realOne) :
    ccClampUnit z ≈ᵣ z := by
  have hz_nat : realAbs z ≤ᵣ realOfNat 1 := by
    intro k
    obtain ⟨N, hN⟩ := hz k
    refine ⟨N, fun n hn => ?_⟩
    change ratAbs (z.seq n) ≤ ratNatCast 1 + invSucc k
    rw [_root_.AxiomaticCircuits.ratNatCast_one]
    exact hN n hn
  have hb := cc_abs_le_imp_bounds hz_nat
  have hneg1_eq : realNeg (realOfNat 1) ≈ᵣ realNeg realOne := by
    intro j; refine ⟨0, fun _ _ => ?_⟩
    change ratAbs (-(ratNatCast 1) - (-1)) ≤ invSucc j
    rw [_root_.AxiomaticCircuits.ratNatCast_one, sub_self, ratAbs_zero]; exact invSucc_nonneg j
  have hmin : ccRealMin realOne z ≈ᵣ z := by
    unfold ccRealMin
    have hneg : realNeg realOne ≤ᵣ realNeg z :=
      realLe_congr hneg1_eq (realEquiv_refl _) (realLe_neg_iff.mp hb.2)
    exact realEquiv_trans (realNeg_congr (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hneg)) (realNeg_neg z)
  have hlo : realNeg realOne ≤ᵣ ccRealMin realOne z :=
    realLe_congr hneg1_eq (realEquiv_symm hmin) hb.1
  exact realEquiv_trans (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hlo) hmin

private theorem cc_realExp_bounded_on (b : CauchyReal) :
    ∀ t, t ≤ᵣ b → realAbs (realExp t) ≤ᵣ realOfNat (realBound (realExp b)) := by
  intro t htb
  have hex_le_eb : realExp t ≤ᵣ realExp b := realExp_le_of_le htb
  have hex_pos := realExp_pos t
  have hex_abs : realAbs (realExp t) ≈ᵣ realExp t := by
    intro j; refine ⟨hex_pos.start, fun n hn => ?_⟩
    have hnn := _root_.AxiomaticCircuits.m178_rat_le_trans (invSucc_nonneg hex_pos.idx) (hex_pos.bound n hn)
    change ratAbs (ratAbs ((realExp t).seq n) - (realExp t).seq n) ≤ invSucc j
    rw [ratAbs_of_nonneg hnn, sub_self, ratAbs_zero]; exact invSucc_nonneg j
  have heb_le_M : realExp b ≤ᵣ realOfNat (realBound (realExp b)) :=
    realLe_trans (by
      intro j; refine ⟨0, fun n _ => ?_⟩
      have hself : ratAbs ((realExp b).seq n) ≤ ratAbs ((realExp b).seq n) :=
        _root_.AxiomaticCircuits.shared_415_cae_le_of_eq (ratAbs_neg _ |> fun hr => hr.symm.trans (ratAbs_neg _))
      have h1 := (ratAbs_le_iff.mp hself).2
      have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (ratAbs ((realExp b).seq n))
      rw [add_zero] at h2; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2) (realAbs_le_realBound (realExp b))
  exact realLe_congr (realEquiv_symm hex_abs) (realEquiv_refl _) (realLe_trans hex_le_eb heb_le_M)

/-- Uniform derivative `(realExp)' = realExp` on any compact `[a, b]` with explicit modulus
    `ω(k) = realBound (realExp b) * (k + 1) - 1`. -/
theorem hasUniformDeriv_exp (a b : CauchyReal) :
    HasUniformDeriv realExp realExp a b
      (fun k => realBound (realExp b) * (k + 1) - 1) := by
  let M := realBound (realExp b)
  intro k x y hax hxb _ _ hxy
  let h := realSub y x
  let hc := ccClampUnit h
  have hM_pos : 0 < M := realBound_pos (realExp b)
  have hh_le_1 : realAbs h ≤ᵣ realOne :=
    realLe_trans hxy (by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      have h1 : invSucc (M * (k + 1) - 1) ≤ invSucc 0 := invSucc_le_invSucc (Nat.zero_le _)
      rw [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h1
      have hpad := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (1 : FieldLeanRat)
      rw [add_zero] at hpad; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 hpad)
  have hhc_eq : hc ≈ᵣ h := ccClampUnit_eq_of_abs_le_one hh_le_1
  have hrem : realAbs (realSub (realSub (realExp h) realOne) h) ≤ᵣ
      realMul (realAbs h) (realAbs h) :=
    realLe_congr
      (realAbs_congr (realSub_congr (realSub_congr (realExp_congr hhc_eq) (realEquiv_refl realOne)) hhc_eq))
      (realMul_congr (realAbs_congr hhc_eq) (realAbs_congr hhc_eq))
      (realExp_quad_rem_of_unit_abs_seq hc (ccClampUnit_abs_seq_le_one h))
  have hfactor : realSub (realSub (realExp y) (realExp x)) (realMul (realExp x) h) ≈ᵣ
      realMul (realExp x) (realSub (realSub (realExp h) realOne) h) := by
    have hxh : realAdd x h ≈ᵣ y :=
      fun j => ⟨0, fun n _ => by
        change ratAbs ((x.seq n + (y.seq n - x.seq n)) - y.seq n) ≤ invSucc j
        rw [sub_eq_add_neg (y.seq n), add_comm (y.seq n) (-(x.seq n)),
            ← add_assoc (x.seq n) (-(x.seq n)), add_neg_cancel, zero_add,
            sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩
    have hy_eq : realExp y ≈ᵣ realMul (realExp x) (realExp h) :=
      realEquiv_trans (realExp_congr (realEquiv_symm hxh)) (realExp_add x h)
    have hdist : realSub (realSub (realMul (realExp x) (realExp h)) (realExp x)) (realMul (realExp x) h) ≈ᵣ
        realMul (realExp x) (realSub (realSub (realExp h) realOne) h) :=
      fun j => ⟨0, fun n _ => by
        let ex := (realExp x).seq n
        let eh := (realExp h).seq n
        let hn := h.seq n
        change ratAbs (((ex * eh - ex) - ex * hn) - ex * ((eh - 1) - hn)) ≤ invSucc j
        rw [cc_mul_sub_expand ex (eh - 1) hn, cc_mul_sub_expand ex eh 1, mul_one,
            sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩
    exact realEquiv_trans
      (realSub_congr (realSub_congr hy_eq (realEquiv_refl (realExp x))) (realEquiv_refl _))
      hdist
  have hex_bound := cc_realExp_bounded_on b x hxb
  have hprod1 : realAbs (realSub (realSub (realExp y) (realExp x)) (realMul (realExp x) h)) ≤ᵣ
      realMul (realOfNat M) (realMul (realAbs h) (realAbs h)) :=
    realLe_trans
      (realLe_of_equiv (realEquiv_trans (realAbs_congr hfactor) (realAbs_mul (realExp x) _)))
      (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _) hex_bound hrem)
  have hscale_step : realMul (realOfNat M) (realAbs h) ≤ᵣ realOfRat (invSucc k) := by
    have hm1 : realMul (realOfNat M) (realAbs h) ≤ᵣ
        realMul (realOfNat M) (realOfRat (invSucc (M * (k + 1) - 1))) :=
      realMul_le_mul_of_nonneg_left (by
        intro j; refine ⟨0, fun _ _ => ?_⟩
        have h1 := ratNatCast_nonneg M
        have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (ratNatCast M)
        rw [add_zero] at h2; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2) hxy
    have hm2 : realMul (realOfNat M) (realOfRat (invSucc (M * (k + 1) - 1))) ≤ᵣ
        realOfRat (invSucc k) := by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      change ratNatCast M * invSucc (M * (k + 1) - 1) ≤ invSucc k + invSucc j
      have hpos_prod : 1 ≤ M * (k + 1) := Nat.mul_pos hM_pos (Nat.succ_pos k)
      have h_exact : ratNatCast M * invSucc (M * (k + 1) - 1) = invSucc k := by
        rw [invSucc_eq_inv (M * (k + 1) - 1), _root_.AxiomaticCircuits.nat_sub_add_cancel hpos_prod,
            ratNatCast_mul, cc_mul_inv_cancel_left
              (cc_ratNatCast_ne_zero_of_pos hM_pos)
              (cc_ratNatCast_ne_zero_of_pos (Nat.succ_pos k)),
            ← invSucc_eq_inv k]
      rw [h_exact]
      have hpad := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (invSucc k)
      rw [add_zero] at hpad; exact hpad
    exact realLe_trans hm1 hm2
  exact realLe_trans hprod1
    (realLe_congr (realMul_assoc (realOfNat M) (realAbs h) (realAbs h)) (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_right (realAbs_nonneg h) hscale_step))

/-!
### Pointwise Positive Secant Kernel on `[0, 1]`, `hasUniformDeriv_lnFrom` & `realExp`/`realLnPos` Inverses
-/

private def ccClamp01 (z : CauchyReal) : CauchyReal :=
  ccRealMin realOne (ccRealMax realZero z)

private theorem ccClamp01_seq_nonneg (z : CauchyReal) (m : Nat) :
    (0 : FieldLeanRat) ≤ (ccClamp01 z).seq m := by
  change (0 : FieldLeanRat) ≤ -(ratMax (-1) (-(ratMax 0 (z.seq m))))
  have hm0 : (0 : FieldLeanRat) ≤ ratMax 0 (z.seq m) := (ratMax_le_iff.mp (_root_.AxiomaticCircuits.shared_415_cae_le_of_eq rfl)).1
  have hneg_m : -(ratMax 0 (z.seq m)) ≤ 0 := by
    have hp := cc_neg_le_neg_rat hm0; rwa [neg_zero] at hp
  have h01 : (0 : FieldLeanRat) ≤ 1 := by
    have h := invSucc_nonneg 0; rwa [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h
  have hneg1 : (-1 : FieldLeanRat) ≤ 0 := by
    have hp := cc_neg_le_neg_rat h01; rwa [neg_zero] at hp
  have hmax0 : ratMax (-1) (-(ratMax 0 (z.seq m))) ≤ 0 := ratMax_le_iff.mpr ⟨hneg1, hneg_m⟩
  have hp := cc_neg_le_neg_rat hmax0; rwa [neg_zero] at hp

private theorem ccClamp01_seq_le_one (z : CauchyReal) (m : Nat) :
    (ccClamp01 z).seq m ≤ 1 := by
  change -(ratMax (-1) (-(ratMax 0 (z.seq m)))) ≤ 1
  have hl : (-1 : FieldLeanRat) ≤ ratMax (-1) (-(ratMax 0 (z.seq m))) :=
    (ratMax_le_iff.mp (_root_.AxiomaticCircuits.shared_415_cae_le_of_eq rfl)).1
  have hp := cc_neg_le_neg_rat hl
  rwa [neg_neg] at hp

private theorem ccClamp01_eq_of_unit {z : CauchyReal}
    (hz0 : realZero ≤ᵣ z) (hz1 : z ≤ᵣ realOne) :
    ccClamp01 z ≈ᵣ z := by
  unfold ccClamp01 ccRealMin
  have hmax0 : ccRealMax realZero z ≈ᵣ z := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hz0
  have hneg_le : realNeg realOne ≤ᵣ realNeg (ccRealMax realZero z) :=
    realLe_congr (realEquiv_refl _) (realNeg_congr (realEquiv_symm hmax0))
      (realLe_neg_iff.mp hz1)
  have hmax1 : ccRealMax (realNeg realOne) (realNeg (ccRealMax realZero z)) ≈ᵣ
      realNeg (ccRealMax realZero z) :=
    _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hneg_le
  exact realEquiv_trans (realNeg_congr hmax1)
    (realEquiv_trans (realNeg_neg (ccRealMax realZero z)) hmax0)

/-- Denominator `D_u(s) := 1 + clamp01(s) * (max(1, u) - 1)`, satisfying `1 ≤ (D_u s).seq n`
    for ALL `n ≥ 0` (`idx := 0, start := 0`, zero `Classical.choice`). -/
private def ccLnSecDen (u s : CauchyReal) : CauchyReal :=
  realAdd realOne (realMul (ccClamp01 s) (realSub (ccRealMax realOne u) realOne))

private theorem ccLnSecDen_seq_ge_one (u s : CauchyReal) (n : Nat) :
    (1 : FieldLeanRat) ≤ (ccLnSecDen u s).seq n := by
  change (1 : FieldLeanRat) ≤ 1 + (ccClamp01 s).seq n * (ratMax 1 (u.seq n) - 1)
  have hu1 : (1 : FieldLeanRat) ≤ ratMax 1 (u.seq n) := (ratMax_le_iff.mp (_root_.AxiomaticCircuits.shared_415_cae_le_of_eq rfl)).1
  have hsub_nn : (0 : FieldLeanRat) ≤ ratMax 1 (u.seq n) - 1 := by
    have hm := cc_add_le_add_right hu1 (-1)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at hm
  have hprod_nn : (0 : FieldLeanRat) ≤ (ccClamp01 s).seq n * (ratMax 1 (u.seq n) - 1) :=
    _root_.AxiomaticCircuits.m178_rat_mul_nonneg (ccClamp01_seq_nonneg s n) hsub_nn
  have hadd := _root_.AxiomaticCircuits.m178_rat_add_le_add_left hprod_nn 1
  rwa [add_zero] at hadd

private def ccLnSecDen_pos (u s : CauchyReal) : RealPos (ccLnSecDen u s) where
  idx := 0
  start := 0
  bound := fun n _ => by
    rw [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one]
    exact ccLnSecDen_seq_ge_one u s n

private theorem ccLnSecDen_ge_one (u s : CauchyReal) : realOne ≤ᵣ ccLnSecDen u s := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  have h1 := ccLnSecDen_seq_ge_one u s n
  have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) ((ccLnSecDen u s).seq n)
  rw [add_zero] at h2; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2

private def ccLnSecKernel (u s : CauchyReal) : CauchyReal :=
  realMul s (realInvPos (ccLnSecDen u s) (ccLnSecDen_pos u s))

private def ccLnSecKernelDeriv (u s : CauchyReal) : CauchyReal :=
  let invD := realInvPos (ccLnSecDen u s) (ccLnSecDen_pos u s)
  realMul invD invD

private theorem cc_invPos_secDen_le_one (u s : CauchyReal) :
    realAbs (realInvPos (ccLnSecDen u s) (ccLnSecDen_pos u s)) ≤ᵣ realOne := by
  have hle := cc_realInvPos_le_invSucc (ccLnSecDen_pos u s)
  have hnn := cc_realInvPos_nonneg (ccLnSecDen_pos u s)
  intro k
  obtain ⟨N1, hN1⟩ := hle (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hnn (2 * k + 1)
  refine ⟨natMax N1 N2, fun n hn => ?_⟩
  have hhi := hN1 n (Nat.le_trans (le_natMax_left _ _) hn)
  have hlo0 := hN2 n (Nat.le_trans (le_natMax_right _ _) hn)
  change ratAbs ((realInvPos (ccLnSecDen u s) (ccLnSecDen_pos u s)).seq n) ≤ 1 + invSucc k
  change (realInvPos (ccLnSecDen u s) (ccLnSecDen_pos u s)).seq n ≤ ratNatCast 1 + invSucc (2 * k + 1) at hhi
  change (0 : FieldLeanRat) ≤ (realInvPos (ccLnSecDen u s) (ccLnSecDen_pos u s)).seq n + invSucc (2 * k + 1) at hlo0
  rw [_root_.AxiomaticCircuits.ratNatCast_one] at hhi
  have hhi' : (realInvPos (ccLnSecDen u s) (ccLnSecDen_pos u s)).seq n ≤ 1 + invSucc k :=
    _root_.AxiomaticCircuits.m178_rat_le_trans hhi (_root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_le_invSucc (cc_le_two_mul_succ k)) 1)
  have hlo' : -(1 + invSucc k) ≤ (realInvPos (ccLnSecDen u s) (ccLnSecDen_pos u s)).seq n := by
    have h01 : (0 : FieldLeanRat) ≤ 1 := by
      have h := invSucc_nonneg 0; rwa [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h
    have hm1 : -(1 + invSucc (2 * k + 1)) ≤ -(invSucc (2 * k + 1)) := by
      rw [_root_.AxiomaticCircuits.shared_966_ct_neg_add_rev]
      have hp := cc_add_le_add_right (cc_neg_le_neg_rat h01) (-(invSucc (2 * k + 1)))
      rwa [neg_zero, zero_add] at hp
    have hstep : -(invSucc (2 * k + 1)) ≤ (realInvPos (ccLnSecDen u s) (ccLnSecDen_pos u s)).seq n := by
      have hp := cc_add_le_add_right hlo0 (-(invSucc (2 * k + 1)))
      rwa [zero_add, add_assoc, add_neg_cancel, add_zero] at hp
    have hk_le : -(1 + invSucc k) ≤ -(1 + invSucc (2 * k + 1)) :=
      cc_neg_le_neg_rat (_root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_le_invSucc (cc_le_two_mul_succ k)) 1)
    exact _root_.AxiomaticCircuits.m178_rat_le_trans hk_le (_root_.AxiomaticCircuits.m178_rat_le_trans hm1 hstep)
  exact ratAbs_le_iff.mpr ⟨hlo', hhi'⟩

/-- Uniform derivative `H_u'(s) = 1 / D_u(s)²` on `s ∈ [0, 1]` via exact rational fraction identity
    `s₂/D₂ - s₁/D₁ - (s₂ - s₁)/D₁² = -(d * (s₂ - s₁)²) / (D₂ * D₁²)`. -/
private theorem hasUniformDeriv_ccLnSecKernel (u : CauchyReal) :
    HasUniformDeriv (ccLnSecKernel u) (ccLnSecKernelDeriv u)
      realZero realOne
      (fun k => realBound (realSub (ccRealMax realOne u) realOne) * (k + 1) - 1) := by
  let d := realSub (ccRealMax realOne u) realOne
  let M := realBound d
  have hM_pos : 0 < M := realBound_pos d
  intro k s1 s2 hs1_0 hs1_1 hs2_0 hs2_1 hs
  have hc1 : ccClamp01 s1 ≈ᵣ s1 := ccClamp01_eq_of_unit hs1_0 hs1_1
  have hc2 : ccClamp01 s2 ≈ᵣ s2 := ccClamp01_eq_of_unit hs2_0 hs2_1
  let iD1 := realInvPos (ccLnSecDen u s1) (ccLnSecDen_pos u s1)
  let iD2 := realInvPos (ccLnSecDen u s2) (ccLnSecDen_pos u s2)
  have hident :
      realSub (realSub (ccLnSecKernel u s2) (ccLnSecKernel u s1))
        (realMul (ccLnSecKernelDeriv u s1) (realSub s2 s1)) ≈ᵣ
      realNeg (realMul d (realMul (realMul (realSub s2 s1) (realSub s2 s1))
        (realMul iD2 (realMul iD1 iD1)))) := by
    have hD1_eq : ccLnSecDen u s1 ≈ᵣ realAdd realOne (realMul s1 d) :=
      realAdd_congr (realEquiv_refl realOne) (realMul_congr hc1 (realEquiv_refl d))
    have hD2_eq : ccLnSecDen u s2 ≈ᵣ realAdd realOne (realMul s2 d) :=
      realAdd_congr (realEquiv_refl realOne) (realMul_congr hc2 (realEquiv_refl d))
    have h1_cancel : realMul (realAdd realOne (realMul s1 d)) iD1 ≈ᵣ realOne :=
      realEquiv_trans (realMul_congr (realEquiv_symm hD1_eq) (realEquiv_refl iD1))
        (realMul_invPos_cancel (ccLnSecDen u s1) (ccLnSecDen_pos u s1))
    have h2_cancel : realMul (realAdd realOne (realMul s2 d)) iD2 ≈ᵣ realOne :=
      realEquiv_trans (realMul_congr (realEquiv_symm hD2_eq) (realEquiv_refl iD2))
        (realMul_invPos_cancel (ccLnSecDen u s2) (ccLnSecDen_pos u s2))
    -- Cross-multiplying by `(1 + s₂ d) * (1 + s₁ d)²` collapses identically to `-d * (s₂ - s₁)²`:
    have hpoly :
        realMul
          (realSub (realSub (realMul s2 (realMul (realAdd realOne (realMul s1 d)) (realAdd realOne (realMul s1 d))))
                            (realMul s1 (realMul (realAdd realOne (realMul s2 d)) (realAdd realOne (realMul s1 d)))))
                   (realMul (realAdd realOne (realMul s2 d)) (realSub s2 s1)))
          (realMul iD2 (realMul iD1 iD1)) ≈ᵣ
        realNeg (realMul d (realMul (realMul (realSub s2 s1) (realSub s2 s1))
          (realMul iD2 (realMul iD1 iD1)))) :=
      fun j => ⟨0, fun n _ => by
        let a := s1.seq n; let b := s2.seq n; let c := d.seq n
        let w := (realMul iD2 (realMul iD1 iD1)).seq n
        change ratAbs ((((b * ((1 + a * c) * (1 + a * c)) - a * ((1 + b * c) * (1 + a * c))) -
          (1 + b * c) * (b - a)) * w) - (-(c * (((b - a) * (b - a)) * w)))) ≤ invSucc j
        have hring : ((b * ((1 + a * c) * (1 + a * c)) - a * ((1 + b * c) * (1 + a * c))) -
            (1 + b * c) * (b - a)) * w = -(c * (((b - a) * (b - a)) * w)) :=
          cc_ring_secant_num a b c w
        rw [hring, sub_self, ratAbs_zero]; exact invSucc_nonneg j⟩
    have hlhs :
        realMul
          (realSub (realSub (realMul s2 (realMul (realAdd realOne (realMul s1 d)) (realAdd realOne (realMul s1 d))))
                            (realMul s1 (realMul (realAdd realOne (realMul s2 d)) (realAdd realOne (realMul s1 d)))))
                   (realMul (realAdd realOne (realMul s2 d)) (realSub s2 s1)))
          (realMul iD2 (realMul iD1 iD1)) ≈ᵣ
        realSub (realSub (ccLnSecKernel u s2) (ccLnSecKernel u s1))
          (realMul (ccLnSecKernelDeriv u s1) (realSub s2 s1)) := by
      -- Distribute `iD2 * iD1²` into each of the 3 terms and cancel `(1 + s₁ d) * iD1 ≈ᵣ 1`, `(1 + s₂ d) * iD2 ≈ᵣ 1`
      have ht1 : realMul (realMul s2 (realMul (realAdd realOne (realMul s1 d)) (realAdd realOne (realMul s1 d))))
          (realMul iD2 (realMul iD1 iD1)) ≈ᵣ realMul s2 iD2 :=
        realEquiv_trans
          (cc_realMul_pair_sq s2 (realAdd realOne (realMul s1 d)) (realAdd realOne (realMul s1 d)) iD1 iD2)
          (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_congr h1_cancel h1_cancel))
            (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_one realOne))
              (realMul_one (realMul s2 iD2))))
      have ht2 : realMul (realMul s1 (realMul (realAdd realOne (realMul s2 d)) (realAdd realOne (realMul s1 d))))
          (realMul iD2 (realMul iD1 iD1)) ≈ᵣ realMul s1 iD1 :=
        realEquiv_trans
          (cc_realMul_pair_cross s1 (realAdd realOne (realMul s2 d)) (realAdd realOne (realMul s1 d)) iD1 iD2)
          (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_congr h2_cancel h1_cancel))
            (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_one realOne))
              (realMul_one (realMul s1 iD1))))
      have ht3 : realMul (realMul (realAdd realOne (realMul s2 d)) (realSub s2 s1))
          (realMul iD2 (realMul iD1 iD1)) ≈ᵣ realMul (realMul iD1 iD1) (realSub s2 s1) :=
        realEquiv_trans
          (cc_realMul_pair_drop (realAdd realOne (realMul s2 d)) (realSub s2 s1) iD1 iD2)
          (realEquiv_trans (realMul_congr (realEquiv_refl _) h2_cancel) (realMul_one _))
      have hdist3 := cc_realSub_sub_mul_right
        (realMul s2 (realMul (realAdd realOne (realMul s1 d)) (realAdd realOne (realMul s1 d))))
        (realMul s1 (realMul (realAdd realOne (realMul s2 d)) (realAdd realOne (realMul s1 d))))
        (realMul (realAdd realOne (realMul s2 d)) (realSub s2 s1))
        (realMul iD2 (realMul iD1 iD1))
      exact realEquiv_trans hdist3 (realSub_congr (realSub_congr ht1 ht2) ht3)
    exact realEquiv_trans (realEquiv_symm hlhs) hpoly
  -- Since `|iD1| ≤ᵣ 1` and `|iD2| ≤ᵣ 1`, `|iD2 * iD1²| ≤ᵣ 1`, leaving `M * |s2 - s1|² ≤ᵣ (1/(k+1)) * |s2 - s1|`
  have hi1 : realAbs iD1 ≤ᵣ realOne := cc_invPos_secDen_le_one u s1
  have hi2 : realAbs iD2 ≤ᵣ realOne := cc_invPos_secDen_le_one u s2
  have hi_prod : realAbs (realMul iD2 (realMul iD1 iD1)) ≤ᵣ realOne := by
    have hsq1 : realAbs (realMul iD1 iD1) ≤ᵣ realOne :=
      realLe_congr (realEquiv_symm (realAbs_mul iD1 iD1)) (realMul_one realOne)
        (cc_realMul_le_mul_of_nonneg (realAbs_nonneg iD1) (realAbs_nonneg iD1) hi1 hi1)
    exact realLe_congr (realEquiv_symm (realAbs_mul iD2 (realMul iD1 iD1))) (realMul_one realOne)
      (cc_realMul_le_mul_of_nonneg (realAbs_nonneg iD2) (realAbs_nonneg _) hi2 hsq1)
  have hd_bd : realAbs d ≤ᵣ realOfNat M := realAbs_le_realBound d
  have hsq_s : realAbs (realMul (realSub s2 s1) (realSub s2 s1)) ≈ᵣ
      realMul (realAbs (realSub s2 s1)) (realAbs (realSub s2 s1)) :=
    realAbs_mul (realSub s2 s1) (realSub s2 s1)
  have h_abs_rhs :
      realAbs (realNeg (realMul d (realMul (realMul (realSub s2 s1) (realSub s2 s1))
        (realMul iD2 (realMul iD1 iD1))))) ≤ᵣ
      realMul (realOfNat M) (realMul (realAbs (realSub s2 s1)) (realAbs (realSub s2 s1))) := by
    have h1 : realAbs (realNeg (realMul d (realMul (realMul (realSub s2 s1) (realSub s2 s1))
        (realMul iD2 (realMul iD1 iD1))))) ≈ᵣ
        realMul (realAbs d)
          (realMul (realMul (realAbs (realSub s2 s1)) (realAbs (realSub s2 s1)))
                   (realAbs (realMul iD2 (realMul iD1 iD1)))) :=
      realEquiv_trans (realAbs_neg _)
        (realEquiv_trans (realAbs_mul d _)
          (realMul_congr (realEquiv_refl (realAbs d))
            (realEquiv_trans (realAbs_mul (realMul (realSub s2 s1) (realSub s2 s1))
                (realMul iD2 (realMul iD1 iD1)))
              (realMul_congr hsq_s (realEquiv_refl _)))))
    have hinner_le :
        realMul (realMul (realAbs (realSub s2 s1)) (realAbs (realSub s2 s1)))
                (realAbs (realMul iD2 (realMul iD1 iD1))) ≤ᵣ
        realMul (realAbs (realSub s2 s1)) (realAbs (realSub s2 s1)) :=
      realLe_congr (realEquiv_refl _)
        (realMul_one (realMul (realAbs (realSub s2 s1)) (realAbs (realSub s2 s1))))
        (realMul_le_mul_of_nonneg_left
          (realMul_nonneg (realAbs_nonneg _) (realAbs_nonneg _)) hi_prod)
    exact realLe_trans (realLe_of_equiv h1)
      (realMul_le_mul_of_nonneg (realAbs_nonneg d)
        (realMul_nonneg (realAbs_nonneg _) (realAbs_nonneg _)) hd_bd hinner_le)
  have hM_scale : realMul (realOfNat M) (realAbs (realSub s2 s1)) ≤ᵣ realOfRat (invSucc k) := by
    have hm1 := realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg M) hs
    have hm2 : realMul (realOfNat M) (realOfRat (invSucc (M * (k + 1) - 1))) ≤ᵣ
        realOfRat (invSucc k) := by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      change ratNatCast M * invSucc (M * (k + 1) - 1) ≤ invSucc k + invSucc j
      have hpos : 1 ≤ M * (k + 1) := Nat.mul_pos hM_pos (Nat.succ_pos k)
      have hex : ratNatCast M * invSucc (M * (k + 1) - 1) = invSucc k := by
        rw [invSucc_eq_inv (M * (k + 1) - 1), _root_.AxiomaticCircuits.nat_sub_add_cancel hpos, ratNatCast_mul,
            cc_mul_inv_cancel_left (cc_ratNatCast_ne_zero_of_pos hM_pos)
                                   (cc_ratNatCast_ne_zero_of_pos (Nat.succ_pos k)),
            ← invSucc_eq_inv k]
      rw [hex]
      have hpad := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (invSucc k)
      rw [add_zero] at hpad; exact hpad
    exact realLe_trans hm1 hm2
  exact realLe_trans
    (realLe_of_equiv (realAbs_congr hident))
    (realLe_trans h_abs_rhs
      (realLe_congr (realMul_assoc (realOfNat M) _ _) (realEquiv_refl _)
        (realMul_le_mul_of_nonneg_right (realAbs_nonneg _) hM_scale)))

/-- Uniform continuity of `ccLnSecKernelDeriv u` on `[0, 1]` via Lipschitz difference of squares. -/
private theorem ccLnSecKernelDeriv_uc (u : CauchyReal) :
    let d := realSub (ccRealMax realOne u) realOne
    let M := realBound d
    UniformlyContinuousOn (ccLnSecKernelDeriv u) realZero realOne
      (fun k => 2 * M * (k + 1) - 1) := by
  intro d M k s1 s2 hs1_0 hs1_1 hs2_0 hs2_1 hs
  have hc1 : ccClamp01 s1 ≈ᵣ s1 := ccClamp01_eq_of_unit hs1_0 hs1_1
  have hc2 : ccClamp01 s2 ≈ᵣ s2 := ccClamp01_eq_of_unit hs2_0 hs2_1
  let iD1 := realInvPos (ccLnSecDen u s1) (ccLnSecDen_pos u s1)
  let iD2 := realInvPos (ccLnSecDen u s2) (ccLnSecDen_pos u s2)
  have hsub_inv : realSub iD2 iD1 ≈ᵣ
      realMul (realSub (ccLnSecDen u s1) (ccLnSecDen u s2)) (realMul iD2 iD1) :=
    cc_realInvPos_eq_sub (ccLnSecDen_pos u s2) (ccLnSecDen_pos u s1)
  have hden_diff : realSub (ccLnSecDen u s1) (ccLnSecDen u s2) ≈ᵣ
      realMul d (realSub s1 s2) := by
    have h1 : realSub (ccLnSecDen u s1) (ccLnSecDen u s2) ≈ᵣ
        realSub (realAdd realOne (realMul s1 d)) (realAdd realOne (realMul s2 d)) :=
      realSub_congr
        (realAdd_congr (realEquiv_refl _) (realMul_congr hc1 (realEquiv_refl d)))
        (realAdd_congr (realEquiv_refl _) (realMul_congr hc2 (realEquiv_refl d)))
    have h2 : realSub (realAdd realOne (realMul s1 d)) (realAdd realOne (realMul s2 d)) ≈ᵣ
        realMul d (realSub s1 s2) :=
      fun j => ⟨0, fun n _ => by
        change ratAbs (((1 + s1.seq n * d.seq n) - (1 + s2.seq n * d.seq n)) -
          d.seq n * (s1.seq n - s2.seq n)) ≤ invSucc j
        rw [cc_ring_add_cancel_left 1 (s1.seq n * d.seq n) (s2.seq n * d.seq n),
            ← cc_sub_mul_expand, mul_comm (s1.seq n - s2.seq n) (d.seq n),
            sub_self, ratAbs_zero]
        exact invSucc_nonneg j⟩
    exact realEquiv_trans h1 h2
  have hsq_diff : realSub (realMul iD2 iD2) (realMul iD1 iD1) ≈ᵣ
      realMul (realAdd iD2 iD1) (realSub iD2 iD1) :=
    fun j => ⟨0, fun n _ => by
      change ratAbs ((iD2.seq n * iD2.seq n - iD1.seq n * iD1.seq n) -
        (iD2.seq n + iD1.seq n) * (iD2.seq n - iD1.seq n)) ≤ invSucc j
      rw [cc_ring_diff_sq, sub_self, ratAbs_zero]
      exact invSucc_nonneg j⟩
  have hfull : realSub (ccLnSecKernelDeriv u s2) (ccLnSecKernelDeriv u s1) ≈ᵣ
      realMul (realMul (realAdd iD2 iD1) (realMul iD2 iD1)) (realMul d (realSub s1 s2)) :=
    realEquiv_trans hsq_diff
      (realEquiv_trans
        (realMul_congr (realEquiv_refl _)
          (realEquiv_trans hsub_inv (realMul_congr hden_diff (realEquiv_refl _))))
        (realEquiv_trans
          (realMul_congr (realEquiv_refl _) (realMul_comm (realMul d (realSub s1 s2)) (realMul iD2 iD1)))
          (realEquiv_symm (realMul_assoc (realAdd iD2 iD1) (realMul iD2 iD1) (realMul d (realSub s1 s2))))))
  have hi1 := cc_invPos_secDen_le_one u s1
  have hi2 := cc_invPos_secDen_le_one u s2
  have hsum2 : realAbs (realAdd iD2 iD1) ≤ᵣ realOfNat 2 :=
    realLe_congr (realEquiv_refl _)
      (by
        intro j; refine ⟨0, fun _ _ => ?_⟩
        change ratAbs ((1 + 1) - ((0 + 1) + 1)) ≤ invSucc j
        rw [zero_add, sub_self, ratAbs_zero]
        exact invSucc_nonneg j)
      (realLe_trans (realAbs_add_le iD2 iD1) (realAdd_le_add hi2 hi1))
  have hprod1 : realAbs (realMul iD2 iD1) ≤ᵣ realOne :=
    realLe_congr (realEquiv_symm (realAbs_mul iD2 iD1)) (realMul_one realOne)
      (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _) hi2 hi1)
  have hfac2 : realAbs (realMul (realAdd iD2 iD1) (realMul iD2 iD1)) ≤ᵣ realOfNat 2 :=
    realLe_congr (realEquiv_symm (realAbs_mul _ _)) (realMul_one (realOfNat 2))
      (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _) hsum2 hprod1)
  have hd_bd : realAbs d ≤ᵣ realOfNat M := realAbs_le_realBound d
  have h2M : realMul (realOfNat 2) (realOfNat M) ≈ᵣ realOfNat (2 * M) := by
    intro j; refine ⟨0, fun _ _ => ?_⟩
    change ratAbs ((ratNatCast 2 * ratNatCast M) - ratNatCast (2 * M)) ≤ invSucc j
    rw [← ratNatCast_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg j
  have h_tot_bd : realAbs (realSub (ccLnSecKernelDeriv u s2) (ccLnSecKernelDeriv u s1)) ≤ᵣ
      realMul (realOfNat (2 * M)) (realAbs (realSub s2 s1)) := by
    have h_abs1 := realEquiv_trans (realAbs_congr hfull)
      (realEquiv_trans (realAbs_mul _ _)
        (realMul_congr (realEquiv_refl _)
          (realEquiv_trans (realAbs_mul d _)
            (realMul_congr (realEquiv_refl _) (realAbs_sub_comm s1 s2)))))
    have hm_inner := cc_realMul_le_mul_of_nonneg (realAbs_nonneg _)
      (realMul_nonneg (realAbs_nonneg d) (realAbs_nonneg (realSub s2 s1))) hfac2
      (realMul_le_mul_of_nonneg_right (realAbs_nonneg (realSub s2 s1)) hd_bd)
    exact realLe_trans (realLe_of_equiv h_abs1)
      (realLe_congr (realEquiv_refl _)
        (realEquiv_trans (realEquiv_symm (realMul_assoc (realOfNat 2) (realOfNat M) (realAbs (realSub s2 s1))))
          (realMul_congr h2M (realEquiv_refl _)))
        hm_inner)
  have h2M_pos : 0 < 2 * M := Nat.mul_pos (Nat.succ_pos 1) (realBound_pos d)
  have h_fin : realMul (realOfNat (2 * M)) (realOfRat (invSucc (2 * M * (k + 1) - 1))) ≤ᵣ
      realOfRat (invSucc k) := by
    intro j; refine ⟨0, fun _ _ => ?_⟩
    change ratNatCast (2 * M) * invSucc (2 * M * (k + 1) - 1) ≤ invSucc k + invSucc j
    have hp : 1 ≤ 2 * M * (k + 1) := Nat.mul_pos h2M_pos (Nat.succ_pos k)
    have hex : ratNatCast (2 * M) * invSucc (2 * M * (k + 1) - 1) = invSucc k := by
      rw [invSucc_eq_inv (2 * M * (k + 1) - 1), _root_.AxiomaticCircuits.nat_sub_add_cancel hp,
          ratNatCast_mul (2 * M) (k + 1),
          cc_mul_inv_cancel_left (cc_ratNatCast_ne_zero_of_pos h2M_pos)
                                 (cc_ratNatCast_ne_zero_of_pos (Nat.succ_pos k)),
          ← invSucc_eq_inv k]
    rw [hex]
    have hpad := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (invSucc k)
    rw [add_zero] at hpad; exact hpad
  exact realLe_trans h_tot_bd (realLe_trans (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg (2 * M)) hs) h_fin)

/-- Exact `[0, 1]` integral evaluation `∫_0^1 ds / D_u(s)² ≈ᵣ 1 / max(1, u)` via `ftc_constructive`! -/
private theorem ccLnSecKernelDeriv_integral_eq_inv (u : CauchyReal) :
    constructiveIntegral (ccLnSecKernelDeriv u) realZero realOne _root_.AxiomaticCircuits.shared_754_realZero_le_one
      (ccLnSecKernelDeriv_uc u) ≈ᵣ
    realInvFrom realOne ccRealPos_one (ccRealMax realOne u) := by
  have hftc := ftc_constructive _root_.AxiomaticCircuits.shared_754_realZero_le_one
    (hasUniformDeriv_ccLnSecKernel u) (ccLnSecKernelDeriv_uc u)
  have h0 : ccLnSecKernel u realZero ≈ᵣ realZero :=
    realMul_zero_left _
  have h1 : ccLnSecKernel u realOne ≈ᵣ
      realInvFrom realOne ccRealPos_one (ccRealMax realOne u) := by
    have hc1 : ccClamp01 realOne ≈ᵣ realOne :=
      ccClamp01_eq_of_unit _root_.AxiomaticCircuits.shared_754_realZero_le_one (realLe_refl realOne)
    have hden1 : ccLnSecDen u realOne ≈ᵣ ccRealMax realOne u := by
      have hm : realAdd realOne (realMul realOne (realSub (ccRealMax realOne u) realOne)) ≈ᵣ
          ccRealMax realOne u :=
        fun j => ⟨0, fun n _ => by
          change ratAbs ((1 + 1 * ((ccRealMax realOne u).seq n - 1)) -
            (ccRealMax realOne u).seq n) ≤ invSucc j
          rw [one_mul, add_comm 1 ((ccRealMax realOne u).seq n - 1),
              sub_add_cancel, sub_self, ratAbs_zero]
          exact invSucc_nonneg j⟩
      exact realEquiv_trans
        (realAdd_congr (realEquiv_refl _) (realMul_congr hc1 (realEquiv_refl _))) hm
    have hinv_eq : realInvPos (ccLnSecDen u realOne) (ccLnSecDen_pos u realOne) ≈ᵣ
        realInvFrom realOne ccRealPos_one (ccRealMax realOne u) := by
      have h1a := realEquiv_symm
        (realInvFrom_eq_invPos realOne ccRealPos_one (ccLnSecDen_pos u realOne)
          (ccLnSecDen_ge_one u realOne))
      have h1b := realInvFrom_congr realOne ccRealPos_one
        (ccLnSecDen_ge_one u realOne) (cc_le_realMax_left realOne u) hden1
      exact realEquiv_trans h1a h1b
    exact realEquiv_trans
      (realMul_congr (realEquiv_refl realOne) hinv_eq)
      (realEquiv_trans (realMul_comm realOne _) (realMul_one _))
  exact realEquiv_trans hftc
    (realEquiv_trans (realSub_congr h1 h0) (realSub_zero _))

/-- Termwise Riemann-sum secant remainder identity at common partition size `N`:
    `|(riemannSum (1/t) 1 ym N - riemannSum (1/t) 1 xm N) - (ym - xm) * riemannSum H'_{xm} 0 1 N| ≤ᵣ |ym - xm|²`. -/
private def ccLnSecTermDiff (xm ym : CauchyReal) (N i : Nat) : CauchyReal :=
  let si := gridPoint realZero realOne N i
  realSub
    (realSub
      (realMul (realSub ym realOne) (realInvFrom realOne ccRealPos_one (gridPoint realOne ym N i)))
      (realMul (realSub xm realOne) (realInvFrom realOne ccRealPos_one (gridPoint realOne xm N i))))
    (realMul (realSub ym xm) (ccLnSecKernelDeriv xm si))

private theorem cc_riemannSum_ln_secant_term (xm ym : CauchyReal)
    (hxm1 : realOne ≤ᵣ xm) (hym1 : realOne ≤ᵣ ym) (N i : Nat) (hi : i < N + 1) :
    realAbs (ccLnSecTermDiff xm ym N i) ≤ᵣ
      realMul (realAbs (realSub ym xm)) (realAbs (realSub ym xm)) := by
    let termDiff := ccLnSecTermDiff xm ym N
    let si := gridPoint realZero realOne N i
    have hsi0 : realZero ≤ᵣ si := by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      change (0 : FieldLeanRat) ≤ (0 + ratNatCast i * ((1 - 0) * invSucc N)) + invSucc j
      have h01 : (0 : FieldLeanRat) ≤ 1 := by
        have h := invSucc_nonneg 0; rwa [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h
      rw [sub_zero, zero_add]
      have hnn := _root_.AxiomaticCircuits.m178_rat_mul_nonneg (ratNatCast_nonneg i) (_root_.AxiomaticCircuits.m178_rat_mul_nonneg h01 (invSucc_nonneg N))
      exact _root_.AxiomaticCircuits.m178_rat_add_le_add hnn (invSucc_nonneg j) |> fun h => by rwa [zero_add] at h
    have hsi1 : si ≤ᵣ realOne := by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      change (0 + ratNatCast i * ((1 - 0) * invSucc N)) ≤ 1 + invSucc j
      rw [zero_add, sub_zero, one_mul]
      have hi_le : ratNatCast i ≤ ratNatCast (N + 1) :=
        _root_.AxiomaticCircuits.ratNatCast_le_mono (Nat.le_of_lt hi)
      have hm := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right hi_le (invSucc_nonneg N)
      have hinv1 : ratNatCast (N + 1) * invSucc N = 1 := by
        rw [invSucc_eq_inv N, mul_inv_cancel (cc_ratNatCast_ne_zero_of_pos (Nat.succ_pos N))]
      rw [hinv1] at hm
      exact _root_.AxiomaticCircuits.m178_rat_le_trans hm (by
        have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) 1
        rwa [add_zero] at hp)
    have hclamp_si : ccClamp01 si ≈ᵣ si := ccClamp01_eq_of_unit hsi0 hsi1
    have hgx : gridPoint realOne xm N i ≈ᵣ ccLnSecDen xm si := by
      have hmx : ccRealMax realOne xm ≈ᵣ xm := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hxm1
      have h1 : ccLnSecDen xm si ≈ᵣ realAdd realOne (realMul si (realSub xm realOne)) :=
        realAdd_congr (realEquiv_refl _) (realMul_congr hclamp_si (realSub_congr hmx (realEquiv_refl _)))
      have h2 : gridPoint realOne xm N i ≈ᵣ realAdd realOne (realMul si (realSub xm realOne)) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
          change 1 + ratNatCast i * ((xm.seq n - 1) * invSucc N) =
                 1 + (0 + ratNatCast i * ((1 - 0) * invSucc N)) * (xm.seq n - 1)
          rw [zero_add, sub_zero, one_mul, mul_comm (xm.seq n - 1) (invSucc N), mul_assoc]
      exact realEquiv_trans h2 (realEquiv_symm h1)
    have hgy : gridPoint realOne ym N i ≈ᵣ ccLnSecDen ym si := by
      have hmy : ccRealMax realOne ym ≈ᵣ ym := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hym1
      have h1 : ccLnSecDen ym si ≈ᵣ realAdd realOne (realMul si (realSub ym realOne)) :=
        realAdd_congr (realEquiv_refl _) (realMul_congr hclamp_si (realSub_congr hmy (realEquiv_refl _)))
      have h2 : gridPoint realOne ym N i ≈ᵣ realAdd realOne (realMul si (realSub ym realOne)) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
          change 1 + ratNatCast i * ((ym.seq n - 1) * invSucc N) =
                 1 + (0 + ratNatCast i * ((1 - 0) * invSucc N)) * (ym.seq n - 1)
          rw [zero_add, sub_zero, one_mul, mul_comm (ym.seq n - 1) (invSucc N), mul_assoc]
      exact realEquiv_trans h2 (realEquiv_symm h1)
    let iDx := realInvPos (ccLnSecDen xm si) (ccLnSecDen_pos xm si)
    let iDy := realInvPos (ccLnSecDen ym si) (ccLnSecDen_pos ym si)
    have hinv_x : realInvFrom realOne ccRealPos_one (gridPoint realOne xm N i) ≈ᵣ iDx :=
      realEquiv_trans
        (realInvFrom_congr realOne ccRealPos_one
          (realLe_congr (realEquiv_refl _) (realEquiv_symm hgx) (ccLnSecDen_ge_one xm si))
          (ccLnSecDen_ge_one xm si) hgx)
        (realInvFrom_eq_invPos realOne ccRealPos_one (ccLnSecDen_pos xm si) (ccLnSecDen_ge_one xm si))
    have hinv_y : realInvFrom realOne ccRealPos_one (gridPoint realOne ym N i) ≈ᵣ iDy :=
      realEquiv_trans
        (realInvFrom_congr realOne ccRealPos_one
          (realLe_congr (realEquiv_refl _) (realEquiv_symm hgy) (ccLnSecDen_ge_one ym si))
          (ccLnSecDen_ge_one ym si) hgy)
        (realInvFrom_eq_invPos realOne ccRealPos_one (ccLnSecDen_pos ym si) (ccLnSecDen_ge_one ym si))
    have hcx_cancel : realMul (realAdd realOne (realMul si (realSub xm realOne))) iDx ≈ᵣ realOne := by
      have hmx : ccRealMax realOne xm ≈ᵣ xm := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hxm1
      have hden_eq : realAdd realOne (realMul si (realSub xm realOne)) ≈ᵣ ccLnSecDen xm si :=
        realEquiv_symm (realAdd_congr (realEquiv_refl _)
          (realMul_congr hclamp_si (realSub_congr hmx (realEquiv_refl _))))
      exact realEquiv_trans (realMul_congr hden_eq (realEquiv_refl iDx))
        (realMul_invPos_cancel (ccLnSecDen xm si) (ccLnSecDen_pos xm si))
    have hcy_cancel : realMul (realAdd realOne (realMul si (realSub ym realOne))) iDy ≈ᵣ realOne := by
      have hmy : ccRealMax realOne ym ≈ᵣ ym := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hym1
      have hden_eq : realAdd realOne (realMul si (realSub ym realOne)) ≈ᵣ ccLnSecDen ym si :=
        realEquiv_symm (realAdd_congr (realEquiv_refl _)
          (realMul_congr hclamp_si (realSub_congr hmy (realEquiv_refl _))))
      exact realEquiv_trans (realMul_congr hden_eq (realEquiv_refl iDy))
        (realMul_invPos_cancel (ccLnSecDen ym si) (ccLnSecDen_pos ym si))
    have hterm_id : termDiff i ≈ᵣ
        realNeg (realMul (ccClamp01 si)
          (realMul (realMul (realSub ym xm) (realSub ym xm))
                   (realMul iDy (realMul iDx iDx)))) := by
      -- Exact polynomial numerator identity `((ym-1)*(1+s(xm-1))² - (xm-1)*(1+s(ym-1))*(1+s(xm-1))) - (ym-xm)*(1+s(ym-1)) = -s*(ym-xm)²`
      have hnum :
          realMul
            (realSub
              (realSub
                (realMul (realSub ym realOne)
                  (realMul (realAdd realOne (realMul si (realSub xm realOne)))
                           (realAdd realOne (realMul si (realSub xm realOne)))))
                (realMul (realSub xm realOne)
                  (realMul (realAdd realOne (realMul si (realSub ym realOne)))
                           (realAdd realOne (realMul si (realSub xm realOne))))))
              (realMul (realSub ym xm)
                (realAdd realOne (realMul si (realSub ym realOne)))))
            (realMul iDy (realMul iDx iDx)) ≈ᵣ
          realNeg (realMul si
            (realMul (realMul (realSub ym xm) (realSub ym xm))
                     (realMul iDy (realMul iDx iDx)))) :=
        fun j => ⟨0, fun n _ => by
          let a := xm.seq n - 1
          let b := ym.seq n - 1
          let c := si.seq n
          let w := (realMul iDy (realMul iDx iDx)).seq n
          have hba : b - a = ym.seq n - xm.seq n :=
            cc_ring_add_cancel_right (ym.seq n) (xm.seq n) (-1)
          have hring := cc_ring_secant_num a b c w
          change ratAbs ((((b * ((1 + c * a) * (1 + c * a)) - a * ((1 + c * b) * (1 + c * a))) -
            (ym.seq n - xm.seq n) * (1 + c * b)) * w) -
            (-(c * (((ym.seq n - xm.seq n) * (ym.seq n - xm.seq n)) * w)))) ≤ invSucc j
          rw [← hba, mul_comm c a, mul_comm c b, mul_comm (b - a) (1 + b * c),
              hring, sub_self, ratAbs_zero]
          exact invSucc_nonneg j⟩
      have h_unpack :
          realMul
            (realSub
              (realSub
                (realMul (realSub ym realOne)
                  (realMul (realAdd realOne (realMul si (realSub xm realOne)))
                           (realAdd realOne (realMul si (realSub xm realOne)))))
                (realMul (realSub xm realOne)
                  (realMul (realAdd realOne (realMul si (realSub ym realOne)))
                           (realAdd realOne (realMul si (realSub xm realOne))))))
              (realMul (realSub ym xm)
                (realAdd realOne (realMul si (realSub ym realOne)))))
            (realMul iDy (realMul iDx iDx)) ≈ᵣ
          termDiff i := by
        have hp1 : realMul
            (realMul (realSub ym realOne)
              (realMul (realAdd realOne (realMul si (realSub xm realOne)))
                       (realAdd realOne (realMul si (realSub xm realOne)))))
            (realMul iDy (realMul iDx iDx)) ≈ᵣ
            realMul (realSub ym realOne) (realInvFrom realOne ccRealPos_one (gridPoint realOne ym N i)) :=
          realEquiv_trans
            (cc_realMul_pair_sq (realSub ym realOne)
              (realAdd realOne (realMul si (realSub xm realOne)))
              (realAdd realOne (realMul si (realSub xm realOne))) iDx iDy)
            (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_congr hcx_cancel hcx_cancel))
              (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_one realOne))
                (realEquiv_trans (realMul_one _)
                  (realMul_congr (realEquiv_refl _) (realEquiv_symm hinv_y)))))
        have hp2 : realMul
            (realMul (realSub xm realOne)
              (realMul (realAdd realOne (realMul si (realSub ym realOne)))
                       (realAdd realOne (realMul si (realSub xm realOne)))))
            (realMul iDy (realMul iDx iDx)) ≈ᵣ
            realMul (realSub xm realOne) (realInvFrom realOne ccRealPos_one (gridPoint realOne xm N i)) :=
          realEquiv_trans
            (cc_realMul_pair_cross (realSub xm realOne)
              (realAdd realOne (realMul si (realSub ym realOne)))
              (realAdd realOne (realMul si (realSub xm realOne))) iDx iDy)
            (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_congr hcy_cancel hcx_cancel))
              (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_one realOne))
                (realEquiv_trans (realMul_one _)
                  (realMul_congr (realEquiv_refl _) (realEquiv_symm hinv_x)))))
        have hp3 : realMul
            (realMul (realSub ym xm) (realAdd realOne (realMul si (realSub ym realOne))))
            (realMul iDy (realMul iDx iDx)) ≈ᵣ
            realMul (realSub ym xm) (ccLnSecKernelDeriv xm si) :=
          realEquiv_trans
            (cc_realMul_pair_drop2 (realSub ym xm)
              (realAdd realOne (realMul si (realSub ym realOne))) iDx iDy)
            (realEquiv_trans (realMul_congr (realEquiv_refl _) hcy_cancel) (realMul_one _))
        have hdist := cc_realSub_sub_mul_right
          (realMul (realSub ym realOne)
            (realMul (realAdd realOne (realMul si (realSub xm realOne)))
                     (realAdd realOne (realMul si (realSub xm realOne)))))
          (realMul (realSub xm realOne)
            (realMul (realAdd realOne (realMul si (realSub ym realOne)))
                     (realAdd realOne (realMul si (realSub xm realOne)))))
          (realMul (realSub ym xm)
            (realAdd realOne (realMul si (realSub ym realOne))))
          (realMul iDy (realMul iDx iDx))
        exact realEquiv_trans hdist (realSub_congr (realSub_congr hp1 hp2) hp3)
      exact realEquiv_trans (realEquiv_symm h_unpack)
        (realEquiv_trans hnum
          (realNeg_congr (realMul_congr (realEquiv_symm hclamp_si) (realEquiv_refl _))))
    have h_abs_si : realAbs (ccClamp01 si) ≤ᵣ realOne := by
      intro j; refine ⟨0, fun m _ => ?_⟩
      change ratAbs ((ccClamp01 si).seq m) ≤ 1 + invSucc j
      rw [ratAbs_of_nonneg (ccClamp01_seq_nonneg si m)]
      have h1 := ccClamp01_seq_le_one si m
      have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) 1
      rw [add_zero] at h2; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2
    have hix := cc_invPos_secDen_le_one xm si
    have hiy := cc_invPos_secDen_le_one ym si
    have hiprod : realAbs (realMul iDy (realMul iDx iDx)) ≤ᵣ realOne := by
      have hsqx : realAbs (realMul iDx iDx) ≤ᵣ realOne :=
        realLe_congr (realEquiv_symm (realAbs_mul iDx iDx)) (realMul_one realOne)
          (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _) hix hix)
      exact realLe_congr (realEquiv_symm (realAbs_mul iDy _)) (realMul_one realOne)
        (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _) hiy hsqx)
    have hunit_fac : realAbs (realMul (ccClamp01 si) (realMul iDy (realMul iDx iDx))) ≤ᵣ realOne :=
      realLe_congr (realEquiv_symm (realAbs_mul _ _)) (realMul_one realOne)
        (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _) h_abs_si hiprod)
    have hre_abs : realAbs (termDiff i) ≈ᵣ
        realMul (realMul (realAbs (realSub ym xm)) (realAbs (realSub ym xm)))
                (realAbs (realMul (ccClamp01 si) (realMul iDy (realMul iDx iDx)))) := by
      have hre_mul : realNeg (realMul (ccClamp01 si)
          (realMul (realMul (realSub ym xm) (realSub ym xm))
                   (realMul iDy (realMul iDx iDx)))) ≈ᵣ
          realNeg (realMul (realMul (realSub ym xm) (realSub ym xm))
                           (realMul (ccClamp01 si) (realMul iDy (realMul iDx iDx)))) :=
        realNeg_congr (realEquiv_trans
          (realEquiv_symm (realMul_assoc _ _ _))
          (realEquiv_trans (realMul_congr (realMul_comm _ _) (realEquiv_refl _))
            (realMul_assoc _ _ _)))
      exact realEquiv_trans (realAbs_congr (realEquiv_trans hterm_id hre_mul))
        (realEquiv_trans (realAbs_neg _)
          (realEquiv_trans (realAbs_mul _ _)
            (realMul_congr (realAbs_mul (realSub ym xm) (realSub ym xm)) (realEquiv_refl _))))
    exact realLe_trans (realLe_of_equiv hre_abs)
      (realLe_congr (realEquiv_refl _) (realMul_one _)
        (realMul_le_mul_of_nonneg_left
          (realMul_nonneg (realAbs_nonneg _) (realAbs_nonneg _)) hunit_fac))

/-- Finite Riemann-sum quadratic secant identity for `realLn`:
    `|(riemannSum (1/t) 1 ym N - riemannSum (1/t) 1 xm N) - (ym - xm) * riemannSum H'_{xm} 0 1 N| ≤ᵣ |ym - xm|²`. -/
private theorem cc_riemannSum_ln_secant_quad (xm ym : CauchyReal)
    (hxm1 : realOne ≤ᵣ xm) (hym1 : realOne ≤ᵣ ym) (N : Nat) :
    realAbs (realSub
      (realSub (riemannSum (realInvFrom realOne ccRealPos_one) realOne ym N)
               (riemannSum (realInvFrom realOne ccRealPos_one) realOne xm N))
      (realMul (realSub ym xm) (riemannSum (ccLnSecKernelDeriv xm) realZero realOne N))) ≤ᵣ
    realMul (realAbs (realSub ym xm)) (realAbs (realSub ym xm)) := by
  let termDiff := ccLnSecTermDiff xm ym N
  have hterm_le : ∀ i : Nat, i < N + 1 →
      realAbs (termDiff i) ≤ᵣ realMul (realAbs (realSub ym xm)) (realAbs (realSub ym xm)) :=
    fun i hi => cc_riemannSum_ln_secant_term xm ym hxm1 hym1 N i hi
  -- Factor `1 / (N + 1) = realOfRat (invSucc N)` out of `riemannSum` and sum `N + 1` bounded terms
  have h_sum_eq :
      realSub
        (realSub (riemannSum (realInvFrom realOne ccRealPos_one) realOne ym N)
                 (riemannSum (realInvFrom realOne ccRealPos_one) realOne xm N))
        (realMul (realSub ym xm) (riemannSum (ccLnSecKernelDeriv xm) realZero realOne N)) ≈ᵣ
      realMul (realOfRat (invSucc N)) (realSum termDiff (N + 1)) := by
    have hstep_y : riemannSum (realInvFrom realOne ccRealPos_one) realOne ym N ≈ᵣ
        realMul (realOfRat (invSucc N))
          (realSum (fun i => realMul (realSub ym realOne)
            (realInvFrom realOne ccRealPos_one (gridPoint realOne ym N i))) (N + 1)) := by
      have hre : riemannSum (realInvFrom realOne ccRealPos_one) realOne ym N ≈ᵣ
          realMul (realOfRat (invSucc N))
            (realMul (realSub ym realOne)
              (realSum (fun i => realInvFrom realOne ccRealPos_one (gridPoint realOne ym N i)) (N + 1))) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
          let S := (realSum (fun i => realInvFrom realOne ccRealPos_one (gridPoint realOne ym N i)) (N + 1)).seq n
          let d := (realSub ym realOne).seq n
          change S * (d * invSucc N) = invSucc N * (d * S)
          rw [mul_comm S (d * invSucc N), mul_assoc d (invSucc N) S,
              mul_comm d (invSucc N * S), mul_assoc (invSucc N) S d, mul_comm S d]
      exact realEquiv_trans hre
        (realMul_congr (realEquiv_refl _) (realEquiv_symm (realSum_mul_left _ _ (N + 1))))
    have hstep_x : riemannSum (realInvFrom realOne ccRealPos_one) realOne xm N ≈ᵣ
        realMul (realOfRat (invSucc N))
          (realSum (fun i => realMul (realSub xm realOne)
            (realInvFrom realOne ccRealPos_one (gridPoint realOne xm N i))) (N + 1)) := by
      have hre : riemannSum (realInvFrom realOne ccRealPos_one) realOne xm N ≈ᵣ
          realMul (realOfRat (invSucc N))
            (realMul (realSub xm realOne)
              (realSum (fun i => realInvFrom realOne ccRealPos_one (gridPoint realOne xm N i)) (N + 1))) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
          let S := (realSum (fun i => realInvFrom realOne ccRealPos_one (gridPoint realOne xm N i)) (N + 1)).seq n
          let d := (realSub xm realOne).seq n
          change S * (d * invSucc N) = invSucc N * (d * S)
          rw [mul_comm S (d * invSucc N), mul_assoc d (invSucc N) S,
              mul_comm d (invSucc N * S), mul_assoc (invSucc N) S d, mul_comm S d]
      exact realEquiv_trans hre
        (realMul_congr (realEquiv_refl _) (realEquiv_symm (realSum_mul_left _ _ (N + 1))))
    have hstep_k : realMul (realSub ym xm) (riemannSum (ccLnSecKernelDeriv xm) realZero realOne N) ≈ᵣ
        realMul (realOfRat (invSucc N))
          (realSum (fun i => realMul (realSub ym xm)
            (ccLnSecKernelDeriv xm (gridPoint realZero realOne N i))) (N + 1)) := by
      unfold riemannSum
      have hs01 : stepSize realZero realOne N ≈ᵣ realOfRat (invSucc N) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun _ => by
          change (1 - 0) * invSucc N = invSucc N
          rw [sub_zero, one_mul]
      have hre_k : realMul (realSub ym xm)
          (realMul (realSum (fun i => ccLnSecKernelDeriv xm (gridPoint realZero realOne N i)) (N + 1))
                   (realOfRat (invSucc N))) ≈ᵣ
          realMul (realOfRat (invSucc N))
            (realMul (realSub ym xm)
              (realSum (fun i => ccLnSecKernelDeriv xm (gridPoint realZero realOne N i)) (N + 1))) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
          let d := (realSub ym xm).seq n
          let S := (realSum (fun i => ccLnSecKernelDeriv xm (gridPoint realZero realOne N i)) (N + 1)).seq n
          change d * (S * invSucc N) = invSucc N * (d * S)
          rw [mul_comm S (invSucc N), ← mul_assoc d (invSucc N) S, mul_comm d (invSucc N), mul_assoc]
      exact realEquiv_trans
        (realMul_congr (realEquiv_refl _) (realMul_congr (realEquiv_refl _) hs01))
        (realEquiv_trans hre_k
          (realMul_congr (realEquiv_refl _) (realEquiv_symm (realSum_mul_left _ _ (N + 1)))))
    have hlin_sum : ∀ K : Nat,
        realSub
          (realSub
            (realSum (fun i => realMul (realSub ym realOne)
              (realInvFrom realOne ccRealPos_one (gridPoint realOne ym N i))) K)
            (realSum (fun i => realMul (realSub xm realOne)
              (realInvFrom realOne ccRealPos_one (gridPoint realOne xm N i))) K))
          (realSum (fun i => realMul (realSub ym xm)
            (ccLnSecKernelDeriv xm (gridPoint realZero realOne N i))) K) ≈ᵣ
        realSum termDiff K := by
      intro K
      induction K with
      | zero =>
          exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun _ => by
            change ((0 - 0) - 0 : FieldLeanRat) = 0
            rw [sub_zero, sub_zero]
      | succ K ih =>
          have hre : ∀ a1 a2 b1 b2 c1 c2 : CauchyReal,
              realSub (realSub (realAdd a1 a2) (realAdd b1 b2)) (realAdd c1 c2) ≈ᵣ
              realAdd (realSub (realSub a1 b1) c1) (realSub (realSub a2 b2) c2) :=
            fun a1 a2 b1 b2 c1 c2 => _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
              change ((a1.seq n + a2.seq n) - (b1.seq n + b2.seq n)) - (c1.seq n + c2.seq n) =
                     ((a1.seq n - b1.seq n) - c1.seq n) + ((a2.seq n - b2.seq n) - c2.seq n)
              rw [sub_eq_add_neg (a1.seq n + a2.seq n), sub_eq_add_neg _ (c1.seq n + c2.seq n),
                  _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev (b1.seq n) (b2.seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev (c1.seq n) (c2.seq n),
                  add_add_add_comm (a1.seq n) (a2.seq n) (-b1.seq n) (-b2.seq n),
                  add_add_add_comm (a1.seq n + -b1.seq n) (a2.seq n + -b2.seq n) (-c1.seq n) (-c2.seq n),
                  ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
          exact realEquiv_trans (hre _ _ _ _ _ _) (realAdd_congr ih (realEquiv_refl _))
    exact realEquiv_trans (realSub_congr (realSub_congr hstep_y hstep_x) hstep_k)
      (realEquiv_trans (cc_realMul_sub_sub_left (realOfRat (invSucc N)) _ _ _)
        (realMul_congr (realEquiv_refl _) (hlin_sum (N + 1))))
  let C := realMul (realAbs (realSub ym xm)) (realAbs (realSub ym xm))
  have hsum_bd : realAbs (realSum termDiff (N + 1)) ≤ᵣ realMul (realOfNat (N + 1)) C :=
    realSum_abs_le_const (N + 1) hterm_le
  have hinv_cancel : realMul (realOfRat (invSucc N)) (realMul (realOfNat (N + 1)) C) ≈ᵣ C := by
    have hn_inv : realMul (realOfRat (invSucc N)) (realOfNat (N + 1)) ≈ᵣ realOne := by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      change ratAbs ((invSucc N * ratNatCast (N + 1)) - 1) ≤ invSucc j
      rw [mul_comm, invSucc_eq_inv N, mul_inv_cancel (cc_ratNatCast_ne_zero_of_pos (Nat.succ_pos N)),
          sub_self, ratAbs_zero]
      exact invSucc_nonneg j
    exact realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
      (realEquiv_trans (realMul_congr hn_inv (realEquiv_refl C))
        (realEquiv_trans (realMul_comm realOne C) (realMul_one C)))
  have habs_invN : realAbs (realOfRat (invSucc N)) ≈ᵣ realOfRat (invSucc N) := by
    intro j; refine ⟨0, fun _ _ => ?_⟩
    change ratAbs (ratAbs (invSucc N) - invSucc N) ≤ invSucc j
    rw [ratAbs_of_nonneg (invSucc_nonneg N), sub_self, ratAbs_zero]; exact invSucc_nonneg j
  exact realLe_trans
    (realLe_of_equiv (realEquiv_trans (realAbs_congr h_sum_eq)
      (realEquiv_trans (realAbs_mul _ _) (realMul_congr habs_invN (realEquiv_refl _)))))
    (realLe_congr (realEquiv_refl _) hinv_cancel
      (realMul_le_mul_of_nonneg_left (realOfRat_invSucc_nonneg N) hsum_bd))

/-- **Uniform Derivative of `realLnFrom` on `[1, ∞)`** with exact linear modulus `ω(k) = k`,
    obtained by passing `cc_riemannSum_ln_secant_quad` to the `N → ∞` limit via
    `constructiveIntegral_tendsto` (`L1430`) and `ccLnSecKernelDeriv_integral_eq_inv`
    with exact `7/8 ≤ 1` error budget (`7 * invSucc (8*j + 7) ≤ invSucc j`). -/
theorem hasUniformDeriv_lnFrom_one (a b : CauchyReal) (ha1 : realOne ≤ᵣ a) :
    HasUniformDeriv (realLnFrom realOne ccRealPos_one) (realInvFrom realOne ccRealPos_one)
      a b (fun k => k) := by
  intro k x y hax _ hay _ hxy
  have hx1 : realOne ≤ᵣ x := realLe_trans ha1 hax
  have hy1 : realOne ≤ᵣ y := realLe_trans ha1 hay
  let xm := ccRealMax realOne x
  let ym := ccRealMax realOne y
  have hxm1 : realOne ≤ᵣ xm := cc_le_realMax_left realOne x
  have hym1 : realOne ≤ᵣ ym := cc_le_realMax_left realOne y
  have hxm_x : xm ≈ᵣ x := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hx1
  have hym_y : ym ≈ᵣ y := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hy1
  have hln_x : realLnFrom realOne ccRealPos_one x ≈ᵣ realLn xm hxm1 :=
    realLnPos_eq_realLn_of_ge_one (ccRealMaxPos realOne ccRealPos_one x) hxm1
  have hln_y : realLnFrom realOne ccRealPos_one y ≈ᵣ realLn ym hym1 :=
    realLnPos_eq_realLn_of_ge_one (ccRealMaxPos realOne ccRealPos_one y) hym1
  have h_quad_xm :
      realAbs (realSub (realSub (realLn ym hym1) (realLn xm hxm1))
        (realMul (realInvFrom realOne ccRealPos_one xm) (realSub ym xm))) ≤ᵣ
      realMul (realAbs (realSub ym xm)) (realAbs (realSub ym xm)) := by
    intro j
    let Bsub := realBound (realSub ym xm)
    let m := (Bsub + 1) * (8 * j + 8) - 1
    let uc_x := realInvFrom_uniformlyContinuousOn realOne ccRealPos_one realOne xm (realLe_refl realOne)
    let uc_y := realInvFrom_uniformlyContinuousOn realOne ccRealPos_one realOne ym (realLe_refl realOne)
    let uc_k := ccLnSecKernelDeriv_uc xm
    let ω_inv : Nat → Nat := fun r => (ccRealPos_one.idx + 1) * (ccRealPos_one.idx + 1) * (r + 1) - 1
    let ω_k : Nat → Nat := fun r => 2 * realBound (realSub (ccRealMax realOne xm) realOne) * (r + 1) - 1
    let mx := natMax (integralModulus realOne xm ω_inv
                (realBound (realSub xm realOne) * (2 * (4 * m + 3) + 2) - 1)) (4 * m + 3)
    let my := natMax (integralModulus realOne ym ω_inv
                (realBound (realSub ym realOne) * (2 * (4 * m + 3) + 2) - 1)) (4 * m + 3)
    let mk := natMax (integralModulus realZero realOne ω_k
                (realBound (realSub realOne realZero) * (2 * (4 * m + 3) + 2) - 1)) (4 * m + 3)
    let Ngrid := natMax mx (natMax my mk)
    have htx := constructiveIntegral_tendsto hxm1 uc_x m Ngrid (le_natMax_left _ _)
    have hty := constructiveIntegral_tendsto hym1 uc_y m Ngrid
      (Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _))
    have htk := constructiveIntegral_tendsto _root_.AxiomaticCircuits.shared_754_realZero_le_one uc_k m Ngrid
      (Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _))
    have h_max_xm : ccRealMax realOne xm ≈ᵣ xm := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hxm1
    have hkern_xm : constructiveIntegral (ccLnSecKernelDeriv xm) realZero realOne _root_.AxiomaticCircuits.shared_754_realZero_le_one uc_k ≈ᵣ
        realInvFrom realOne ccRealPos_one xm :=
      realEquiv_trans (ccLnSecKernelDeriv_integral_eq_inv xm)
        (realInvFrom_congr realOne ccRealPos_one (cc_le_realMax_left realOne xm) hxm1 h_max_xm)
    have hsecN := cc_riemannSum_ln_secant_quad xm ym hxm1 hym1 Ngrid
    have hm_ge : 8 * j + 7 ≤ m := by
      have hp : 1 * (8 * j + 8) ≤ (Bsub + 1) * (8 * j + 8) :=
        Nat.mul_le_mul_right (8 * j + 8) (Nat.succ_pos Bsub)
      rw [Nat.one_mul] at hp
      exact Nat.sub_le_sub_right hp 1
    have herr_y : realAbs (realSub (realLn ym hym1)
        (riemannSum (realInvFrom realOne ccRealPos_one) realOne ym Ngrid)) ≤ᵣ
        realOfRat (invSucc (8 * j + 7)) :=
      realLe_trans (realLe_of_equiv (realAbs_sub_comm _ _))
        (realLe_trans hty (by
          intro q; refine ⟨0, fun _ _ => ?_⟩
          have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg q) (invSucc (8 * j + 7))
          rw [add_zero] at hp; exact _root_.AxiomaticCircuits.m178_rat_le_trans (invSucc_le_invSucc hm_ge) hp))
    have herr_x : realAbs (realSub
        (riemannSum (realInvFrom realOne ccRealPos_one) realOne xm Ngrid)
        (realLn xm hxm1)) ≤ᵣ realOfRat (invSucc (8 * j + 7)) :=
      realLe_trans htx (by
        intro q; refine ⟨0, fun _ _ => ?_⟩
        have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg q) (invSucc (8 * j + 7))
        rw [add_zero] at hp; exact _root_.AxiomaticCircuits.m178_rat_le_trans (invSucc_le_invSucc hm_ge) hp)
    have herr_k : realAbs (realSub
        (realMul (realSub ym xm) (riemannSum (ccLnSecKernelDeriv xm) realZero realOne Ngrid))
        (realMul (realSub ym xm) (realInvFrom realOne ccRealPos_one xm))) ≤ᵣ
        realOfRat (invSucc (8 * j + 7)) := by
      have hk_diff : realAbs (realSub
          (riemannSum (ccLnSecKernelDeriv xm) realZero realOne Ngrid)
          (realInvFrom realOne ccRealPos_one xm)) ≤ᵣ realOfRat (invSucc m) :=
        realLe_congr (realAbs_congr (realSub_congr (realEquiv_refl _) hkern_xm)) (realEquiv_refl _) htk
      have hfactor : realAbs (realSub
          (realMul (realSub ym xm) (riemannSum (ccLnSecKernelDeriv xm) realZero realOne Ngrid))
          (realMul (realSub ym xm) (realInvFrom realOne ccRealPos_one xm))) ≈ᵣ
          realMul (realAbs (realSub ym xm))
            (realAbs (realSub (riemannSum (ccLnSecKernelDeriv xm) realZero realOne Ngrid)
                              (realInvFrom realOne ccRealPos_one xm))) :=
        realEquiv_trans
          (realAbs_congr (cc_realMul_sub_left (realSub ym xm) _ _))
          (realAbs_mul (realSub ym xm) _)
      have hbd_sub : realAbs (realSub ym xm) ≤ᵣ realOfNat (Bsub + 1) :=
        realLe_trans (realAbs_le_realBound (realSub ym xm)) (by
          intro q; refine ⟨0, fun _ _ => ?_⟩
          change ratNatCast Bsub ≤ ratNatCast (Bsub + 1) + invSucc q
          rw [ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one]
          have h01 : (0 : FieldLeanRat) ≤ 1 := by
            have h := invSucc_nonneg 0; rwa [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h
          have hl := _root_.AxiomaticCircuits.m178_rat_add_le_add_left h01 (ratNatCast Bsub); rw [add_zero] at hl
          have hr := _root_.AxiomaticCircuits.m178_rat_add_le_add hl (invSucc_nonneg q); rwa [add_zero] at hr)
      have hcancel_m : realMul (realOfNat (Bsub + 1)) (realOfRat (invSucc m)) ≤ᵣ
          realOfRat (invSucc (8 * j + 7)) := by
        intro q; refine ⟨0, fun _ _ => ?_⟩
        change ratNatCast (Bsub + 1) * invSucc m ≤ invSucc (8 * j + 7) + invSucc q
        have hpos : 1 ≤ (Bsub + 1) * (8 * j + 8) :=
          Nat.mul_pos (Nat.succ_pos Bsub) (Nat.succ_pos (8 * j + 7))
        have hex : ratNatCast (Bsub + 1) * invSucc m = invSucc (8 * j + 7) := by
          rw [invSucc_eq_inv m, _root_.AxiomaticCircuits.nat_sub_add_cancel hpos, ratNatCast_mul,
              cc_mul_inv_cancel_left (cc_ratNatCast_ne_zero_of_pos (Nat.succ_pos Bsub))
                                     (cc_ratNatCast_ne_zero_of_pos (Nat.succ_pos (8 * j + 7))),
              ← invSucc_eq_inv (8 * j + 7)]
        rw [hex]
        have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg q) (invSucc (8 * j + 7))
        rw [add_zero] at hp; exact hp
      exact realLe_trans (realLe_of_equiv hfactor)
        (realLe_trans (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _) hbd_sub hk_diff)
          hcancel_m)
    obtain ⟨M0, hM0⟩ := hsecN (8 * j + 7)
    obtain ⟨M1, hM1⟩ := herr_y (8 * j + 7)
    obtain ⟨M2, hM2⟩ := herr_x (8 * j + 7)
    obtain ⟨M3, hM3⟩ := herr_k (8 * j + 7)
    refine ⟨natMax (natMax M0 M1) (natMax M2 M3), fun n hn => ?_⟩
    have s0 := hM0 n (Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_left _ _) hn))
    have s1 := hM1 n (Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_left _ _) hn))
    have s2 := hM2 n (Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) hn))
    have s3 := hM3 n (Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) hn))
    have h4split :
        (((realLn ym hym1).seq n - (realLn xm hxm1).seq n) -
          (realInvFrom realOne ccRealPos_one xm).seq n * (ym.seq n - xm.seq n)) =
        ((((riemannSum (realInvFrom realOne ccRealPos_one) realOne ym Ngrid).seq n -
           (riemannSum (realInvFrom realOne ccRealPos_one) realOne xm Ngrid).seq n) -
          (ym.seq n - xm.seq n) * (riemannSum (ccLnSecKernelDeriv xm) realZero realOne Ngrid).seq n) +
         ((realLn ym hym1).seq n - (riemannSum (realInvFrom realOne ccRealPos_one) realOne ym Ngrid).seq n)) +
        (((riemannSum (realInvFrom realOne ccRealPos_one) realOne xm Ngrid).seq n - (realLn xm hxm1).seq n) +
         ((ym.seq n - xm.seq n) * (riemannSum (ccLnSecKernelDeriv xm) realZero realOne Ngrid).seq n -
          (ym.seq n - xm.seq n) * (realInvFrom realOne ccRealPos_one xm).seq n)) := by
      rw [mul_comm ((realInvFrom realOne ccRealPos_one xm).seq n) (ym.seq n - xm.seq n)]
      exact cc_ring_four_split _ _ _ _ _ _
    change ratAbs (((realLn ym hym1).seq n - (realLn xm hxm1).seq n) -
      (realInvFrom realOne ccRealPos_one xm).seq n * (ym.seq n - xm.seq n)) ≤
      (ratAbs (ym.seq n - xm.seq n) * ratAbs (ym.seq n - xm.seq n)) + invSucc j
    rw [h4split]
    have hsum4 := _root_.AxiomaticCircuits.m178_rat_add_le_add (_root_.AxiomaticCircuits.m178_rat_add_le_add s0 s1) (_root_.AxiomaticCircuits.m178_rat_add_le_add s2 s3)
    let e8 := invSucc (8 * j + 7)
    let sq := ratAbs (ym.seq n - xm.seq n) * ratAbs (ym.seq n - xm.seq n)
    have h7_le_8 :
        ((sq + e8) + (e8 + e8)) + ((e8 + e8) + (e8 + e8)) ≤ sq + invSucc j := by
      have h8_to_4 : e8 + e8 = invSucc (4 * j + 3) := by
        change invSucc (8 * j + 7) + invSucc (8 * j + 7) = invSucc (4 * j + 3)
        have heq : 2 * (4 * j + 3) + 1 = 8 * j + 7 := by
          rw [Nat.mul_add, ← _root_.FieldLean.Core.uNat_mul_assoc_aux]
        rw [← heq]; exact invSucc_add_invSucc_eq (4 * j + 3)
      have hpad := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg (8 * j + 7))
        (((sq + e8) + (e8 + e8)) + ((e8 + e8) + (e8 + e8)))
      rw [add_zero] at hpad
      have h8_sum :
          (((sq + e8) + (e8 + e8)) + ((e8 + e8) + (e8 + e8))) + e8 =
          sq + (((e8 + e8) + (e8 + e8)) + ((e8 + e8) + (e8 + e8))) := by
        rw [add_assoc (sq + e8) (e8 + e8) ((e8 + e8) + (e8 + e8)),
            add_assoc sq e8 ((e8 + e8) + ((e8 + e8) + (e8 + e8))),
            add_assoc sq (e8 + ((e8 + e8) + ((e8 + e8) + (e8 + e8)))) e8,
            add_assoc e8 ((e8 + e8) + ((e8 + e8) + (e8 + e8))) e8,
            add_comm ((e8 + e8) + ((e8 + e8) + (e8 + e8))) e8,
            ← add_assoc e8 e8 ((e8 + e8) + ((e8 + e8) + (e8 + e8))),
            ← add_assoc (e8 + e8) (e8 + e8) ((e8 + e8) + (e8 + e8))]
      have h8_eq :
          (((sq + e8) + (e8 + e8)) + ((e8 + e8) + (e8 + e8))) + e8 = sq + invSucc j := by
        rw [h8_sum, h8_to_4, ← add_assoc (invSucc (4 * j + 3) + invSucc (4 * j + 3)),
            invSucc_add4_eq j]
      rw [h8_eq] at hpad
      exact hpad
    exact _root_.AxiomaticCircuits.m178_rat_le_trans
      (_root_.AxiomaticCircuits.m178_rat_le_trans (ratAbs_add_le _ _)
        (_root_.AxiomaticCircuits.m178_rat_add_le_add (ratAbs_add_le _ _) (ratAbs_add_le _ _)))
      (_root_.AxiomaticCircuits.m178_rat_le_trans hsum4 h7_le_8)
  have h_rem_congr :
      realSub
        (realSub (realLnFrom realOne ccRealPos_one y) (realLnFrom realOne ccRealPos_one x))
        (realMul (realInvFrom realOne ccRealPos_one x) (realSub y x)) ≈ᵣ
      realSub
        (realSub (realLn ym hym1) (realLn xm hxm1))
        (realMul (realInvFrom realOne ccRealPos_one xm) (realSub ym xm)) :=
    realSub_congr (realSub_congr hln_y hln_x)
      (realEquiv_symm (realMul_congr
        (realInvFrom_congr realOne ccRealPos_one hxm1 hx1 hxm_x)
        (realSub_congr hym_y hxm_x)))
  have h_quad :
      realAbs (realSub
        (realSub (realLnFrom realOne ccRealPos_one y) (realLnFrom realOne ccRealPos_one x))
        (realMul (realInvFrom realOne ccRealPos_one x) (realSub y x))) ≤ᵣ
      realMul (realAbs (realSub y x)) (realAbs (realSub y x)) :=
    realLe_congr
      (realAbs_congr (realEquiv_symm h_rem_congr))
      (realMul_congr (realAbs_congr (realSub_congr hym_y hxm_x))
                     (realAbs_congr (realSub_congr hym_y hxm_x)))
      h_quad_xm
  exact realLe_trans h_quad
    (realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _) hxy (realLe_refl _))

private def realOfNat_succ_pos (m : Nat) : RealPos (realOfNat (m + 1)) where
  idx := 0
  start := 0
  bound := fun _ _ => by
    rw [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one]
    change (1 : FieldLeanRat) ≤ ratNatCast (m + 1)
    rw [ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one, add_comm]
    have hm := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (ratNatCast_nonneg m) 1
    rwa [add_zero] at hm

/-- Multiplicative law `realLn (p * q) ≈ᵣ realLn p + realLn q` on `[1, ∞)` proved via
    `hasUniformDeriv_lnFrom_one` and `ftc_zero_deriv_eq_left` on `u ↦ realLn(pm * u) - realLn(u)`,
    using `pm := ccRealMax 1 p` (`ccRealMaxPos` in `Type`, zero `Classical.choice`). -/
theorem realLn_mul_ge_one (p q : CauchyReal) (hp : realOne ≤ᵣ p) (hq : realOne ≤ᵣ q) :
    realLn (realMul p q)
      (realLe_trans hp
        (realLe_trans (realLe_of_equiv (realEquiv_symm (realMul_one p)))
          (realMul_le_mul_of_nonneg_left (realLe_trans _root_.AxiomaticCircuits.shared_754_realZero_le_one hp) hq))) ≈ᵣ
    realAdd (realLn p hp) (realLn q hq) := by
  let pm := ccRealMax realOne p
  let hpm_pos : RealPos pm := ccRealMaxPos realOne ccRealPos_one p
  have hpm1 : realOne ≤ᵣ pm := cc_le_realMax_left realOne p
  have hpm_p : pm ≈ᵣ p := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hp
  have hpm_nn : realZero ≤ᵣ pm := realLe_trans _root_.AxiomaticCircuits.shared_754_realZero_le_one hpm1
  have hd_inner := hasUniformDeriv_scale pm (hasUniformDeriv_id realOne q)
  have hmaps : ∀ u, realOne ≤ᵣ u → u ≤ᵣ q → pm ≤ᵣ realMul pm u ∧ realMul pm u ≤ᵣ realMul pm q :=
    fun _ h1u huq =>
      ⟨realLe_congr (realMul_one pm) (realEquiv_refl _) (realMul_le_mul_of_nonneg_left hpm_nn h1u),
       realMul_le_mul_of_nonneg_left hpm_nn huq⟩
  have hinv_bd : ∀ w, pm ≤ᵣ w → w ≤ᵣ realMul pm q →
      realAbs (realInvFrom realOne ccRealPos_one w) ≤ᵣ realOfNat 1 := by
    intro w _ _
    have hle := cc_realInvPos_le_invSucc (ccRealMaxPos realOne ccRealPos_one w)
    have hnn := cc_realInvPos_nonneg (ccRealMaxPos realOne ccRealPos_one w)
    intro j
    obtain ⟨N1, hN1⟩ := hle (2 * j + 1)
    obtain ⟨N2, hN2⟩ := hnn (2 * j + 1)
    refine ⟨natMax N1 N2, fun n hn => ?_⟩
    have s1 := hN1 n (Nat.le_trans (le_natMax_left _ _) hn)
    have s2 := hN2 n (Nat.le_trans (le_natMax_right _ _) hn)
    change (realInvFrom realOne ccRealPos_one w).seq n ≤ ratNatCast 1 + invSucc (2 * j + 1) at s1
    change (0 : FieldLeanRat) ≤ (realInvFrom realOne ccRealPos_one w).seq n + invSucc (2 * j + 1) at s2
    have h01 : (0 : FieldLeanRat) ≤ 1 := by
      have h := invSucc_nonneg 0; rwa [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h
    have hi : (realInvFrom realOne ccRealPos_one w).seq n ≤ ratNatCast 1 + invSucc j :=
      _root_.AxiomaticCircuits.m178_rat_le_trans s1 (_root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_le_invSucc (cc_le_two_mul_succ j)) (ratNatCast 1))
    have lo : -(ratNatCast 1 + invSucc j) ≤ (realInvFrom realOne ccRealPos_one w).seq n := by
      rw [_root_.AxiomaticCircuits.ratNatCast_one]
      have hm1 : -(1 + invSucc (2 * j + 1)) ≤ -(invSucc (2 * j + 1)) := by
        rw [_root_.AxiomaticCircuits.shared_966_ct_neg_add_rev]
        have hp' := cc_add_le_add_right (cc_neg_le_neg_rat h01) (-(invSucc (2 * j + 1)))
        rwa [neg_zero, zero_add] at hp'
      have hs : -(invSucc (2 * j + 1)) ≤ (realInvFrom realOne ccRealPos_one w).seq n := by
        have hp' := cc_add_le_add_right s2 (-(invSucc (2 * j + 1)))
        rwa [zero_add, add_assoc, add_neg_cancel, add_zero] at hp'
      have hk : -(1 + invSucc j) ≤ -(1 + invSucc (2 * j + 1)) :=
        cc_neg_le_neg_rat (_root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_le_invSucc (cc_le_two_mul_succ j)) 1)
      exact _root_.AxiomaticCircuits.m178_rat_le_trans hk (_root_.AxiomaticCircuits.m178_rat_le_trans hm1 hs)
    exact ratAbs_le_iff.mpr ⟨lo, hi⟩
  have hp_bd : ∀ u, realOne ≤ᵣ u → u ≤ᵣ q →
      realAbs (realMul pm realOne) ≤ᵣ realOfNat (realBound (realMul pm realOne)) :=
    fun _ _ _ => realAbs_le_realBound (realMul pm realOne)
  have hd_comp := hasUniformDeriv_comp (Nat.succ_pos 0)
    (hasUniformDeriv_lnFrom_one pm (realMul pm q) hpm1) hd_inner hmaps hinv_bd hp_bd
  have hd_diff := hasUniformDeriv_sub hd_comp (hasUniformDeriv_lnFrom_one realOne q (realLe_refl realOne))
  have hd_zero : HasUniformDeriv
      (fun u => realSub (realLnFrom realOne ccRealPos_one (realMul pm u))
                        (realLnFrom realOne ccRealPos_one u))
      (fun _ => realZero) realOne q _ :=
    hasUniformDeriv_congr
      (fun u _ _ => realEquiv_refl _)
      (fun u h1u _ => by
        let um := ccRealMax realOne u
        let hum_pos : RealPos um := ccRealMaxPos realOne ccRealPos_one u
        have hum_u : um ≈ᵣ u := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right h1u
        have hpm_um1 : realOne ≤ᵣ realMul pm um :=
          realLe_trans hpm1
            (realLe_trans (realLe_of_equiv (realEquiv_symm (realMul_one pm)))
              (realMul_le_mul_of_nonneg_left hpm_nn (cc_le_realMax_left realOne u)))
        have hinv_prod : realInvFrom realOne ccRealPos_one (realMul pm u) ≈ᵣ
            realMul (realInvPos pm hpm_pos) (realInvPos um hum_pos) := by
          have h1 := realInvFrom_congr realOne ccRealPos_one
            (realLe_congr (realEquiv_refl _) (realMul_congr (realEquiv_refl pm) hum_u) hpm_um1)
            hpm_um1 (realMul_congr (realEquiv_refl pm) (realEquiv_symm hum_u))
          have h2 := realInvFrom_eq_invPos realOne ccRealPos_one
            (realMul_pos hpm_pos hum_pos) hpm_um1
          have h3 : realInvPos (realMul pm um) (realMul_pos hpm_pos hum_pos) ≈ᵣ
              realMul (realInvPos pm hpm_pos) (realInvPos um hum_pos) := by
            have hcancel_both :
                realMul (realMul pm um) (realMul (realInvPos pm hpm_pos) (realInvPos um hum_pos)) ≈ᵣ
                realOne := by
              have hre : realMul (realMul pm um)
                  (realMul (realInvPos pm hpm_pos) (realInvPos um hum_pos)) ≈ᵣ
                  realMul (realMul pm (realInvPos pm hpm_pos))
                          (realMul um (realInvPos um hum_pos)) :=
                _root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 pm um (realInvPos pm hpm_pos) (realInvPos um hum_pos)
              exact realEquiv_trans hre
                (realEquiv_trans
                  (realMul_congr (realMul_invPos_cancel pm hpm_pos) (realMul_invPos_cancel um hum_pos))
                  (realMul_one realOne))
            have hmul_left := realMul_congr
              (realEquiv_refl (realInvPos (realMul pm um) (realMul_pos hpm_pos hum_pos)))
              hcancel_both
            have hlhs : realMul (realInvPos (realMul pm um) (realMul_pos hpm_pos hum_pos))
                (realMul (realMul pm um) (realMul (realInvPos pm hpm_pos) (realInvPos um hum_pos))) ≈ᵣ
                realMul (realInvPos pm hpm_pos) (realInvPos um hum_pos) :=
              realEquiv_trans
                (realEquiv_symm (realMul_assoc _ (realMul pm um) _))
                (realEquiv_trans
                  (realMul_congr
                    (realEquiv_trans (realMul_comm _ (realMul pm um))
                      (realMul_invPos_cancel (realMul pm um) (realMul_pos hpm_pos hum_pos)))
                    (realEquiv_refl _))
                  (realEquiv_trans (realMul_comm realOne _) (realMul_one _)))
            exact realEquiv_trans (realEquiv_symm (realMul_one _))
              (realEquiv_trans (realEquiv_symm hmul_left) hlhs)
          exact realEquiv_trans h1 (realEquiv_trans h2 h3)
        have hinv_u : realInvFrom realOne ccRealPos_one u ≈ᵣ realInvPos um hum_pos :=
          realEquiv_trans
            (realInvFrom_congr realOne ccRealPos_one h1u (cc_le_realMax_left realOne u)
              (realEquiv_symm hum_u))
            (realInvFrom_eq_invPos realOne ccRealPos_one hum_pos (cc_le_realMax_left realOne u))
        have hterm1 : realMul (realInvFrom realOne ccRealPos_one (realMul pm u)) (realMul pm realOne) ≈ᵣ
            realInvPos um hum_pos := by
          have hre : realMul (realMul (realInvPos pm hpm_pos) (realInvPos um hum_pos))
              (realMul pm realOne) ≈ᵣ
              realMul (realMul pm (realInvPos pm hpm_pos)) (realInvPos um hum_pos) :=
            realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_one pm))
              (realEquiv_trans (realMul_comm _ pm)
                (realEquiv_symm (realMul_assoc pm (realInvPos pm hpm_pos) (realInvPos um hum_pos))))
          exact realEquiv_trans
            (realMul_congr hinv_prod (realEquiv_refl _))
            (realEquiv_trans hre
              (realEquiv_trans (realMul_congr (realMul_invPos_cancel pm hpm_pos) (realEquiv_refl _))
                (realEquiv_trans (realMul_comm realOne _) (realMul_one _))))
        exact realEquiv_trans (realSub_congr hterm1 hinv_u) (realSub_self _))
      hd_diff
  have hconst_eq := ftc_zero_deriv_eq_left hq hd_zero
  have hpq_1 : realOne ≤ᵣ realMul p q :=
    realLe_trans hp
      (realLe_trans (realLe_of_equiv (realEquiv_symm (realMul_one p)))
        (realMul_le_mul_of_nonneg_left (realLe_trans _root_.AxiomaticCircuits.shared_754_realZero_le_one hp) hq))
  have hpmq_1 : realOne ≤ᵣ realMul pm q :=
    realLe_trans hpm1
      (realLe_trans (realLe_of_equiv (realEquiv_symm (realMul_one pm)))
        (realMul_le_mul_of_nonneg_left hpm_nn hq))
  have hlhs_q : realLnFrom realOne ccRealPos_one (realMul pm q) ≈ᵣ realLn (realMul p q) hpq_1 :=
    realEquiv_trans
      (realLnFrom_eq_lnPos realOne ccRealPos_one (ccRealMaxPos realOne ccRealPos_one (realMul pm q))
        (cc_le_realMax_left realOne _) |> fun _ =>
        realEquiv_trans
          (realLnPos_congr (ccRealMaxPos realOne ccRealPos_one (realMul pm q))
            (realMul_pos hpm_pos (ccRealMaxPos realOne ccRealPos_one q))
            (realEquiv_trans (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hpmq_1)
              (realMul_congr (realEquiv_refl pm) (realEquiv_symm (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hq)))))
          (realLnPos_eq_realLn_of_ge_one (realMul_pos hpm_pos (ccRealMaxPos realOne ccRealPos_one q))
            (realLe_congr (realEquiv_refl _)
              (realMul_congr (realEquiv_refl pm) (realEquiv_symm (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hq))) hpmq_1)))
      (realLn_congr _ hpq_1 (realMul_congr hpm_p (realEquiv_trans (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hq) (realEquiv_refl q))))
  have hrhs_q : realLnFrom realOne ccRealPos_one q ≈ᵣ realLn q hq :=
    realEquiv_trans
      (realLnPos_eq_realLn_of_ge_one (ccRealMaxPos realOne ccRealPos_one q) (cc_le_realMax_left realOne q))
      (realLn_congr _ hq (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hq))
  have hlhs_1 : realLnFrom realOne ccRealPos_one (realMul pm realOne) ≈ᵣ realLn p hp :=
    realEquiv_trans
      (realLnPos_eq_realLn_of_ge_one (ccRealMaxPos realOne ccRealPos_one (realMul pm realOne))
        (cc_le_realMax_left realOne _))
      (realLn_congr _ hp
        (realEquiv_trans
          (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right (realLe_congr (realEquiv_refl _) (realEquiv_symm (realMul_one pm)) hpm1))
          (realEquiv_trans (realMul_one pm) hpm_p)))
  have hrhs_1 : realLnFrom realOne ccRealPos_one realOne ≈ᵣ realZero :=
    realEquiv_trans
      (realLnPos_congr (ccRealMaxPos realOne ccRealPos_one realOne) ccRealPos_one
        (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right (realLe_refl realOne)))
      realLnPos_one
  have hsub_eq : realSub (realLn (realMul p q) hpq_1) (realLn q hq) ≈ᵣ realLn p hp :=
    realEquiv_trans
      (realEquiv_symm (realSub_congr hlhs_q hrhs_q))
      (realEquiv_trans hconst_eq
        (realEquiv_trans (realSub_congr hlhs_1 hrhs_1) (realSub_zero (realLn p hp))))
  have hadd_q := realAdd_congr hsub_eq (realEquiv_refl (realLn q hq))
  have hcancel : realAdd (realSub (realLn (realMul p q) hpq_1) (realLn q hq)) (realLn q hq) ≈ᵣ
      realLn (realMul p q) hpq_1 :=
    cc_realAdd_sub_cancel (realLn (realMul p q) hpq_1) (realLn q hq)
  exact realEquiv_trans (realEquiv_symm hcancel) hadd_q

/-- Scaling invariance `realLn (A * x) - realLn A ≈ᵣ realLnPos x hx` when `A ≥ᵣ 1` and `A * x ≥ᵣ 1`. -/
private theorem realLn_scale_sub_eq_lnPos (A x : CauchyReal) (hx : RealPos x)
    (hA1 : realOne ≤ᵣ A) (hAx1 : realOne ≤ᵣ realMul A x) :
    realSub (realLn (realMul A x) hAx1) (realLn A hA1) ≈ᵣ realLnPos x hx := by
  let a := ccRealMax realOne x
  let b := ccRealMax realOne (realInvPos x hx)
  have ha1 : realOne ≤ᵣ a := cc_le_realMax_left realOne x
  have hb1 : realOne ≤ᵣ b := cc_le_realMax_left realOne (realInvPos x hx)
  -- `b * x ≈ᵣ a` on `(0, ∞)` without case splits (`max(1, 1/x) * x ≈ᵣ max(x, 1) = max(1, x)`)!
  have hbx_eq_a : realMul b x ≈ᵣ a := by
    have hpos_n : ∀ n : Nat, hx.start ≤ n → (0 : FieldLeanRat) < x.seq n :=
      fun n hn => _root_.AxiomaticCircuits.m178_rat_lt_of_lt_of_le (invSucc_pos hx.idx) (hx.bound n hn)
    have hinv_cancel := realMul_invPos_cancel x hx
    intro j
    obtain ⟨Nc, hNc⟩ := hinv_cancel j
    refine ⟨natMax hx.start Nc, fun n hn => ?_⟩
    have hns : hx.start ≤ n := Nat.le_trans (le_natMax_left _ _) hn
    have hnc : Nc ≤ n := Nat.le_trans (le_natMax_right _ _) hn
    have hxp : (0 : FieldLeanRat) ≤ x.seq n := le_of_lt (hpos_n n hns)
    -- `ratMax 1 (invPos_n) * x_n = ratMax x_n (invPos_n * x_n)` for `x_n ≥ 0`
    have hmax_mul : ratMax 1 ((realInvPos x hx).seq n) * x.seq n =
        ratMax (1 * x.seq n) ((realInvPos x hx).seq n * x.seq n) := by
      cases instDecidableLeFieldLeanRat 1 ((realInvPos x hx).seq n) with
      | isTrue h1 =>
        have hm1 : ratMax 1 ((realInvPos x hx).seq n) = (realInvPos x hx).seq n :=
          cc_le_antisymm (ratMax_le_iff.mpr ⟨h1, le_refl _⟩) ((ratMax_le_iff.mp (le_refl _)).2)
        have hm2 : ratMax (1 * x.seq n) ((realInvPos x hx).seq n * x.seq n) =
            (realInvPos x hx).seq n * x.seq n :=
          cc_le_antisymm
            (ratMax_le_iff.mpr ⟨_root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right h1 hxp, le_refl _⟩)
            ((ratMax_le_iff.mp (le_refl _)).2)
        rw [hm1, hm2]
      | isFalse h1 =>
        have hgt : (realInvPos x hx).seq n ≤ 1 := le_of_lt (cc_lt_of_not_le h1)
        have hm1 : ratMax 1 ((realInvPos x hx).seq n) = 1 :=
          cc_le_antisymm (ratMax_le_iff.mpr ⟨le_refl _, hgt⟩) ((ratMax_le_iff.mp (le_refl _)).1)
        have hm2 : ratMax (1 * x.seq n) ((realInvPos x hx).seq n * x.seq n) = 1 * x.seq n :=
          cc_le_antisymm
            (ratMax_le_iff.mpr ⟨le_refl _, _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right hgt hxp⟩)
            ((ratMax_le_iff.mp (le_refl _)).1)
        rw [hm1, hm2]
    change ratAbs (ratMax 1 ((realInvPos x hx).seq n) * x.seq n - ratMax 1 (x.seq n)) ≤ invSucc j
    rw [hmax_mul, one_mul]
    have hcomm_max : ratMax (x.seq n) ((realInvPos x hx).seq n * x.seq n) =
        ratMax ((realInvPos x hx).seq n * x.seq n) (x.seq n) :=
      cc_le_antisymm
        (ratMax_le_iff.mpr ⟨(ratMax_le_iff.mp (_root_.AxiomaticCircuits.shared_415_cae_le_of_eq rfl)).2, (ratMax_le_iff.mp (_root_.AxiomaticCircuits.shared_415_cae_le_of_eq rfl)).1⟩)
        (ratMax_le_iff.mpr ⟨(ratMax_le_iff.mp (_root_.AxiomaticCircuits.shared_415_cae_le_of_eq rfl)).2, (ratMax_le_iff.mp (_root_.AxiomaticCircuits.shared_415_cae_le_of_eq rfl)).1⟩)
    rw [hcomm_max]
    have hstep := cc_ratMax_sub_le ((realInvPos x hx).seq n * x.seq n) (x.seq n) 1 (x.seq n)
    rw [sub_self, ratAbs_zero, add_zero] at hstep
    have hnc_comm : ratAbs ((realInvPos x hx).seq n * x.seq n - 1) ≤ invSucc j := by
      have hraw := hNc n hnc
      change ratAbs (x.seq n * (realInvPos x hx).seq n - 1) ≤ invSucc j at hraw
      rwa [mul_comm (x.seq n) ((realInvPos x hx).seq n)] at hraw
    exact _root_.AxiomaticCircuits.m178_rat_le_trans hstep hnc_comm
  -- Therefore `(A * x) * b ≈ᵣ A * (b * x) ≈ᵣ A * a`, where `A * x ≥ᵣ 1`, `b ≥ᵣ 1`, `A ≥ᵣ 1`, `a ≥ᵣ 1`!
  have hAx_b_eq_A_a : realMul (realMul A x) b ≈ᵣ realMul A a :=
    realEquiv_trans
      (realEquiv_trans (realMul_assoc A x b)
        (realMul_congr (realEquiv_refl A) (realMul_comm x b)))
      (realMul_congr (realEquiv_refl A) hbx_eq_a)
  have hmul1 := realLn_mul_ge_one (realMul A x) b hAx1 hb1
  have hmul2 := realLn_mul_ge_one A a hA1 ha1
  have heq_ln := realEquiv_trans (realEquiv_symm hmul1)
    (realEquiv_trans (realLn_congr _ _ hAx_b_eq_A_a) hmul2)
  -- `ln(A*x) + ln(b) ≈ᵣ ln(A) + ln(a)  ⟹  ln(A*x) - ln(A) ≈ᵣ ln(a) - ln(b) = realLnPos x hx`
  unfold realLnPos
  have hre : realSub (realLn (realMul A x) hAx1) (realLn A hA1) ≈ᵣ
      realSub (realSub (realAdd (realLn (realMul A x) hAx1) (realLn b hb1)) (realLn b hb1))
              (realLn A hA1) :=
    realSub_congr (realEquiv_symm (cc_realSub_add_cancel _ _)) (realEquiv_refl _)
  have hre2 : realSub (realSub (realAdd (realLn A hA1) (realLn a ha1)) (realLn b hb1))
              (realLn A hA1) ≈ᵣ
      realSub (realLn a ha1) (realLn b hb1) :=
    fun j => ⟨0, fun n _ => by
      let LA := (realLn A hA1).seq n
      let La := (realLn a ha1).seq n
      let Lb := (realLn b hb1).seq n
      change ratAbs ((((LA + La) - Lb) - LA) - (La - Lb)) ≤ invSucc j
      have heq : ((LA + La) - Lb) - LA = La - Lb := by
        rw [sub_eq_add_neg (LA + La) Lb, sub_eq_add_neg _ LA,
            add_comm (LA + La) (-Lb), add_comm LA La,
            ← add_assoc (-Lb) La LA, add_assoc (-Lb + La) LA (-LA),
            add_neg_cancel, add_zero, add_comm (-Lb) La, ← sub_eq_add_neg]
      rw [heq, sub_self, ratAbs_zero]
      exact invSucc_nonneg j⟩
  exact realEquiv_trans hre
    (realEquiv_trans
      (realSub_congr (realSub_congr heq_ln (realEquiv_refl _)) (realEquiv_refl _))
      hre2)

/-- **Multiplicative Law of `realLnPos` Across the Entire Positive Real Ray `(0, ∞)`**
    (`realLnPos (x * y) ≈ᵣ realLnPos x + realLnPos y`, zero trichotomy). -/
theorem realLnPos_mul (x y : CauchyReal) (hx : RealPos x) (hy : RealPos y) :
    realLnPos (realMul x y) (realMul_pos hx hy) ≈ᵣ
      realAdd (realLnPos x hx) (realLnPos y hy) := by
  let Ax := realOfNat (hx.idx + 1)
  let Ay := realOfNat (hy.idx + 1)
  have hAx1 : realOne ≤ᵣ Ax := by
    intro j; refine ⟨0, fun _ _ => ?_⟩
    change (1 : FieldLeanRat) ≤ ratNatCast (hx.idx + 1) + invSucc j
    rw [ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one, add_comm (ratNatCast hx.idx) 1]
    have h1 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (ratNatCast_nonneg hx.idx) 1
    rw [add_zero] at h1
    have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (1 + ratNatCast hx.idx)
    rw [add_zero] at h2; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2
  have hAy1 : realOne ≤ᵣ Ay := by
    intro j; refine ⟨0, fun _ _ => ?_⟩
    change (1 : FieldLeanRat) ≤ ratNatCast (hy.idx + 1) + invSucc j
    rw [ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one, add_comm (ratNatCast hy.idx) 1]
    have h1 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (ratNatCast_nonneg hy.idx) 1
    rw [add_zero] at h1
    have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (1 + ratNatCast hy.idx)
    rw [add_zero] at h2; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2
  have hAx_x1 : realOne ≤ᵣ realMul Ax x := by
    intro j; refine ⟨hx.start, fun n hn => ?_⟩
    have hm := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left (hx.bound n hn) (ratNatCast_nonneg (hx.idx + 1))
    rw [invSucc_eq_inv hx.idx, mul_inv_cancel (cc_ratNatCast_ne_zero_of_pos (Nat.succ_pos hx.idx))] at hm
    have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (Ax.seq n * x.seq n)
    rw [add_zero] at hp; exact _root_.AxiomaticCircuits.m178_rat_le_trans hm hp
  have hAy_y1 : realOne ≤ᵣ realMul Ay y := by
    intro j; refine ⟨hy.start, fun n hn => ?_⟩
    have hm := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left (hy.bound n hn) (ratNatCast_nonneg (hy.idx + 1))
    rw [invSucc_eq_inv hy.idx, mul_inv_cancel (cc_ratNatCast_ne_zero_of_pos (Nat.succ_pos hy.idx))] at hm
    have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (Ay.seq n * y.seq n)
    rw [add_zero] at hp; exact _root_.AxiomaticCircuits.m178_rat_le_trans hm hp
  have hAxy1 : realOne ≤ᵣ realMul Ax Ay :=
    realLe_trans hAx1
      (realLe_trans (realLe_of_equiv (realEquiv_symm (realMul_one Ax)))
        (realMul_le_mul_of_nonneg_left (realLe_trans _root_.AxiomaticCircuits.shared_754_realZero_le_one hAx1) hAy1))
  have hprod_ge1 : realOne ≤ᵣ realMul (realMul Ax Ay) (realMul x y) := by
    have hre : realMul (realMul Ax x) (realMul Ay y) ≈ᵣ realMul (realMul Ax Ay) (realMul x y) :=
      _root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 Ax x Ay y
    exact realLe_congr (realEquiv_refl _) hre
      (realLe_trans hAx_x1
        (realLe_trans (realLe_of_equiv (realEquiv_symm (realMul_one (realMul Ax x))))
          (realMul_le_mul_of_nonneg_left (realLe_trans _root_.AxiomaticCircuits.shared_754_realZero_le_one hAx_x1) hAy_y1)))
  have hs_xy := realLn_scale_sub_eq_lnPos (realMul Ax Ay) (realMul x y) (realMul_pos hx hy) hAxy1 hprod_ge1
  have hs_x := realLn_scale_sub_eq_lnPos Ax x hx hAx1 hAx_x1
  have hs_y := realLn_scale_sub_eq_lnPos Ay y hy hAy1 hAy_y1
  have hln_num : realLn (realMul (realMul Ax Ay) (realMul x y)) hprod_ge1 ≈ᵣ
      realAdd (realLn (realMul Ax x) hAx_x1) (realLn (realMul Ay y) hAy_y1) :=
    realEquiv_trans
      (realLn_congr _ _ (_root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 Ax Ay x y))
      (realLn_mul_ge_one (realMul Ax x) (realMul Ay y) hAx_x1 hAy_y1)
  have hln_den := realLn_mul_ge_one Ax Ay hAx1 hAy1
  have hre : realSub
      (realAdd (realLn (realMul Ax x) hAx_x1) (realLn (realMul Ay y) hAy_y1))
      (realAdd (realLn Ax hAx1) (realLn Ay hAy1)) ≈ᵣ
      realAdd (realSub (realLn (realMul Ax x) hAx_x1) (realLn Ax hAx1))
              (realSub (realLn (realMul Ay y) hAy_y1) (realLn Ay hAy1)) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      change ((realLn (realMul Ax x) hAx_x1).seq n + (realLn (realMul Ay y) hAy_y1).seq n) -
             ((realLn Ax hAx1).seq n + (realLn Ay hAy1).seq n) =
             ((realLn (realMul Ax x) hAx_x1).seq n - (realLn Ax hAx1).seq n) +
             ((realLn (realMul Ay y) hAy_y1).seq n - (realLn Ay hAy1).seq n)
      rw [sub_eq_add_neg ((realLn (realMul Ax x) hAx_x1).seq n + (realLn (realMul Ay y) hAy_y1).seq n),
          _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
  exact realEquiv_trans (realEquiv_symm hs_xy)
    (realEquiv_trans (realSub_congr hln_num hln_den)
      (realEquiv_trans hre (realAdd_congr hs_x hs_y)))

/-- **Uniform Derivative of `realLnFrom c hc` on `[a, b]` (`c ≤ᵣ a`)** via the sign-free Gibbs sandwich
    `-(y - x)² / (x * y) ≤ᵣ ln(y/x) - (y - x)/x ≤ᵣ 0` with modulus `(hc.idx + 1)² * (k + 1) - 1`. -/
theorem hasUniformDeriv_lnFrom (c : CauchyReal) (hc : RealPos c)
    (a b : CauchyReal) (hca : c ≤ᵣ a) :
    HasUniformDeriv (realLnFrom c hc) (realInvFrom c hc) a b
      (fun k => (hc.idx + 1) * (hc.idx + 1) * (k + 1) - 1) := by
  let L := hc.idx + 1
  have hL2_pos : 0 < L * L := Nat.mul_pos (Nat.succ_pos hc.idx) (Nat.succ_pos hc.idx)
  intro k x y hax _ hay _ hxy
  have hcx : c ≤ᵣ x := realLe_trans hca hax
  have hcy : c ≤ᵣ y := realLe_trans hca hay
  let xm := ccRealMax c x
  let ym := ccRealMax c y
  let px : RealPos xm := ccRealMaxPos c hc x
  let py : RealPos ym := ccRealMaxPos c hc y
  have hxm_x : xm ≈ᵣ x := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hcx
  have hym_y : ym ≈ᵣ y := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hcy
  -- `ln(ym) - ln(xm) ≈ᵣ ln(ym * (1/xm))` by `realLnPos_mul` and `realLnPos_inv`
  let ratio := realMul ym (realInvPos xm px)
  let pr : RealPos ratio := realMul_pos py (realInvPos_pos xm px)
  have hdiff_eq_ratio :
      realSub (realLnFrom c hc y) (realLnFrom c hc x) ≈ᵣ realLnPos ratio pr := by
    have h1 := realLnPos_mul ym (realInvPos xm px) py (realInvPos_pos xm px)
    have h2 := realAdd_congr (realEquiv_refl (realLnPos ym py)) (realLnPos_inv xm px)
    have h3 : realAdd (realLnPos ym py) (realNeg (realLnPos xm px)) ≈ᵣ
        realSub (realLnPos ym py) (realLnPos xm px) :=
      realEquiv_symm (realSub_eq_add_neg _ _)
    exact realEquiv_symm (realEquiv_trans h1 (realEquiv_trans h2 h3))
  have hinv_xm : realInvFrom c hc x ≈ᵣ realInvPos xm px :=
    realEquiv_refl (realInvFrom c hc x)
  have hhi_gibbs : realSub (realLnPos ratio pr) (realSub ratio realOne) ≤ᵣ realZero := by
    have h1 := realLnPos_le_sub_one ratio pr
    have h2 := realAdd_le_add h1 (realLe_refl (realNeg (realSub ratio realOne)))
    exact realLe_congr
      (realEquiv_symm (realSub_eq_add_neg _ _))
      (realAdd_neg_cancel _) h2
  have hlo_gibbs :
      realNeg (realMul (realMul (realSub ym xm) (realSub ym xm))
                       (realMul (realInvPos ym py) (realInvPos xm px))) ≤ᵣ
      realSub (realLnPos ratio pr) (realSub ratio realOne) := by
    have h1 := realLnPos_ge_one_sub_inv ratio pr
    have h2 := realAdd_le_add h1 (realLe_refl (realNeg (realSub ratio realOne)))
    have hinv_ratio : realInvPos ratio pr ≈ᵣ realMul xm (realInvPos ym py) := by
      have hcancel : realMul ratio (realMul xm (realInvPos ym py)) ≈ᵣ realOne := by
        have hre : realMul (realMul ym (realInvPos xm px)) (realMul xm (realInvPos ym py)) ≈ᵣ
            realMul (realMul ym (realInvPos ym py)) (realMul xm (realInvPos xm px)) :=
          realEquiv_trans (_root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 ym (realInvPos xm px) xm (realInvPos ym py))
            (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_comm _ _))
              (_root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 ym xm (realInvPos ym py) (realInvPos xm px)))
        exact realEquiv_trans hre
          (realEquiv_trans
            (realMul_congr (realMul_invPos_cancel ym py) (realMul_invPos_cancel xm px))
            (realMul_one realOne))
      have hm := realMul_congr (realEquiv_refl (realInvPos ratio pr)) hcancel
      have hl : realMul (realInvPos ratio pr)
          (realMul ratio (realMul xm (realInvPos ym py))) ≈ᵣ
          realMul xm (realInvPos ym py) :=
        realEquiv_trans (realEquiv_symm (realMul_assoc _ ratio _))
          (realEquiv_trans
            (realMul_congr (realEquiv_trans (realMul_comm _ ratio) (realMul_invPos_cancel ratio pr))
                           (realEquiv_refl _))
            (realEquiv_trans (realMul_comm realOne _) (realMul_one _)))
      exact realEquiv_trans (realEquiv_symm (realMul_one _))
        (realEquiv_trans (realEquiv_symm hm) hl)
    have h_alg :
        realAdd (realSub realOne (realInvPos ratio pr)) (realNeg (realSub ratio realOne)) ≈ᵣ
        realNeg (realMul (realMul (realSub ym xm) (realSub ym xm))
                         (realMul (realInvPos ym py) (realInvPos xm px))) := by
      have hsub1 : realAdd (realSub realOne (realMul xm (realInvPos ym py)))
                           (realNeg (realSub (realMul ym (realInvPos xm px)) realOne)) ≈ᵣ
          realNeg (realMul (realMul (realSub ym xm) (realSub ym xm))
                           (realMul (realInvPos ym py) (realInvPos xm px))) := by
        have hx_c := realMul_invPos_cancel xm px
        have hy_c := realMul_invPos_cancel ym py
        -- `(1 - xm/ym) - (ym/xm - 1) = (xm*ym*(1/xm)*(1/ym) + xm*ym*(1/xm)*(1/ym) - xm²*(1/xm)*(1/ym) - ym²*(1/xm)*(1/ym)) = -(ym - xm)² * (1/ym) * (1/xm)`
        have h_one_expand : realOne ≈ᵣ
            realMul (realMul xm ym) (realMul (realInvPos ym py) (realInvPos xm px)) :=
          realEquiv_symm (realEquiv_trans
            (realEquiv_trans
              (realMul_congr (realEquiv_refl _) (realMul_comm (realInvPos ym py) (realInvPos xm px)))
              (_root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 xm ym (realInvPos xm px) (realInvPos ym py)))
            (realEquiv_trans (realMul_congr hx_c hy_c) (realMul_one realOne)))
        have ht_xm : realMul xm (realInvPos ym py) ≈ᵣ
            realMul (realMul xm xm) (realMul (realInvPos ym py) (realInvPos xm px)) :=
          realEquiv_symm (realEquiv_trans
            (_root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 xm xm (realInvPos ym py) (realInvPos xm px))
            (realEquiv_trans (realMul_congr (realEquiv_refl _) hx_c) (realMul_one _)))
        have ht_ym : realMul ym (realInvPos xm px) ≈ᵣ
            realMul (realMul ym ym) (realMul (realInvPos ym py) (realInvPos xm px)) :=
          realEquiv_symm (realEquiv_trans
            (realEquiv_trans
              (realMul_congr (realEquiv_refl _) (realMul_comm (realInvPos ym py) (realInvPos xm px)))
              (_root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 ym ym (realInvPos xm px) (realInvPos ym py)))
            (realEquiv_trans (realMul_congr (realEquiv_refl _) hy_c) (realMul_one _)))
        exact realEquiv_trans
          (realAdd_congr (realSub_congr h_one_expand ht_xm)
                         (realNeg_congr (realSub_congr ht_ym h_one_expand)))
          (fun j => ⟨0, fun n _ => by
            change ratAbs
              ((((xm.seq n * ym.seq n) * ((realInvPos ym py).seq n * (realInvPos xm px).seq n) -
                 (xm.seq n * xm.seq n) * ((realInvPos ym py).seq n * (realInvPos xm px).seq n)) +
                -((ym.seq n * ym.seq n) * ((realInvPos ym py).seq n * (realInvPos xm px).seq n) -
                  (xm.seq n * ym.seq n) * ((realInvPos ym py).seq n * (realInvPos xm px).seq n))) -
               (-(((ym.seq n - xm.seq n) * (ym.seq n - xm.seq n)) *
                  ((realInvPos ym py).seq n * (realInvPos xm px).seq n)))) ≤ invSucc j
            rw [cc_ring_gibbs_num, sub_self, ratAbs_zero]
            exact invSucc_nonneg j⟩)
      exact realEquiv_trans
        (realAdd_congr (realSub_congr (realEquiv_refl _) hinv_ratio) (realEquiv_refl _))
        hsub1
    exact realLe_congr h_alg (realEquiv_symm (realSub_eq_add_neg _ _)) h2
  -- From `-Q ≤ᵣ Δ ≤ᵣ 0` with `0 ≤ᵣ Q`, `|Δ| ≤ᵣ Q`:
  have h_lin_term : realSub ratio realOne ≈ᵣ realMul (realInvFrom c hc x) (realSub y x) := by
    have h1 : realSub (realMul ym (realInvPos xm px)) (realMul xm (realInvPos xm px)) ≈ᵣ
        realMul (realInvPos xm px) (realSub ym xm) :=
      cc_realMul_sub_right ym xm (realInvPos xm px)
    exact realEquiv_trans
      (realSub_congr (realEquiv_refl ratio) (realEquiv_symm (realMul_invPos_cancel xm px)))
      (realEquiv_trans h1
        (realMul_congr (realEquiv_symm hinv_xm) (realSub_congr hym_y hxm_x)))
  have h_delta_abs :
      realAbs (realSub (realLnPos ratio pr) (realSub ratio realOne)) ≤ᵣ
      realMul (realMul (realSub ym xm) (realSub ym xm))
              (realMul (realInvPos ym py) (realInvPos xm px)) := by
    intro j
    obtain ⟨N1, hN1⟩ := hhi_gibbs (2 * j + 1)
    obtain ⟨N2, hN2⟩ := hlo_gibbs (2 * j + 1)
    have hQ_nn : realZero ≤ᵣ realMul (realMul (realSub ym xm) (realSub ym xm))
        (realMul (realInvPos ym py) (realInvPos xm px)) :=
      realMul_nonneg (realSq_nonneg _)
        (realMul_nonneg (cc_realInvPos_nonneg py) (cc_realInvPos_nonneg px))
    obtain ⟨N3, hN3⟩ := hQ_nn (2 * j + 1)
    refine ⟨natMax (natMax N1 N2) N3, fun n hn => ?_⟩
    have s1 := hN1 n (Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_left _ _) hn))
    have s2 := hN2 n (Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_left _ _) hn))
    have s3 := hN3 n (Nat.le_trans (le_natMax_right _ _) hn)
    let dn := (realSub (realLnPos ratio pr) (realSub ratio realOne)).seq n
    let qn := (realMul (realMul (realSub ym xm) (realSub ym xm))
                       (realMul (realInvPos ym py) (realInvPos xm px))).seq n
    change dn ≤ 0 + invSucc (2 * j + 1) at s1
    change -qn ≤ dn + invSucc (2 * j + 1) at s2
    change (0 : FieldLeanRat) ≤ qn + invSucc (2 * j + 1) at s3
    have hhi_n : dn ≤ qn + invSucc j := by
      have hq_ge : -(invSucc (2 * j + 1)) ≤ qn := by
        have hp := cc_add_le_add_right s3 (-(invSucc (2 * j + 1)))
        rwa [zero_add, add_assoc, add_neg_cancel, add_zero] at hp
      have hsum := _root_.AxiomaticCircuits.m178_rat_add_le_add s1 hq_ge
      rw [zero_add] at hsum
      have h1 := cc_add_le_add_right hsum (invSucc (2 * j + 1))
      rw [add_assoc dn, neg_add_cancel, add_zero, add_comm (invSucc (2 * j + 1)) qn,
          add_assoc qn, invSucc_add_invSucc_eq j] at h1
      exact h1
    have hlo_n : -(qn + invSucc j) ≤ dn := by
      have h1 := cc_add_le_add_right s2 (-(invSucc (2 * j + 1)))
      rw [add_assoc dn, add_neg_cancel, add_zero] at h1
      have hk : -(qn + invSucc j) ≤ -qn + -(invSucc (2 * j + 1)) := by
        rw [_root_.AxiomaticCircuits.shared_966_ct_neg_add_rev]
        exact _root_.AxiomaticCircuits.m178_rat_add_le_add_left
          (cc_neg_le_neg_rat (invSucc_le_invSucc (cc_le_two_mul_succ j))) (-qn)
      exact _root_.AxiomaticCircuits.m178_rat_le_trans hk h1
    exact ratAbs_le_iff.mpr ⟨hlo_n, hhi_n⟩
  have hinv_le_L : realMul (realInvPos ym py) (realInvPos xm px) ≤ᵣ realOfNat (L * L) := by
    have hxL : realInvPos xm px ≤ᵣ realOfNat L := cc_realInvPos_le_invSucc px
    have hyL : realInvPos ym py ≤ᵣ realOfNat L := cc_realInvPos_le_invSucc py
    have hLL : realMul (realOfNat L) (realOfNat L) ≈ᵣ realOfNat (L * L) := by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      change ratAbs ((ratNatCast L * ratNatCast L) - ratNatCast (L * L)) ≤ invSucc j
      rw [← ratNatCast_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg j
    exact realLe_congr (realEquiv_refl _) hLL
      (cc_realMul_le_mul_of_nonneg (cc_realInvPos_nonneg py) (cc_realInvPos_nonneg px) hyL hxL)
  have hsq_eq_abs : realMul (realSub ym xm) (realSub ym xm) ≈ᵣ
      realMul (realAbs (realSub y x)) (realAbs (realSub y x)) := by
    have h1 : realMul (realSub ym xm) (realSub ym xm) ≈ᵣ realMul (realSub y x) (realSub y x) :=
      realMul_congr (realSub_congr hym_y hxm_x) (realSub_congr hym_y hxm_x)
    have h2 : realMul (realSub y x) (realSub y x) ≈ᵣ
        realMul (realAbs (realSub y x)) (realAbs (realSub y x)) :=
      fun j => ⟨0, fun n _ => by
        let d := (y.seq n - x.seq n)
        change ratAbs ((d * d) - (ratAbs d * ratAbs d)) ≤ invSucc j
        rw [← ratAbs_mul, ratAbs_of_nonneg (_root_.AxiomaticCircuits.shared_546_ct_mul_self_nonneg d), sub_self, ratAbs_zero]
        exact invSucc_nonneg j⟩
    exact realEquiv_trans h1 h2
  have h_quad_L :
      realAbs (realSub (realSub (realLnFrom c hc y) (realLnFrom c hc x))
                       (realMul (realInvFrom c hc x) (realSub y x))) ≤ᵣ
      realMul (realOfNat (L * L)) (realMul (realAbs (realSub y x)) (realAbs (realSub y x))) := by
    have hcongr_lhs := realAbs_congr (realSub_congr hdiff_eq_ratio (realEquiv_symm h_lin_term))
    have hmul_L := realMul_le_mul_of_nonneg_left (realSq_nonneg (realSub ym xm)) hinv_le_L
    have hre_rhs : realMul (realMul (realSub ym xm) (realSub ym xm)) (realOfNat (L * L)) ≈ᵣ
        realMul (realOfNat (L * L)) (realMul (realAbs (realSub y x)) (realAbs (realSub y x))) :=
      realEquiv_trans (realMul_comm _ _) (realMul_congr (realEquiv_refl _) hsq_eq_abs)
    exact realLe_trans (realLe_of_equiv hcongr_lhs)
      (realLe_trans h_delta_abs (realLe_congr (realEquiv_refl _) hre_rhs hmul_L))
  have hscale_L : realMul (realOfNat (L * L)) (realAbs (realSub y x)) ≤ᵣ realOfRat (invSucc k) := by
    have hm1 := realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg (L * L)) hxy
    have hm2 : realMul (realOfNat (L * L))
        (realOfRat (invSucc ((hc.idx + 1) * (hc.idx + 1) * (k + 1) - 1))) ≤ᵣ
        realOfRat (invSucc k) := by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      change ratNatCast (L * L) * invSucc (L * L * (k + 1) - 1) ≤ invSucc k + invSucc j
      have hpos : 1 ≤ L * L * (k + 1) := Nat.mul_pos hL2_pos (Nat.succ_pos k)
      have hex : ratNatCast (L * L) * invSucc (L * L * (k + 1) - 1) = invSucc k := by
        rw [invSucc_eq_inv (L * L * (k + 1) - 1), _root_.AxiomaticCircuits.nat_sub_add_cancel hpos,
            ratNatCast_mul (L * L) (k + 1),
            cc_mul_inv_cancel_left (cc_ratNatCast_ne_zero_of_pos hL2_pos)
                                   (cc_ratNatCast_ne_zero_of_pos (Nat.succ_pos k)),
            ← invSucc_eq_inv k]
      rw [hex]
      have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (invSucc k)
      rw [add_zero] at hp; exact hp
    exact realLe_trans hm1 hm2
  exact realLe_trans h_quad_L
    (realLe_congr (realMul_assoc (realOfNat (L * L)) _ _) (realEquiv_refl _)
      (realMul_le_mul_of_nonneg_right (realAbs_nonneg _) hscale_L))

/-- **Mutual Inverse Theorem 1: `realLnPos (realExp x) (realExp_pos x) ≈ᵣ x` for all `x : CauchyReal`**.
    Constructively differentiates `t ↦ realLnFrom (exp a) _ (exp t) - t` on `[min(0, x), max(0, x)]`
    via `hasUniformDeriv_comp` (`L982`), `hasUniformDeriv_lnFrom`, `hasUniformDeriv_exp`, and
    `ftc_zero_deriv_const`. -/
theorem realLnPos_realExp (x : CauchyReal) :
    realLnPos (realExp x) (realExp_pos x) ≈ᵣ x := by
  let a := ccRealMin realZero x
  let b := ccRealMax realZero x
  have ha0 : a ≤ᵣ realZero := cc_realMin_le_left realZero x
  have h0b : realZero ≤ᵣ b := cc_le_realMax_left realZero x
  have hax : a ≤ᵣ x := cc_realMin_le_right realZero x
  have hxb : x ≤ᵣ b := _root_.AxiomaticCircuits.shared_3_cc_le_realMax_right realZero x
  let c := realExp a
  let hc : RealPos c := realExp_pos a
  let d := realExp b
  have hdl := hasUniformDeriv_lnFrom c hc c d (realLe_refl c)
  have hde := hasUniformDeriv_exp a b
  have hmaps : ∀ t, a ≤ᵣ t → t ≤ᵣ b → c ≤ᵣ realExp t ∧ realExp t ≤ᵣ d :=
    fun _ hat htb => ⟨realExp_le_of_le hat, realExp_le_of_le htb⟩
  have hMi_pos : 0 < hc.idx + 1 := Nat.succ_pos hc.idx
  have hMi : ∀ u, c ≤ᵣ u → u ≤ᵣ d → realAbs (realInvFrom c hc u) ≤ᵣ realOfNat (hc.idx + 1) := by
    intro u _ _
    have hle := cc_realInvPos_le_invSucc (ccRealMaxPos c hc u)
    have hnn := cc_realInvPos_nonneg (ccRealMaxPos c hc u)
    intro j
    obtain ⟨N1, hN1⟩ := hle (2 * j + 1)
    obtain ⟨N2, hN2⟩ := hnn (2 * j + 1)
    refine ⟨natMax N1 N2, fun n hn => ?_⟩
    have s1 := hN1 n (Nat.le_trans (le_natMax_left _ _) hn)
    have s2 := hN2 n (Nat.le_trans (le_natMax_right _ _) hn)
    change (realInvFrom c hc u).seq n ≤ ratNatCast (hc.idx + 1) + invSucc (2 * j + 1) at s1
    change (0 : FieldLeanRat) ≤ (realInvFrom c hc u).seq n + invSucc (2 * j + 1) at s2
    have hi : (realInvFrom c hc u).seq n ≤ ratNatCast (hc.idx + 1) + invSucc j :=
      _root_.AxiomaticCircuits.m178_rat_le_trans s1 (_root_.AxiomaticCircuits.m178_rat_add_le_add_left
        (invSucc_le_invSucc (cc_le_two_mul_succ j)) _)
    have lo : -(ratNatCast (hc.idx + 1) + invSucc j) ≤ (realInvFrom c hc u).seq n := by
      have hL0 := ratNatCast_nonneg (hc.idx + 1)
      have hm1 : -(ratNatCast (hc.idx + 1) + invSucc (2 * j + 1)) ≤ -(invSucc (2 * j + 1)) := by
        rw [_root_.AxiomaticCircuits.shared_966_ct_neg_add_rev]
        have hp := cc_add_le_add_right (cc_neg_le_neg_rat hL0) (-(invSucc (2 * j + 1)))
        rwa [neg_zero, zero_add] at hp
      have hs : -(invSucc (2 * j + 1)) ≤ (realInvFrom c hc u).seq n := by
        have hp := cc_add_le_add_right s2 (-(invSucc (2 * j + 1)))
        rwa [zero_add, add_assoc, add_neg_cancel, add_zero] at hp
      have hk : -(ratNatCast (hc.idx + 1) + invSucc j) ≤
          -(ratNatCast (hc.idx + 1) + invSucc (2 * j + 1)) :=
        cc_neg_le_neg_rat (_root_.AxiomaticCircuits.m178_rat_add_le_add_left
          (invSucc_le_invSucc (cc_le_two_mul_succ j)) _)
      exact _root_.AxiomaticCircuits.m178_rat_le_trans hk (_root_.AxiomaticCircuits.m178_rat_le_trans hm1 hs)
    exact ratAbs_le_iff.mpr ⟨lo, hi⟩
  have hMe : ∀ t, a ≤ᵣ t → t ≤ᵣ b → realAbs (realExp t) ≤ᵣ realOfNat (realBound (realExp b)) :=
    fun t _ htb => cc_realExp_bounded_on b t htb
  have hd_comp := hasUniformDeriv_comp hMi_pos hdl hde hmaps hMi hMe
  have hd_sub := hasUniformDeriv_sub hd_comp (hasUniformDeriv_id a b)
  have hd_zero : HasUniformDeriv
      (fun t => realSub (realLnFrom c hc (realExp t)) t)
      (fun _ => realZero) a b _ :=
    hasUniformDeriv_congr
      (fun _ _ _ => realEquiv_refl _)
      (fun t hat _ => by
        have hinv_eq : realInvFrom c hc (realExp t) ≈ᵣ
            realInvPos (realExp t) (realExp_pos t) :=
          realInvFrom_eq_invPos c hc (realExp_pos t) (realExp_le_of_le hat)
        have hmul1 : realMul (realInvFrom c hc (realExp t)) (realExp t) ≈ᵣ realOne :=
          realEquiv_trans (realMul_congr hinv_eq (realEquiv_refl _))
            (realEquiv_trans (realMul_comm _ (realExp t))
              (realMul_invPos_cancel (realExp t) (realExp_pos t)))
        exact realEquiv_trans (realSub_congr hmul1 (realEquiv_refl realOne)) (realSub_self realOne))
      hd_sub
  have hGx_eq_G0 := ftc_zero_deriv_const hax hxb ha0 h0b hd_zero
  have hF0_zero : realSub (realLnFrom c hc (realExp realZero)) realZero ≈ᵣ realZero := by
    have hc0 := realLnFrom_eq_lnPos c hc (realExp_pos realZero) (realExp_le_of_le ha0)
    have hl0 := realEquiv_trans (realLnPos_congr (realExp_pos realZero) ccRealPos_one realExp_zero)
      realLnPos_one
    exact realEquiv_trans
      (realSub_congr (realEquiv_trans hc0 hl0) (realEquiv_refl realZero))
      (realSub_self realZero)
  have hFx_x := _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv (realEquiv_trans hGx_eq_G0 hF0_zero)
  exact realEquiv_trans
    (realEquiv_symm (realLnFrom_eq_lnPos c hc (realExp_pos x) (realExp_le_of_le hax)))
    hFx_x

/-- **Mutual Inverse Theorem 2: `realExp (realLnPos u hu) ≈ᵣ u` for all `u > 0` (`hu : RealPos u`)**.
    Short non-circular proof via `v := u * exp(-ln(u))`:
    `ln(v) ≈ᵣ ln(u) + ln(exp(-ln(u))) ≈ᵣ ln(u) - ln(u) ≈ᵣ 0`, so both Gibbs bounds
    `ln(v) ≤ᵣ v - 1` and `1 - 1/v ≤ᵣ ln(v)` force `1 ≤ᵣ v` and `v ≤ᵣ 1`, hence `v ≈ᵣ 1`
    and `exp(ln(u)) ≈ᵣ u` via `realExp_mul_neg` (`L4026`). -/
theorem realExp_realLnPos (u : CauchyReal) (hu : RealPos u) :
    realExp (realLnPos u hu) ≈ᵣ u := by
  let L := realLnPos u hu
  let emL := realExp (realNeg L)
  let v := realMul u emL
  let hv : RealPos v := realMul_pos hu (realExp_pos (realNeg L))
  have hln_v_zero : realLnPos v hv ≈ᵣ realZero :=
    realEquiv_trans
      (realLnPos_mul u emL hu (realExp_pos (realNeg L)))
      (realEquiv_trans
        (realAdd_congr (realEquiv_refl L) (realLnPos_realExp (realNeg L)))
        (realAdd_neg_cancel L))
  have h1_le_v : realOne ≤ᵣ v := by
    have h1 := realLe_congr hln_v_zero (realEquiv_refl _) (realLnPos_le_sub_one v hv)
    have h2 := realAdd_le_add h1 (realLe_refl realOne)
    have hrhs : realAdd (realSub v realOne) realOne ≈ᵣ v :=
      cc_realAdd_sub_cancel v realOne
    exact realLe_congr
      (realEquiv_trans (realAdd_comm realZero realOne) (realAdd_zero realOne))
      hrhs h2
  have hv_le_1 : v ≤ᵣ realOne := by
    have h1 := realLe_congr (realEquiv_refl _) hln_v_zero (realLnPos_ge_one_sub_inv v hv)
    have h2 := realAdd_le_add h1 (realLe_refl (realInvPos v hv))
    have hlhs : realAdd (realSub realOne (realInvPos v hv)) (realInvPos v hv) ≈ᵣ realOne :=
      cc_realAdd_sub_cancel realOne (realInvPos v hv)
    have h1_le_inv : realOne ≤ᵣ realInvPos v hv :=
      realLe_congr hlhs
        (realEquiv_trans (realAdd_comm realZero _) (realAdd_zero _)) h2
    have hv_nn : realZero ≤ᵣ v := realLe_trans _root_.AxiomaticCircuits.shared_754_realZero_le_one h1_le_v
    exact realLe_congr (realMul_one v) (realMul_invPos_cancel v hv)
      (realMul_le_mul_of_nonneg_left hv_nn h1_le_inv)
  have hv_eq_1 : v ≈ᵣ realOne := realLe_antisymm hv_le_1 h1_le_v
  have hmul_eL := realMul_congr hv_eq_1 (realEquiv_refl (realExp L))
  have hlhs_u : realMul v (realExp L) ≈ᵣ u :=
    realEquiv_trans
      (realMul_assoc u emL (realExp L))
      (realEquiv_trans
        (realMul_congr (realEquiv_refl u)
          (realEquiv_trans (realMul_comm emL (realExp L)) (realExp_mul_neg L)))
        (realMul_one u))
  exact realEquiv_trans
    (realEquiv_symm (realEquiv_trans (realMul_comm realOne (realExp L)) (realMul_one (realExp L))))
    (realEquiv_trans (realEquiv_symm hmul_eL) hlhs_u)

/-- **Corollary (`realLn` on `[1, ∞)` right-inverts `realExp`)**. -/
theorem realLn_realExp_of_ge_one (x : CauchyReal) (hx1 : realOne ≤ᵣ realExp x) :
    realLn (realExp x) hx1 ≈ᵣ x :=
  realEquiv_trans
    (realEquiv_symm (realLnPos_eq_realLn_of_ge_one (realExp_pos x) hx1))
    (realLnPos_realExp x)

/-- **Corollary (`realExp` left-inverts `realLn` on `[1, ∞)`)**. -/
theorem realExp_realLn_of_ge_one (u : CauchyReal) (hu : RealPos u) (hu1 : realOne ≤ᵣ u) :
    realExp (realLn u hu1) ≈ᵣ u :=
  realEquiv_trans
    (realExp_congr (realEquiv_symm (realLnPos_eq_realLn_of_ge_one hu hu1)))
    (realExp_realLnPos u hu)

/-!
## Section 7: Trigonometric Uniform Derivatives & 2nd-Order Harmonic Oscillator ODE
-/

/-- Amplitude bound `|realSin x| ≤ᵣ 1` derived constructively from `real_pythagoras` (`L5395`)
    and `realSq_nonneg` (`ConstructiveReal.lean:L1428`). -/
theorem realSin_abs_le_one (x : CauchyReal) : realAbs (realSin x) ≤ᵣ realOne := by
  have hsq_le : realMul (realSin x) (realSin x) ≤ᵣ realOne :=
    realLe_congr (realAdd_zero (realMul (realSin x) (realSin x))) (real_pythagoras x)
      (realAdd_le_add (realLe_refl _) (realSq_nonneg (realCos x)))
  intro k
  obtain ⟨N, hN⟩ := hsq_le k
  refine ⟨N, fun n hn => ?_⟩
  have hsq_n : (realSin x).seq n * (realSin x).seq n ≤ 1 + invSucc k := hN n hn
  cases instDecidableLeFieldLeanRat (ratAbs ((realSin x).seq n)) (1 + invSucc k) with
  | isTrue hle => exact hle
  | isFalse hnot =>
    exact False.elim (by
    have hlt : 1 + invSucc k < ratAbs ((realSin x).seq n) := cc_lt_of_not_le hnot
    have h01 : (0 : FieldLeanRat) ≤ 1 := by
      have h := invSucc_nonneg 0; rwa [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h
    have h1k_ge_1 : (1 : FieldLeanRat) ≤ 1 + invSucc k := by
      have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) 1; rwa [add_zero] at hp
    have ha_pos : (0 : FieldLeanRat) < ratAbs ((realSin x).seq n) :=
      _root_.AxiomaticCircuits.m178_rat_lt_of_lt_of_le (invSucc_pos k |> fun hk => by
        have hp := OrderedField.add_lt_add_left hk 1; rw [add_zero] at hp
        exact ord_lt_of_le_of_lt h01 hp) (le_of_lt hlt)
    have hm1 : 1 + invSucc k ≤ (1 + invSucc k) * (1 + invSucc k) := by
      have hm := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left h1k_ge_1 (_root_.AxiomaticCircuits.m178_rat_le_trans h01 h1k_ge_1)
      rwa [mul_one] at hm
    have hm2 : (1 + invSucc k) * (1 + invSucc k) <
        ratAbs ((realSin x).seq n) * ratAbs ((realSin x).seq n) :=
      ord_lt_of_le_of_lt
        (_root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right (le_of_lt hlt) (_root_.AxiomaticCircuits.m178_rat_le_trans h01 h1k_ge_1))
        (mul_lt_mul_of_pos_left hlt ha_pos)
    rw [← ratAbs_mul, ratAbs_of_nonneg (_root_.AxiomaticCircuits.shared_546_ct_mul_self_nonneg _)] at hm2
    exact absurd hsq_n (cc_not_le_of_gt (ord_lt_of_le_of_lt hm1 hm2)))

/-- Amplitude bound `|realCos x| ≤ᵣ 1` derived constructively from `real_pythagoras` (`L5395`). -/
theorem realCos_abs_le_one (x : CauchyReal) : realAbs (realCos x) ≤ᵣ realOne := by
  have hsq_le : realMul (realCos x) (realCos x) ≤ᵣ realOne :=
    realLe_congr
      (realEquiv_trans (realAdd_comm realZero _) (realAdd_zero _))
      (real_pythagoras x)
      (realAdd_le_add (realSq_nonneg (realSin x)) (realLe_refl _))
  intro k
  obtain ⟨N, hN⟩ := hsq_le k
  refine ⟨N, fun n hn => ?_⟩
  have hsq_n : (realCos x).seq n * (realCos x).seq n ≤ 1 + invSucc k := hN n hn
  cases instDecidableLeFieldLeanRat (ratAbs ((realCos x).seq n)) (1 + invSucc k) with
  | isTrue hle => exact hle
  | isFalse hnot =>
    exact False.elim (by
    have hlt : 1 + invSucc k < ratAbs ((realCos x).seq n) := cc_lt_of_not_le hnot
    have h01 : (0 : FieldLeanRat) ≤ 1 := by
      have h := invSucc_nonneg 0; rwa [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h
    have h1k_ge_1 : (1 : FieldLeanRat) ≤ 1 + invSucc k := by
      have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) 1; rwa [add_zero] at hp
    have ha_pos : (0 : FieldLeanRat) < ratAbs ((realCos x).seq n) :=
      _root_.AxiomaticCircuits.m178_rat_lt_of_lt_of_le (invSucc_pos k |> fun hk => by
        have hp := OrderedField.add_lt_add_left hk 1; rw [add_zero] at hp
        exact ord_lt_of_le_of_lt h01 hp) (le_of_lt hlt)
    have hm1 : 1 + invSucc k ≤ (1 + invSucc k) * (1 + invSucc k) := by
      have hm := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left h1k_ge_1 (_root_.AxiomaticCircuits.m178_rat_le_trans h01 h1k_ge_1)
      rwa [mul_one] at hm
    have hm2 : (1 + invSucc k) * (1 + invSucc k) <
        ratAbs ((realCos x).seq n) * ratAbs ((realCos x).seq n) :=
      ord_lt_of_le_of_lt
        (_root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right (le_of_lt hlt) (_root_.AxiomaticCircuits.m178_rat_le_trans h01 h1k_ge_1))
        (mul_lt_mul_of_pos_left hlt ha_pos)
    rw [← ratAbs_mul, ratAbs_of_nonneg (_root_.AxiomaticCircuits.shared_546_ct_mul_self_nonneg _)] at hm2
    exact absurd hsq_n (cc_not_le_of_gt (ord_lt_of_le_of_lt hm1 hm2)))

private theorem cc_half_add_half_sq (z : CauchyReal) :
    realAdd (realMul (realOfRat (inv (ratNatCast 2))) (realMul z z))
            (realMul (realOfRat (inv (ratNatCast 2))) (realMul z z)) ≈ᵣ
    realMul (realAbs z) (realAbs z) := by
  intro j; refine ⟨0, fun n _ => ?_⟩
  let q := z.seq n
  change ratAbs (((inv (ratNatCast 2) * (q * q)) + (inv (ratNatCast 2) * (q * q))) -
    (ratAbs q * ratAbs q)) ≤ invSucc j
  rw [← add_mul]
  have h2 : inv (ratNatCast 2) + inv (ratNatCast 2) = (1 : FieldLeanRat) := by
    have hh := invSucc_add_invSucc_eq 0
    rwa [invSucc_eq_inv 1, invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at hh
  rw [h2, one_mul, ← ratAbs_mul, ratAbs_of_nonneg (_root_.AxiomaticCircuits.shared_546_ct_mul_self_nonneg q), sub_self, ratAbs_zero]
  exact invSucc_nonneg j

/-- **Uniform Derivative `(realSin)' = realCos`** on `[a, b]` with linear modulus `ω(k) = k`,
    combining `realSin_add`, `realSin_abs_le_one`, `realCos_abs_le_one`, and the alternating
    Leibniz quadratic remainders `(1/2) h² + (1/2) h² = |h|²`. -/
theorem hasUniformDeriv_sin (a b : CauchyReal) :
    HasUniformDeriv realSin realCos a b (fun k => k) := by
  intro k x y _ _ _ _ hxy
  let h := realSub y x
  let hc := ccClampUnit h
  have hh_le_1 : realAbs h ≤ᵣ realOne :=
    realLe_trans hxy (by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      have h1 := invSucc_le_invSucc (Nat.zero_le k)
      rw [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h1
      have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) 1
      rw [add_zero] at hp; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 hp)
  have hhc_eq : hc ≈ᵣ h := ccClampUnit_eq_of_abs_le_one hh_le_1
  have hsin_rem : realAbs (realSub (realSin h) h) ≤ᵣ
      realMul (realOfRat (inv (ratNatCast 2))) (realMul h h) :=
    realLe_congr
      (realAbs_congr (realSub_congr (realSin_congr hhc_eq) hhc_eq))
      (realMul_congr (realEquiv_refl _) (realMul_congr hhc_eq hhc_eq))
      (realSin_quad_rem_of_unit_abs_seq hc (ccClampUnit_abs_seq_le_one_rat h))
  have hcos_rem : realAbs (realSub (realCos h) realOne) ≤ᵣ
      realMul (realOfRat (inv (ratNatCast 2))) (realMul h h) :=
    realLe_congr
      (realAbs_congr (realSub_congr (realCos_congr hhc_eq) (realEquiv_refl realOne)))
      (realMul_congr (realEquiv_refl _) (realMul_congr hhc_eq hhc_eq))
      (realCos_quad_rem_of_unit_abs_seq hc (ccClampUnit_abs_seq_le_one_rat h))
  have hident :
      realSub (realSub (realSin y) (realSin x)) (realMul (realCos x) h) ≈ᵣ
      realAdd (realMul (realSin x) (realSub (realCos h) realOne))
              (realMul (realCos x) (realSub (realSin h) h)) := by
    have hxh : realAdd x h ≈ᵣ y :=
      fun j => ⟨0, fun n _ => by
        change ratAbs ((x.seq n + (y.seq n - x.seq n)) - y.seq n) ≤ invSucc j
        rw [add_comm (x.seq n), sub_add_cancel, sub_self, ratAbs_zero]
        exact invSucc_nonneg j⟩
    have hy_add := realEquiv_trans (realSin_congr (realEquiv_symm hxh)) (realSin_add x h)
    have hre :
        realSub (realSub (realAdd (realMul (realSin x) (realCos h)) (realMul (realCos x) (realSin h)))
                         (realSin x))
                (realMul (realCos x) h) ≈ᵣ
        realAdd (realMul (realSin x) (realSub (realCos h) realOne))
                (realMul (realCos x) (realSub (realSin h) h)) :=
      fun j => ⟨0, fun n _ => by
        change ratAbs (((((realSin x).seq n * (realCos h).seq n +
                          (realCos x).seq n * (realSin h).seq n) - (realSin x).seq n) -
                        (realCos x).seq n * h.seq n) -
                       ((realSin x).seq n * ((realCos h).seq n - 1) +
                        (realCos x).seq n * ((realSin h).seq n - h.seq n))) ≤ invSucc j
        rw [cc_ring_trig_sin, sub_self, ratAbs_zero]
        exact invSucc_nonneg j⟩
    exact realEquiv_trans
      (realSub_congr (realSub_congr hy_add (realEquiv_refl _)) (realEquiv_refl _)) hre
  have ht1 : realAbs (realMul (realSin x) (realSub (realCos h) realOne)) ≤ᵣ
      realMul (realOfRat (inv (ratNatCast 2))) (realMul h h) :=
    realLe_trans (realLe_of_equiv (realAbs_mul _ _))
      (realLe_congr (realEquiv_refl _)
        (realEquiv_trans (realMul_comm realOne _) (realMul_one _))
        (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _)
          (realSin_abs_le_one x) hcos_rem))
  have ht2 : realAbs (realMul (realCos x) (realSub (realSin h) h)) ≤ᵣ
      realMul (realOfRat (inv (ratNatCast 2))) (realMul h h) :=
    realLe_trans (realLe_of_equiv (realAbs_mul _ _))
      (realLe_congr (realEquiv_refl _)
        (realEquiv_trans (realMul_comm realOne _) (realMul_one _))
        (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _)
          (realCos_abs_le_one x) hsin_rem))
  have hquad : realAbs (realSub (realSub (realSin y) (realSin x)) (realMul (realCos x) h)) ≤ᵣ
      realMul (realAbs h) (realAbs h) :=
    realLe_trans (realLe_of_equiv (realAbs_congr hident))
      (realLe_trans (realAbs_add_le _ _)
        (realLe_congr (realEquiv_refl _) (cc_half_add_half_sq h) (realAdd_le_add ht1 ht2)))
  exact realLe_trans hquad
    (realMul_le_mul_of_nonneg (realAbs_nonneg h) (realAbs_nonneg h) hxy (realLe_refl _))

/-- **Uniform Derivative `(realCos)' = -realSin`** on `[a, b]` with linear modulus `ω(k) = k`. -/
theorem hasUniformDeriv_cos (a b : CauchyReal) :
    HasUniformDeriv realCos (fun x => realNeg (realSin x)) a b (fun k => k) := by
  intro k x y _ _ _ _ hxy
  let h := realSub y x
  let hc := ccClampUnit h
  have hh_le_1 : realAbs h ≤ᵣ realOne :=
    realLe_trans hxy (by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      have h1 := invSucc_le_invSucc (Nat.zero_le k)
      rw [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one] at h1
      have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) 1
      rw [add_zero] at hp; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 hp)
  have hhc_eq : hc ≈ᵣ h := ccClampUnit_eq_of_abs_le_one hh_le_1
  have hsin_rem : realAbs (realSub (realSin h) h) ≤ᵣ
      realMul (realOfRat (inv (ratNatCast 2))) (realMul h h) :=
    realLe_congr
      (realAbs_congr (realSub_congr (realSin_congr hhc_eq) hhc_eq))
      (realMul_congr (realEquiv_refl _) (realMul_congr hhc_eq hhc_eq))
      (realSin_quad_rem_of_unit_abs_seq hc (ccClampUnit_abs_seq_le_one_rat h))
  have hcos_rem : realAbs (realSub (realCos h) realOne) ≤ᵣ
      realMul (realOfRat (inv (ratNatCast 2))) (realMul h h) :=
    realLe_congr
      (realAbs_congr (realSub_congr (realCos_congr hhc_eq) (realEquiv_refl realOne)))
      (realMul_congr (realEquiv_refl _) (realMul_congr hhc_eq hhc_eq))
      (realCos_quad_rem_of_unit_abs_seq hc (ccClampUnit_abs_seq_le_one_rat h))
  have hident :
      realSub (realSub (realCos y) (realCos x)) (realMul (realNeg (realSin x)) h) ≈ᵣ
      realAdd (realMul (realCos x) (realSub (realCos h) realOne))
              (realNeg (realMul (realSin x) (realSub (realSin h) h))) := by
    have hxh : realAdd x h ≈ᵣ y :=
      fun j => ⟨0, fun n _ => by
        change ratAbs ((x.seq n + (y.seq n - x.seq n)) - y.seq n) ≤ invSucc j
        rw [add_comm (x.seq n), sub_add_cancel, sub_self, ratAbs_zero]
        exact invSucc_nonneg j⟩
    have hy_add := realEquiv_trans (realCos_congr (realEquiv_symm hxh)) (realCos_add x h)
    have hre :
        realSub (realSub (realSub (realMul (realCos x) (realCos h)) (realMul (realSin x) (realSin h)))
                         (realCos x))
                (realMul (realNeg (realSin x)) h) ≈ᵣ
        realAdd (realMul (realCos x) (realSub (realCos h) realOne))
                (realNeg (realMul (realSin x) (realSub (realSin h) h))) :=
      fun j => ⟨0, fun n _ => by
        change ratAbs (((((realCos x).seq n * (realCos h).seq n -
                          (realSin x).seq n * (realSin h).seq n) - (realCos x).seq n) -
                        (-((realSin x).seq n)) * h.seq n) -
                       ((realCos x).seq n * ((realCos h).seq n - 1) +
                        -((realSin x).seq n * ((realSin h).seq n - h.seq n)))) ≤ invSucc j
        rw [cc_ring_trig_cos, sub_self, ratAbs_zero]
        exact invSucc_nonneg j⟩
    exact realEquiv_trans
      (realSub_congr (realSub_congr hy_add (realEquiv_refl _)) (realEquiv_refl _)) hre
  have ht1 : realAbs (realMul (realCos x) (realSub (realCos h) realOne)) ≤ᵣ
      realMul (realOfRat (inv (ratNatCast 2))) (realMul h h) :=
    realLe_trans (realLe_of_equiv (realAbs_mul _ _))
      (realLe_congr (realEquiv_refl _)
        (realEquiv_trans (realMul_comm realOne _) (realMul_one _))
        (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _)
          (realCos_abs_le_one x) hcos_rem))
  have ht2 : realAbs (realNeg (realMul (realSin x) (realSub (realSin h) h))) ≤ᵣ
      realMul (realOfRat (inv (ratNatCast 2))) (realMul h h) :=
    realLe_trans
      (realLe_of_equiv (realEquiv_trans (realAbs_neg _) (realAbs_mul _ _)))
      (realLe_congr (realEquiv_refl _)
        (realEquiv_trans (realMul_comm realOne _) (realMul_one _))
        (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _)
          (realSin_abs_le_one x) hsin_rem))
  have hquad : realAbs (realSub (realSub (realCos y) (realCos x)) (realMul (realNeg (realSin x)) h)) ≤ᵣ
      realMul (realAbs h) (realAbs h) :=
    realLe_trans (realLe_of_equiv (realAbs_congr hident))
      (realLe_trans (realAbs_add_le _ _)
        (realLe_congr (realEquiv_refl _) (cc_half_add_half_sq h) (realAdd_le_add ht1 ht2)))
  exact realLe_trans hquad
    (realMul_le_mul_of_nonneg (realAbs_nonneg h) (realAbs_nonneg h) hxy (realLe_refl _))

/-- Twice the specific mechanical energy `E₂(t) := v(t)² + ω² x(t)²` along trajectory `(x, v)`. -/
def harmonicEnergy2 (ω : CauchyReal) (x v : CauchyReal → CauchyReal) (t : CauchyReal) : CauchyReal :=
  realAdd (realMul (v t) (v t)) (realMul (realMul ω ω) (realMul (x t) (x t)))

/-- Closed-form harmonic oscillator phase `φ(t) := ω * (t - t₀)`. -/
def harmonicPhase (ω t₀ t : CauchyReal) : CauchyReal :=
  realMul ω (realSub t t₀)

/-- Closed-form harmonic oscillator displacement:
    `x(t) := x₀ cos(ω (t - t₀)) + (v₀ / ω) sin(ω (t - t₀))`. -/
def harmonicDisp (x₀ v₀ ω : CauchyReal) (hω : RealPos ω) (t₀ t : CauchyReal) : CauchyReal :=
  realAdd
    (realMul x₀ (realCos (harmonicPhase ω t₀ t)))
    (realMul (realMul v₀ (realInvPos ω hω)) (realSin (harmonicPhase ω t₀ t)))

/-- Closed-form harmonic oscillator velocity:
    `v(t) := -(ω x₀) sin(ω (t - t₀)) + v₀ cos(ω (t - t₀))`. -/
def harmonicVel (x₀ v₀ ω t₀ t : CauchyReal) : CauchyReal :=
  realAdd
    (realNeg (realMul (realMul ω x₀) (realSin (harmonicPhase ω t₀ t))))
    (realMul v₀ (realCos (harmonicPhase ω t₀ t)))

/-- Closed-form harmonic oscillator acceleration: `acc(t) := -ω² x(t)`. -/
def harmonicAcc (x₀ v₀ ω : CauchyReal) (hω : RealPos ω) (t₀ t : CauchyReal) : CauchyReal :=
  realNeg (realMul (realMul ω ω) (harmonicDisp x₀ v₀ ω hω t₀ t))

/-- Constructive 2nd-order harmonic oscillator specification on compact `[a, b]`. -/
structure IsHarmonicOscillatorOn
    (x v acc : CauchyReal → CauchyReal)
    (ω a b : CauchyReal) (ωx ωv : Nat → Nat)
    (Bx Bv Mv : Nat) : Prop where
  hBx : 0 < Bx
  hBv : 0 < Bv
  deriv_x : HasUniformDeriv x v a b ωx
  deriv_v : HasUniformDeriv v acc a b ωv
  ode_law : ∀ t, a ≤ᵣ t → t ≤ᵣ b →
    acc t ≈ᵣ realNeg (realMul (realMul ω ω) (x t))
  bound_x : ∀ t, a ≤ᵣ t → t ≤ᵣ b → realAbs (x t) ≤ᵣ realOfNat Bx
  bound_v : ∀ t, a ≤ᵣ t → t ≤ᵣ b → realAbs (v t) ≤ᵣ realOfNat Bv
  bound_acc : ∀ t, a ≤ᵣ t → t ≤ᵣ b → realAbs (acc t) ≤ᵣ realOfNat Mv

/-- Reusable chain-rule combinator `(f(t)²)' = (f(t) + f(t)) * f'(t)` via `hasUniformDeriv_sq` (`L3369`). -/
theorem hasUniformDeriv_sq_of_bounded
    {f f' : CauchyReal → CauchyReal} {a b : CauchyReal} {ωf : Nat → Nat} {Bf Mf : Nat}
    (hf : HasUniformDeriv f f' a b ωf)
    (hfb : ∀ t, a ≤ᵣ t → t ≤ᵣ b → realAbs (f t) ≤ᵣ realOfNat Bf)
    (hf'b : ∀ t, a ≤ᵣ t → t ≤ᵣ b → realAbs (f' t) ≤ᵣ realOfNat Mf) :
    ∃ ωsq : Nat → Nat,
      HasUniformDeriv
        (fun t => realMul (f t) (f t))
        (fun t => realMul (realAdd (f t) (f t)) (f' t))
        a b ωsq := by
  let lo := realNeg (realOfNat Bf)
  let hi := realOfNat Bf
  have hMg : 0 < 2 * Bf + 1 := Nat.succ_pos (2 * Bf)
  have hg := hasUniformDeriv_sq lo hi
  have hmaps : ∀ t, a ≤ᵣ t → t ≤ᵣ b → lo ≤ᵣ f t ∧ f t ≤ᵣ hi :=
    fun t hat htb => cc_abs_le_imp_bounds (hfb t hat htb)
  have hgb' : ∀ u, lo ≤ᵣ u → u ≤ᵣ hi → realAbs (realAdd u u) ≤ᵣ realOfNat (2 * Bf + 1) :=
    fun u hlo hhi => cc_double_bound_on_box Bf u hlo hhi
  exact ⟨_, hasUniformDeriv_comp (g := fun x => realMul x x) (g' := fun x => realAdd x x)
    hMg hg hf hmaps hgb' hf'b⟩

private theorem cc_abs_on_interval {a b t : CauchyReal}
    (hat : a ≤ᵣ t) (htb : t ≤ᵣ b) :
    realAbs t ≤ᵣ realOfNat (realBound a + realBound b) := by
  have ha := (cc_abs_le_imp_bounds (realAbs_le_realBound a)).1
  have hb := (cc_abs_le_imp_bounds (realAbs_le_realBound b)).2
  have hlo : realNeg (realOfNat (realBound a + realBound b)) ≤ᵣ t := by
    have hle : realNeg (realOfNat (realBound a + realBound b)) ≤ᵣ realNeg (realOfNat (realBound a)) :=
      realLe_neg_iff.mp (by
        intro j; refine ⟨0, fun _ _ => ?_⟩
        change ratNatCast (realBound a) ≤ ratNatCast (realBound a + realBound b) + invSucc j
        rw [ratNatCast_add]
        have h1 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (ratNatCast_nonneg (realBound b))
          (ratNatCast (realBound a))
        rw [add_zero] at h1
        have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j)
          (ratNatCast (realBound a) + ratNatCast (realBound b))
        rw [add_zero] at h2; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2)
    exact realLe_trans hle (realLe_trans ha hat)
  have hhi : t ≤ᵣ realOfNat (realBound a + realBound b) := by
    have hle : realOfNat (realBound b) ≤ᵣ realOfNat (realBound a + realBound b) := by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      change ratNatCast (realBound b) ≤ ratNatCast (realBound a + realBound b) + invSucc j
      rw [ratNatCast_add, add_comm (ratNatCast (realBound a))]
      have h1 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (ratNatCast_nonneg (realBound a))
        (ratNatCast (realBound b))
      rw [add_zero] at h1
      have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j)
        (ratNatCast (realBound b) + ratNatCast (realBound a))
      rw [add_zero] at h2; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2
    exact realLe_trans htb (realLe_trans hb hle)
  intro k
  obtain ⟨N1, hN1⟩ := hlo k
  obtain ⟨N2, hN2⟩ := hhi k
  refine ⟨natMax N1 N2, fun n hn => ?_⟩
  have s1 := hN1 n (Nat.le_trans (le_natMax_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (le_natMax_right _ _) hn)
  have s1' : -(ratNatCast (realBound a + realBound b) + invSucc k) ≤ t.seq n := by
    change -(ratNatCast (realBound a + realBound b)) ≤ t.seq n + invSucc k at s1
    have hsub := cc_add_le_add_right s1 (-(invSucc k))
    rw [add_assoc (t.seq n), add_neg_cancel, add_zero] at hsub
    rwa [_root_.AxiomaticCircuits.shared_966_ct_neg_add_rev]
  exact ratAbs_le_iff.mpr ⟨s1', s2⟩

private theorem cc_realOfNat_mul (a b : Nat) :
    realMul (realOfNat a) (realOfNat b) ≈ᵣ realOfNat (a * b) := by
  intro j; refine ⟨0, fun _ _ => ?_⟩
  change ratAbs ((ratNatCast a * ratNatCast b) - ratNatCast (a * b)) ≤ invSucc j
  rw [← ratNatCast_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg j

theorem shared_18_cc_one_eq_realOfNat_one : realOne ≈ᵣ realOfNat 1 := by
  intro j; refine ⟨0, fun _ _ => ?_⟩
  change ratAbs (1 - ratNatCast 1) ≤ invSucc j
  rw [_root_.AxiomaticCircuits.ratNatCast_one, sub_self, ratAbs_zero]; exact invSucc_nonneg j

/-- **Harmonic Oscillator Theorem 1 (Closed-Form Constructive Solution & IVP Satisfaction)**:
    For any `(x₀, v₀)` at `t₀` and `hω : RealPos ω`, `(harmonicDisp, harmonicVel, harmonicAcc)`
    solves `IsHarmonicOscillatorOn` on `[a, b]` and satisfies `x(t₀) ≈ᵣ x₀`, `v(t₀) ≈ᵣ v₀`. -/
theorem harmonicOscillator_closedForm_solves_ode
    (x₀ v₀ ω : CauchyReal) (hω : RealPos ω) (t₀ a b : CauchyReal) :
    (∃ (ωx ωv : Nat → Nat) (Bx Bv Mv : Nat),
      IsHarmonicOscillatorOn
        (harmonicDisp x₀ v₀ ω hω t₀)
        (harmonicVel x₀ v₀ ω t₀)
        (harmonicAcc x₀ v₀ ω hω t₀)
        ω a b ωx ωv Bx Bv Mv) ∧
    (harmonicDisp x₀ v₀ ω hω t₀ t₀ ≈ᵣ x₀) ∧
    (harmonicVel x₀ v₀ ω t₀ t₀ ≈ᵣ v₀) := by
  let Bw := realBound ω
  let Bt := realBound a + realBound b + realBound t₀
  let Bp := Bw * Bt + realBound (realMul ω (realSub realOne realZero))
  have hmaps_p : ∀ t, a ≤ᵣ t → t ≤ᵣ b →
      realNeg (realOfNat Bp) ≤ᵣ harmonicPhase ω t₀ t ∧
      harmonicPhase ω t₀ t ≤ᵣ realOfNat Bp := by
    intro t hat htb
    have ht_bd := cc_abs_on_interval hat htb
    have hsub_bd : realAbs (realSub t t₀) ≤ᵣ realOfNat Bt :=
      _root_.AxiomaticCircuits.shared_947_cc_abs_sub_bound ht_bd (realAbs_le_realBound t₀)
    have hprod_bd : realAbs (harmonicPhase ω t₀ t) ≤ᵣ realOfNat (Bw * Bt) :=
      realLe_congr (realEquiv_symm (realAbs_mul ω (realSub t t₀))) (cc_realOfNat_mul Bw Bt)
        (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _)
          (realAbs_le_realBound ω) hsub_bd)
    have hle_Bp : realOfNat (Bw * Bt) ≤ᵣ realOfNat Bp := by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      change ratNatCast (Bw * Bt) ≤ ratNatCast Bp + invSucc j
      rw [ratNatCast_add]
      have h1 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left
        (ratNatCast_nonneg (realBound (realMul ω (realSub realOne realZero))))
        (ratNatCast (Bw * Bt))
      rw [add_zero] at h1
      have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j)
        (ratNatCast (Bw * Bt) + ratNatCast (realBound (realMul ω (realSub realOne realZero))))
      rw [add_zero] at h2; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2
    exact cc_abs_le_imp_bounds (realLe_trans hprod_bd hle_Bp)
  have hd_p_bound : ∀ t, a ≤ᵣ t → t ≤ᵣ b →
      realAbs (realMul ω (realSub realOne realZero)) ≤ᵣ realOfNat Bp := by
    intro _ _ _
    refine realLe_trans (realAbs_le_realBound _) ?_
    intro j; refine ⟨0, fun _ _ => ?_⟩
    change ratNatCast (realBound (realMul ω (realSub realOne realZero))) ≤ ratNatCast Bp + invSucc j
    rw [ratNatCast_add, add_comm (ratNatCast (Bw * Bt))]
    have h1 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (ratNatCast_nonneg (Bw * Bt))
      (ratNatCast (realBound (realMul ω (realSub realOne realZero))))
    rw [add_zero] at h1
    have h2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j)
      (ratNatCast (realBound (realMul ω (realSub realOne realZero))) + ratNatCast (Bw * Bt))
    rw [add_zero] at h2; exact _root_.AxiomaticCircuits.m178_rat_le_trans h1 h2
  let pLo := realNeg (realOfNat Bp)
  let pHi := realOfNat Bp
  have hd_phase :=
    hasUniformDeriv_scale ω
      (hasUniformDeriv_sub (hasUniformDeriv_id a b) (hasUniformDeriv_const t₀ a b))
  have hsin_le_nat1 : ∀ u : CauchyReal, realAbs (realNeg (realSin u)) ≤ᵣ realOfNat 1 :=
    fun u => cc_abs_neg_le_of_abs_le
      (realLe_congr (realEquiv_refl _) _root_.AxiomaticCircuits.shared_18_cc_one_eq_realOfNat_one (realSin_abs_le_one u))
  have hcos_le_nat1 : ∀ u : CauchyReal, realAbs (realCos u) ≤ᵣ realOfNat 1 :=
    fun u => realLe_congr (realEquiv_refl _) _root_.AxiomaticCircuits.shared_18_cc_one_eq_realOfNat_one (realCos_abs_le_one u)
  have hd_cos_p :=
    hasUniformDeriv_comp (Nat.succ_pos 0)
      (hasUniformDeriv_cos pLo pHi) hd_phase hmaps_p
      (fun u _ _ => hsin_le_nat1 u) hd_p_bound
  have hd_sin_p :=
    hasUniformDeriv_comp (Nat.succ_pos 0)
      (hasUniformDeriv_sin pLo pHi) hd_phase hmaps_p
      (fun u _ _ => hcos_le_nat1 u) hd_p_bound
  have hd_disp_raw :=
    hasUniformDeriv_add
      (hasUniformDeriv_scale x₀ hd_cos_p)
      (hasUniformDeriv_scale (realMul v₀ (realInvPos ω hω)) hd_sin_p)
  have hdisp_simp : ∀ t : CauchyReal,
      realAdd
        (realMul x₀ (realMul (realNeg (realSin (harmonicPhase ω t₀ t)))
                             (realMul ω (realSub realOne realZero))))
        (realMul (realMul v₀ (realInvPos ω hω))
                 (realMul (realCos (harmonicPhase ω t₀ t))
                          (realMul ω (realSub realOne realZero)))) ≈ᵣ
      harmonicVel x₀ v₀ ω t₀ t := by
    intro t
    have hw1 : realMul ω (realSub realOne realZero) ≈ᵣ ω :=
      realEquiv_trans (realMul_congr (realEquiv_refl ω) (realSub_zero realOne)) (realMul_one ω)
    have ht1 : realMul x₀ (realMul (realNeg (realSin (harmonicPhase ω t₀ t)))
                 (realMul ω (realSub realOne realZero))) ≈ᵣ
        realNeg (realMul (realMul ω x₀) (realSin (harmonicPhase ω t₀ t))) :=
      realEquiv_trans
        (realMul_congr (realEquiv_refl x₀) (realMul_congr (realEquiv_refl _) hw1))
        (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
          let sn := (realSin (harmonicPhase ω t₀ t)).seq n
          change x₀.seq n * ((-sn) * ω.seq n) = -((ω.seq n * x₀.seq n) * sn)
          rw [neg_mul, mul_neg, mul_comm sn (ω.seq n), ← mul_assoc, mul_comm (x₀.seq n) (ω.seq n)])
    have ht2 : realMul (realMul v₀ (realInvPos ω hω))
                 (realMul (realCos (harmonicPhase ω t₀ t))
                          (realMul ω (realSub realOne realZero))) ≈ᵣ
        realMul v₀ (realCos (harmonicPhase ω t₀ t)) := by
      have hre : realMul (realMul v₀ (realInvPos ω hω))
                   (realMul (realCos (harmonicPhase ω t₀ t)) ω) ≈ᵣ
          realMul (realMul v₀ (realCos (harmonicPhase ω t₀ t)))
                  (realMul ω (realInvPos ω hω)) :=
        realEquiv_trans (_root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 v₀ (realInvPos ω hω) (realCos (harmonicPhase ω t₀ t)) ω)
          (realMul_congr (realEquiv_refl _) (realMul_comm (realInvPos ω hω) ω))
      exact realEquiv_trans
        (realMul_congr (realEquiv_refl _) (realMul_congr (realEquiv_refl _) hw1))
        (realEquiv_trans hre
          (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_invPos_cancel ω hω))
            (realMul_one _)))
    exact realAdd_congr ht1 ht2
  have hd_disp : HasUniformDeriv (harmonicDisp x₀ v₀ ω hω t₀) (harmonicVel x₀ v₀ ω t₀) a b _ :=
    hasUniformDeriv_congr (fun _ _ _ => realEquiv_refl _) (fun t _ _ => hdisp_simp t) hd_disp_raw
  have hd_vel_raw :=
    hasUniformDeriv_add
      (hasUniformDeriv_neg (hasUniformDeriv_scale (realMul ω x₀) hd_sin_p))
      (hasUniformDeriv_scale v₀ hd_cos_p)
  have hvel_simp : ∀ t : CauchyReal,
      realAdd
        (realNeg (realMul (realMul ω x₀)
                          (realMul (realCos (harmonicPhase ω t₀ t))
                                   (realMul ω (realSub realOne realZero)))))
        (realMul v₀ (realMul (realNeg (realSin (harmonicPhase ω t₀ t)))
                             (realMul ω (realSub realOne realZero)))) ≈ᵣ
      harmonicAcc x₀ v₀ ω hω t₀ t := by
    intro t
    have hw1 : realMul ω (realSub realOne realZero) ≈ᵣ ω :=
      realEquiv_trans (realMul_congr (realEquiv_refl ω) (realSub_zero realOne)) (realMul_one ω)
    have hsin_term :
        realMul (realMul ω ω)
          (realMul (realMul v₀ (realInvPos ω hω)) (realSin (harmonicPhase ω t₀ t))) ≈ᵣ
        realMul v₀ (realMul (realSin (harmonicPhase ω t₀ t)) ω) := by
      have hre : realMul (realMul ω ω)
          (realMul (realMul v₀ (realInvPos ω hω)) (realSin (harmonicPhase ω t₀ t))) ≈ᵣ
          realMul (realMul v₀ (realMul (realSin (harmonicPhase ω t₀ t)) ω))
                  (realMul ω (realInvPos ω hω)) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
          let wn := ω.seq n; let vn := v₀.seq n; let iwn := (realInvPos ω hω).seq n
          let sn := (realSin (harmonicPhase ω t₀ t)).seq n
          change (wn * wn) * ((vn * iwn) * sn) = (vn * (sn * wn)) * (wn * iwn)
          rw [mul_comm (vn * iwn) sn, mul_assoc wn wn (sn * (vn * iwn)),
              ← mul_assoc wn sn (vn * iwn), mul_comm wn sn,
              ← mul_assoc (sn * wn) vn iwn, mul_comm wn ((sn * wn * vn) * iwn),
              mul_assoc (sn * wn * vn) iwn wn, mul_comm iwn wn,
              mul_comm (sn * wn) vn]
      exact realEquiv_trans hre
        (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_invPos_cancel ω hω))
          (realMul_one _))
    have hlhs :
        realAdd
          (realNeg (realMul (realMul ω x₀)
                            (realMul (realCos (harmonicPhase ω t₀ t))
                                     (realMul ω (realSub realOne realZero)))))
          (realMul v₀ (realMul (realNeg (realSin (harmonicPhase ω t₀ t)))
                               (realMul ω (realSub realOne realZero)))) ≈ᵣ
        realAdd
          (realNeg (realMul (realMul ω ω) (realMul x₀ (realCos (harmonicPhase ω t₀ t)))))
          (realNeg (realMul v₀ (realMul (realSin (harmonicPhase ω t₀ t)) ω))) :=
      realAdd_congr
        (realNeg_congr (realEquiv_trans
          (realMul_congr (realEquiv_refl _) (realMul_congr (realEquiv_refl _) hw1))
          (realEquiv_trans
            (realMul_congr (realEquiv_refl _) (realMul_comm (realCos (harmonicPhase ω t₀ t)) ω))
            (_root_.AxiomaticCircuits.shared_641_ce_realMul_rearr4 ω x₀ ω (realCos (harmonicPhase ω t₀ t))))))
        (realEquiv_trans
          (realMul_congr (realEquiv_refl v₀) (realMul_congr (realEquiv_refl _) hw1))
          (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
            let sn := (realSin (harmonicPhase ω t₀ t)).seq n
            change v₀.seq n * ((-sn) * ω.seq n) = -(v₀.seq n * (sn * ω.seq n))
            rw [neg_mul, mul_neg]))
    have hrhs :
        realAdd
          (realNeg (realMul (realMul ω ω) (realMul x₀ (realCos (harmonicPhase ω t₀ t)))))
          (realNeg (realMul (realMul ω ω)
            (realMul (realMul v₀ (realInvPos ω hω)) (realSin (harmonicPhase ω t₀ t))))) ≈ᵣ
        harmonicAcc x₀ v₀ ω hω t₀ t :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
        let w2 := ω.seq n * ω.seq n
        let t1 := x₀.seq n * (realCos (harmonicPhase ω t₀ t)).seq n
        let t2 := (v₀.seq n * (realInvPos ω hω).seq n) * (realSin (harmonicPhase ω t₀ t)).seq n
        change -(w2 * t1) + -(w2 * t2) = -(w2 * (t1 + t2))
        rw [mul_add, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev]
    exact realEquiv_trans hlhs
      (realEquiv_trans (realAdd_congr (realEquiv_refl _) (realNeg_congr (realEquiv_symm hsin_term))) hrhs)
  have hd_vel : HasUniformDeriv (harmonicVel x₀ v₀ ω t₀) (harmonicAcc x₀ v₀ ω hω t₀) a b _ :=
    hasUniformDeriv_congr (fun _ _ _ => realEquiv_refl _) (fun t _ _ => hvel_simp t) hd_vel_raw
  -- Uniform integer amplitude bounds `Bx, Bv, Mv` on `[a, b]`
  let Bx := realBound x₀ + realBound (realMul v₀ (realInvPos ω hω))
  let Bv := realBound (realMul ω x₀) + realBound v₀
  let Bw2 := realBound (realMul ω ω)
  let Mv := Bw2 * Bx
  have hBx_pos : 0 < Bx :=
    Nat.add_pos_left (realBound_pos x₀) _
  have hBv_pos : 0 < Bv :=
    Nat.add_pos_left (realBound_pos (realMul ω x₀)) _
  have hbx : ∀ t, a ≤ᵣ t → t ≤ᵣ b → realAbs (harmonicDisp x₀ v₀ ω hω t₀ t) ≤ᵣ realOfNat Bx := by
    intro t _ _
    have hc1 : realAbs (realMul x₀ (realCos (harmonicPhase ω t₀ t))) ≤ᵣ realOfNat (realBound x₀) :=
      realLe_trans (realLe_of_equiv (realAbs_mul _ _))
        (realLe_congr (realEquiv_refl _) (realMul_one _)
          (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _)
            (realAbs_le_realBound x₀) (realCos_abs_le_one _)))
    have hs1 : realAbs (realMul (realMul v₀ (realInvPos ω hω)) (realSin (harmonicPhase ω t₀ t))) ≤ᵣ
        realOfNat (realBound (realMul v₀ (realInvPos ω hω))) :=
      realLe_trans (realLe_of_equiv (realAbs_mul _ _))
        (realLe_congr (realEquiv_refl _) (realMul_one _)
          (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _)
            (realAbs_le_realBound _) (realSin_abs_le_one _)))
    exact realLe_congr (realEquiv_refl _) (_root_.AxiomaticCircuits.shared_500_cc_realOfNat_add _ _)
      (realLe_trans (realAbs_add_le _ _) (realAdd_le_add hc1 hs1))
  have hbv : ∀ t, a ≤ᵣ t → t ≤ᵣ b → realAbs (harmonicVel x₀ v₀ ω t₀ t) ≤ᵣ realOfNat Bv := by
    intro t _ _
    have hs1 : realAbs (realNeg (realMul (realMul ω x₀) (realSin (harmonicPhase ω t₀ t)))) ≤ᵣ
        realOfNat (realBound (realMul ω x₀)) :=
      cc_abs_neg_le_of_abs_le
        (realLe_trans (realLe_of_equiv (realAbs_mul _ _))
          (realLe_congr (realEquiv_refl _) (realMul_one _)
            (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _)
              (realAbs_le_realBound _) (realSin_abs_le_one _))))
    have hc1 : realAbs (realMul v₀ (realCos (harmonicPhase ω t₀ t))) ≤ᵣ realOfNat (realBound v₀) :=
      realLe_trans (realLe_of_equiv (realAbs_mul _ _))
        (realLe_congr (realEquiv_refl _) (realMul_one _)
          (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _)
            (realAbs_le_realBound v₀) (realCos_abs_le_one _)))
    exact realLe_congr (realEquiv_refl _) (_root_.AxiomaticCircuits.shared_500_cc_realOfNat_add _ _)
      (realLe_trans (realAbs_add_le _ _) (realAdd_le_add hs1 hc1))
  have hbacc : ∀ t, a ≤ᵣ t → t ≤ᵣ b → realAbs (harmonicAcc x₀ v₀ ω hω t₀ t) ≤ᵣ realOfNat Mv := by
    intro t hat htb
    exact cc_abs_neg_le_of_abs_le
      (realLe_congr (realEquiv_symm (realAbs_mul _ _)) (cc_realOfNat_mul Bw2 Bx)
        (cc_realMul_le_mul_of_nonneg (realAbs_nonneg _) (realAbs_nonneg _)
          (realAbs_le_realBound (realMul ω ω)) (hbx t hat htb)))
  -- Initial conditions at `t = t₀`
  have hp0 : harmonicPhase ω t₀ t₀ ≈ᵣ realZero :=
    realEquiv_trans (realMul_congr (realEquiv_refl ω) (realSub_self t₀)) (realMul_zero_right ω)
  have hinit_x : harmonicDisp x₀ v₀ ω hω t₀ t₀ ≈ᵣ x₀ :=
    realEquiv_trans
      (realAdd_congr
        (realEquiv_trans (realMul_congr (realEquiv_refl x₀)
          (realEquiv_trans (realCos_congr hp0) realCos_zero)) (realMul_one x₀))
        (realEquiv_trans (realMul_congr (realEquiv_refl _)
          (realEquiv_trans (realSin_congr hp0) realSin_zero)) (realMul_zero_right _)))
      (realAdd_zero x₀)
  have hinit_v : harmonicVel x₀ v₀ ω t₀ t₀ ≈ᵣ v₀ :=
    realEquiv_trans
      (realAdd_congr
        (realEquiv_trans
          (realNeg_congr (realEquiv_trans (realMul_congr (realEquiv_refl _)
            (realEquiv_trans (realSin_congr hp0) realSin_zero)) (realMul_zero_right _)))
          realNeg_zero)
        (realEquiv_trans (realMul_congr (realEquiv_refl v₀)
          (realEquiv_trans (realCos_congr hp0) realCos_zero)) (realMul_one v₀)))
      (realEquiv_trans (realAdd_comm realZero v₀) (realAdd_zero v₀))
  exact ⟨⟨_, _, Bx, Bv, Mv,
    { hBx := hBx_pos
      hBv := hBv_pos
      deriv_x := hd_disp
      deriv_v := hd_vel
      ode_law := fun t _ _ => realEquiv_refl (harmonicAcc x₀ v₀ ω hω t₀ t)
      bound_x := hbx
      bound_v := hbv
      bound_acc := hbacc }⟩,
    hinit_x, hinit_v⟩

/-- **Harmonic Oscillator Theorem 2 (Mechanical Energy Conservation via Constructive FTC)**:
    For ANY trajectory `(x, v, acc)` satisfying `IsHarmonicOscillatorOn` on `[a, b]`,
    `v(t)² + ω² x(t)² ≈ᵣ v(a)² + ω² x(a)²` for all `t ∈ [a, b]`. -/
theorem harmonicOscillator_energy_conservation
    {x v acc : CauchyReal → CauchyReal} {ω a b : CauchyReal}
    {ωx ωv : Nat → Nat} {Bx Bv Mv : Nat}
    (hODE : IsHarmonicOscillatorOn x v acc ω a b ωx ωv Bx Bv Mv)
    {t : CauchyReal} (hat : a ≤ᵣ t) (htb : t ≤ᵣ b) :
    harmonicEnergy2 ω x v t ≈ᵣ harmonicEnergy2 ω x v a := by
  obtain ⟨_, hdv2⟩ :=
    hasUniformDeriv_sq_of_bounded hODE.deriv_v hODE.bound_v hODE.bound_acc
  obtain ⟨_, hdx2⟩ :=
    hasUniformDeriv_sq_of_bounded hODE.deriv_x hODE.bound_x hODE.bound_v
  have hd_energy_raw :=
    hasUniformDeriv_add hdv2 (hasUniformDeriv_scale (realMul ω ω) hdx2)
  have hd_energy_zero : HasUniformDeriv
      (harmonicEnergy2 ω x v) (fun _ => realZero) a b _ :=
    hasUniformDeriv_congr
      (fun _ _ _ => realEquiv_refl _)
      (fun s has hsb => by
        have hlaw := hODE.ode_law s has hsb
        have h1 : realAdd (realMul (realAdd (v s) (v s)) (acc s))
                          (realMul (realMul ω ω) (realMul (realAdd (x s) (x s)) (v s))) ≈ᵣ
            realAdd (realMul (realAdd (v s) (v s)) (realNeg (realMul (realMul ω ω) (x s))))
                    (realMul (realMul ω ω) (realMul (realAdd (x s) (x s)) (v s))) :=
          realAdd_congr (realMul_congr (realEquiv_refl _) hlaw) (realEquiv_refl _)
        have h2 : realAdd (realMul (realAdd (v s) (v s)) (realNeg (realMul (realMul ω ω) (x s))))
                          (realMul (realMul ω ω) (realMul (realAdd (x s) (x s)) (v s))) ≈ᵣ
            realZero :=
          fun j => ⟨0, fun n _ => by
            change ratAbs ((((v s).seq n + (v s).seq n) * -((ω.seq n * ω.seq n) * (x s).seq n) +
              (ω.seq n * ω.seq n) * (((x s).seq n + (x s).seq n) * (v s).seq n)) - 0) ≤ invSucc j
            rw [cc_ring_energy_cancel, sub_zero, ratAbs_zero]
            exact invSucc_nonneg j⟩
        exact realEquiv_trans h1 h2)
      hd_energy_raw
  exact ftc_zero_deriv_eq_left hat
    (hasUniformDeriv_subinterval (realLe_refl a) htb hd_energy_zero)

/-- Linearity of `IsHarmonicOscillatorOn` under trajectory subtraction `(x₁ - x₂, v₁ - v₂, acc₁ - acc₂)`. -/
theorem harmonicOscillator_sub
    {x₁ v₁ acc₁ x₂ v₂ acc₂ : CauchyReal → CauchyReal} {ω a b : CauchyReal}
    {ωx₁ ωv₁ ωx₂ ωv₂ : Nat → Nat} {Bx₁ Bv₁ Mv₁ Bx₂ Bv₂ Mv₂ : Nat}
    (h₁ : IsHarmonicOscillatorOn x₁ v₁ acc₁ ω a b ωx₁ ωv₁ Bx₁ Bv₁ Mv₁)
    (h₂ : IsHarmonicOscillatorOn x₂ v₂ acc₂ ω a b ωx₂ ωv₂ Bx₂ Bv₂ Mv₂) :
    ∃ (ωxd ωvd : Nat → Nat),
      IsHarmonicOscillatorOn
        (fun t => realSub (x₁ t) (x₂ t))
        (fun t => realSub (v₁ t) (v₂ t))
        (fun t => realSub (acc₁ t) (acc₂ t))
        ω a b ωxd ωvd (Bx₁ + Bx₂) (Bv₁ + Bv₂) (Mv₁ + Mv₂) :=
  ⟨_, _,
    { hBx := Nat.add_pos_left h₁.hBx Bx₂
      hBv := Nat.add_pos_left h₁.hBv Bv₂
      deriv_x := hasUniformDeriv_sub h₁.deriv_x h₂.deriv_x
      deriv_v := hasUniformDeriv_sub h₁.deriv_v h₂.deriv_v
      ode_law := fun t hat htb =>
        realEquiv_trans
          (realSub_congr (h₁.ode_law t hat htb) (h₂.ode_law t hat htb))
          (fun j => ⟨0, fun n _ => by
            have heq : -((ω.seq n * ω.seq n) * (x₁ t).seq n) - -((ω.seq n * ω.seq n) * (x₂ t).seq n) =
                -((ω.seq n * ω.seq n) * ((x₁ t).seq n - (x₂ t).seq n)) := by
              rw [cc_mul_sub_expand, cc_ring_neg_sub, sub_eq_add_neg, neg_neg,
                  add_comm (-((ω.seq n * ω.seq n) * (x₁ t).seq n)), ← sub_eq_add_neg]
            change ratAbs ((-((ω.seq n * ω.seq n) * (x₁ t).seq n) - -((ω.seq n * ω.seq n) * (x₂ t).seq n)) -
              (-((ω.seq n * ω.seq n) * ((x₁ t).seq n - (x₂ t).seq n)))) ≤ invSucc j
            rw [heq, sub_self, ratAbs_zero]
            exact invSucc_nonneg j⟩)
      bound_x := fun t hat htb =>
        _root_.AxiomaticCircuits.shared_947_cc_abs_sub_bound (h₁.bound_x t hat htb) (h₂.bound_x t hat htb)
      bound_v := fun t hat htb =>
        _root_.AxiomaticCircuits.shared_947_cc_abs_sub_bound (h₁.bound_v t hat htb) (h₂.bound_v t hat htb)
      bound_acc := fun t hat htb =>
        _root_.AxiomaticCircuits.shared_947_cc_abs_sub_bound (h₁.bound_acc t hat htb) (h₂.bound_acc t hat htb) }⟩

/-- Zero-initial-state vanishing lemma via `harmonicOscillator_energy_conservation` + `realSq_nonneg`. -/
theorem harmonicOscillator_zero_of_zero_init
    {x v acc : CauchyReal → CauchyReal} {ω a b : CauchyReal}
    {ωx ωv : Nat → Nat} {Bx Bv Mv : Nat}
    (hω : RealPos ω)
    (hODE : IsHarmonicOscillatorOn x v acc ω a b ωx ωv Bx Bv Mv)
    (hx0 : x a ≈ᵣ realZero) (hv0 : v a ≈ᵣ realZero)
    {t : CauchyReal} (hat : a ≤ᵣ t) (htb : t ≤ᵣ b) :
    x t ≈ᵣ realZero ∧ v t ≈ᵣ realZero := by
  have hE_eq := harmonicOscillator_energy_conservation hODE hat htb
  have hE0 : harmonicEnergy2 ω x v a ≈ᵣ realZero :=
    realEquiv_trans
      (realAdd_congr
        (realEquiv_trans (realMul_congr hv0 hv0) (realMul_zero_right realZero))
        (realEquiv_trans
          (realMul_congr (realEquiv_refl _)
            (realEquiv_trans (realMul_congr hx0 hx0) (realMul_zero_right realZero)))
          (realMul_zero_right _)))
      (realAdd_zero realZero)
  have hEt_zero : harmonicEnergy2 ω x v t ≈ᵣ realZero := realEquiv_trans hE_eq hE0
  have hv_nn : realZero ≤ᵣ realMul (v t) (v t) := realSq_nonneg (v t)
  have hx_nn : realZero ≤ᵣ realMul (realMul ω ω) (realMul (x t) (x t)) :=
    realMul_nonneg (realSq_nonneg ω) (realSq_nonneg (x t))
  have hv2_zero := cc_add_nonneg_eq_zero_left hv_nn hx_nn hEt_zero
  have hx2_zero := cc_add_nonneg_eq_zero_right hv_nn hx_nn hEt_zero
  exact ⟨cc_pos_sq_mul_eq_zero_imp_zero hω hx2_zero, _root_.AxiomaticCircuits.realSq_eq_zero_imp hv2_zero⟩

/-- **Harmonic Oscillator Theorem 3 (Constructive IVP Uniqueness without Grönwall's Inequality)**:
    Any two solutions `(x₁, v₁)` and `(x₂, v₂)` of `x'' + ω² x ≈ᵣ 0` (`hω : RealPos ω`) on `[a, b]`
    with `x₁(a) ≈ᵣ x₂(a)` and `v₁(a) ≈ᵣ v₂(a)` satisfy `x₁(t) ≈ᵣ x₂(t)` and `v₁(t) ≈ᵣ v₂(t)`. -/
theorem harmonicOscillator_ivp_unique
    {x₁ v₁ acc₁ x₂ v₂ acc₂ : CauchyReal → CauchyReal} {ω a b : CauchyReal}
    {ωx₁ ωv₁ ωx₂ ωv₂ : Nat → Nat} {Bx₁ Bv₁ Mv₁ Bx₂ Bv₂ Mv₂ : Nat}
    (hω : RealPos ω)
    (h₁ : IsHarmonicOscillatorOn x₁ v₁ acc₁ ω a b ωx₁ ωv₁ Bx₁ Bv₁ Mv₁)
    (h₂ : IsHarmonicOscillatorOn x₂ v₂ acc₂ ω a b ωx₂ ωv₂ Bx₂ Bv₂ Mv₂)
    (hx_init : x₁ a ≈ᵣ x₂ a) (hv_init : v₁ a ≈ᵣ v₂ a)
    {t : CauchyReal} (hat : a ≤ᵣ t) (htb : t ≤ᵣ b) :
    x₁ t ≈ᵣ x₂ t ∧ v₁ t ≈ᵣ v₂ t := by
  obtain ⟨_, _, h_diff⟩ := harmonicOscillator_sub h₁ h₂
  have hdx0 : realSub (x₁ a) (x₂ a) ≈ᵣ realZero := _root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv hx_init
  have hdv0 : realSub (v₁ a) (v₂ a) ≈ᵣ realZero := _root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv hv_init
  obtain ⟨hxt0, hvt0⟩ := harmonicOscillator_zero_of_zero_init hω h_diff hdx0 hdv0 hat htb
  exact ⟨_root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv hxt0, _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv hvt0⟩

/-- **Harmonic Oscillator Theorem 4 (Every Solution Equals the Closed-Form Sinusoid)**:
    Every trajectory `(x, v, acc)` solving `IsHarmonicOscillatorOn` on `[a, b]` (`hω : RealPos ω`)
    is `≈ᵣ`-equivalent on `[a, b]` to `x(a) cos(ω(t - a)) + (v(a)/ω) sin(ω(t - a))`. -/
theorem harmonicOscillator_eq_closedForm
    {x v acc : CauchyReal → CauchyReal} {ω a b : CauchyReal}
    {ωx ωv : Nat → Nat} {Bx Bv Mv : Nat}
    (hω : RealPos ω)
    (hODE : IsHarmonicOscillatorOn x v acc ω a b ωx ωv Bx Bv Mv)
    {t : CauchyReal} (hat : a ≤ᵣ t) (htb : t ≤ᵣ b) :
    x t ≈ᵣ harmonicDisp (x a) (v a) ω hω a t ∧
    v t ≈ᵣ harmonicVel (x a) (v a) ω a t := by
  obtain ⟨⟨_, _, _, _, _, hClosed⟩, hx_init_c, hv_init_c⟩ :=
    harmonicOscillator_closedForm_solves_ode (x a) (v a) ω hω a a b
  exact harmonicOscillator_ivp_unique hω hODE hClosed
    (realEquiv_symm hx_init_c) (realEquiv_symm hv_init_c) hat htb

/-! ## Track 3 Fast Paths -/

/-- Single-integral fast path for `realLnPos` on `(0, 1]`: evaluates `-realLn (1/x)` with a
    single Riemann integral rather than two. -/
theorem realLnPos_le_one_eq_neg_realLn_inv {x : CauchyReal} (hx : RealPos x)
    (hx1 : x ≤ᵣ realOne) :
    realLnPos x hx ≈ᵣ
      realNeg (realLn (realInvPos x hx)
        (realLe_congr cc_realInvPos_one_eq_one (realEquiv_refl _)
          (cc_realInvPos_antitone hx ccRealPos_one hx1))) := by
  have hinv_ge1 : realOne ≤ᵣ realInvPos x hx :=
    realLe_congr cc_realInvPos_one_eq_one (realEquiv_refl _)
      (cc_realInvPos_antitone hx ccRealPos_one hx1)
  have h_inv_eq := realLnPos_eq_realLn_of_ge_one (realInvPos_pos x hx) hinv_ge1
  have h_rec := realLnPos_inv x hx
  have h_neg : realNeg (realLnPos (realInvPos x hx) (realInvPos_pos x hx)) ≈ᵣ
      realLnPos x hx :=
    realEquiv_trans (realNeg_congr h_rec) (fun k => ⟨0, fun n _ => by
      show ratAbs (-(-((realLnPos x hx).seq n)) - (realLnPos x hx).seq n) ≤ invSucc k
      rw [neg_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
  exact realEquiv_trans (realEquiv_symm h_neg) (realNeg_congr h_inv_eq)

/-!
## Section 8: Complete Integration Algebra, Chasles Additivity, FTC Part I & Automatic Derivative Continuity
-/

private theorem cc_le_of_forall_add_invSucc {a b : CauchyReal}
    (h : ∀ k : Nat, a ≤ᵣ realAdd b (realOfRat (invSucc k))) : a ≤ᵣ b := by
  intro k
  obtain ⟨N, hN⟩ := h (2 * k + 1) (2 * k + 1)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : a.seq n ≤ (b.seq n + invSucc (2 * k + 1)) + invSucc (2 * k + 1) := hN n hn
  rw [add_assoc, invSucc_add_invSucc_eq k] at h1
  exact h1

private theorem cc_four_diff_ident (A B C D : FieldLeanRat) :
    A - B = (C - D) + ((A - C) + (D - B)) := by
  rw [add_comm (A - C) (D - B), ← add_assoc (C - D) (D - B) (A - C),
      _root_.AxiomaticCircuits.shared_503_ct_telescope C D B, add_comm (C - B) (A - C), _root_.AxiomaticCircuits.shared_503_ct_telescope A C B]

private theorem cc_realSub_le_sub_left (c : CauchyReal) {a b : CauchyReal} (hab : a ≤ᵣ b) :
    realSub c b ≤ᵣ realSub c a :=
  realLe_congr (realSub_eq_add_neg c b) (realSub_eq_add_neg c a)
    (realAdd_le_add (realLe_refl c) (realLe_neg_iff.mp hab))


/-- Any `UniformlyContinuousOn` function on `[a, b]` is automatically Setoid-extensional on `[a, b]`. -/
theorem uniformlyContinuousOn_eval_congr {f : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ω : Nat → Nat} (hf : UniformlyContinuousOn f a b ω)
    {x y : CauchyReal} (hax : a ≤ᵣ x) (hxb : x ≤ᵣ b) (hay : a ≤ᵣ y) (hyb : y ≤ᵣ b)
    (hxy : x ≈ᵣ y) : f x ≈ᵣ f y := by
  apply _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv
  apply realEquiv_of_realAbs_le_zero
  apply cc_le_of_forall_add_invSucc
  intro k
  have hsub0 : realAbs (realSub x y) ≈ᵣ realZero :=
    realEquiv_trans (realAbs_congr (_root_.AxiomaticCircuits.shared_274_cc_sub_eq_zero_of_equiv hxy)) realAbs_zero
  have hmod : realAbs (realSub x y) ≤ᵣ realOfRat (invSucc (ω k)) :=
    realLe_trans (realLe_of_equiv hsub0) (realOfRat_invSucc_nonneg (ω k))
  have hk := hf k y x hay hyb hax hxb hmod
  exact realLe_congr (realEquiv_refl _) (realEquiv_symm (realZero_add _)) hk

/-- Computable natural-number uniform magnitude bound on `[a, b]` for any `UniformlyContinuousOn` function. -/
def ucBound (f : CauchyReal → CauchyReal) (a b : CauchyReal) (ω : Nat → Nat) : Nat :=
  realBound (f a) + (integralModulus a b ω 0 + 1)

theorem ucBound_pos (f : CauchyReal → CauchyReal) (a b : CauchyReal) (ω : Nat → Nat) :
    0 < ucBound f a b ω :=
  Nat.add_pos_right (realBound (f a)) (Nat.succ_pos _)

/-- **Constructive Compact Boundedness**: every `UniformlyContinuousOn` function on `[a, b]`
    is uniformly bounded on `[a, b]` by `realOfNat (ucBound f a b ω)`. -/
theorem uniformlyContinuousOn_bounded {f : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ω : Nat → Nat} (hf : UniformlyContinuousOn f a b ω)
    {x : CauchyReal} (hax : a ≤ᵣ x) (hxb : x ≤ᵣ b) :
    realAbs (f x) ≤ᵣ realOfNat (ucBound f a b ω) := by
  let N := integralModulus a b ω 0
  have hstep_le : stepSize a x N ≤ᵣ realOfRat (invSucc (ω 0)) := by
    have hsub_le : realSub x a ≤ᵣ realSub b a := by
      intro k
      obtain ⟨M, hM⟩ := hxb k
      refine ⟨M, fun n hn => ?_⟩
      have h1 := cc_add_le_add_right (hM n hn) (-(a.seq n))
      change x.seq n + -(a.seq n) ≤ (b.seq n + invSucc k) + -(a.seq n) at h1
      rw [← sub_eq_add_neg (x.seq n), add_comm (b.seq n) (invSucc k), add_assoc,
          ← sub_eq_add_neg (b.seq n), add_comm (invSucc k)] at h1
      exact h1
    exact realLe_trans
      (realMul_le_mul_of_nonneg_right (realOfRat_invSucc_nonneg N) hsub_le)
      (stepSize_le_of_ge_integralModulus (Nat.le_refl N))
  have hterm : ∀ i, i < N + 1 →
      realAbs (realSub (f (gridPoint a x N (i + 1))) (f (gridPoint a x N i))) ≤ᵣ realOne := by
    intro i hi
    have hi0 := gridPoint_in_interval hax N i (Nat.le_of_lt hi)
    have hi1 := gridPoint_in_interval hax N (i + 1) (Nat.succ_le_of_lt hi)
    have hdx_abs : realAbs (realSub (gridPoint a x N (i + 1)) (gridPoint a x N i)) ≈ᵣ
        stepSize a x N :=
      realEquiv_trans (realAbs_congr (gridPoint_diff a x N i))
        (realAbs_of_nonneg (stepSize_nonneg hax N))
    have hmod : realAbs (realSub (gridPoint a x N (i + 1)) (gridPoint a x N i)) ≤ᵣ
        realOfRat (invSucc (ω 0)) :=
      realLe_congr (realEquiv_symm hdx_abs) (realEquiv_refl _) hstep_le
    have h0 := hf 0 (gridPoint a x N i) (gridPoint a x N (i + 1))
      hi0.1 (realLe_trans hi0.2 hxb) hi1.1 (realLe_trans hi1.2 hxb) hmod
    exact realLe_trans h0 (realOfRat_invSucc_le_one 0)
  have hsum_le := realSum_abs_le_const (N + 1) hterm
  have hfx_end : f (gridPoint a x N (N + 1)) ≈ᵣ f x :=
    uniformlyContinuousOn_eval_congr hf
      (gridPoint_in_interval hax N (N + 1) (Nat.le_refl _)).1
      (realLe_trans (gridPoint_in_interval hax N (N + 1) (Nat.le_refl _)).2 hxb)
      hax hxb (gridPoint_end a x N)
  have hfa_zero : f (gridPoint a x N 0) ≈ᵣ f a :=
    uniformlyContinuousOn_eval_congr hf
      (gridPoint_in_interval hax N 0 (Nat.zero_le _)).1
      (realLe_trans (gridPoint_in_interval hax N 0 (Nat.zero_le _)).2 hxb)
      (realLe_refl a) (realLe_trans hax hxb) (gridPoint_zero a x N)
  have htele : realSum (fun i => realSub (f (gridPoint a x N (i + 1))) (f (gridPoint a x N i))) (N + 1) ≈ᵣ
      realSub (f x) (f a) :=
    realEquiv_trans (realSum_telescope (fun i => f (gridPoint a x N i)) (N + 1))
      (realSub_congr hfx_end hfa_zero)
  have hdiff_bd : realAbs (realSub (f x) (f a)) ≤ᵣ realOfNat (N + 1) :=
    realLe_congr (realAbs_congr htele) (realMul_one (realOfNat (N + 1))) hsum_le
  have hfx_decomp : f x ≈ᵣ realAdd (f a) (realSub (f x) (f a)) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      change (f x).seq n = (f a).seq n + ((f x).seq n - (f a).seq n)
      rw [add_comm ((f a).seq n), sub_add_cancel]
  have htri : realAbs (f x) ≤ᵣ realAdd (realAbs (f a)) (realAbs (realSub (f x) (f a))) :=
    realLe_trans (realLe_of_equiv (realAbs_congr hfx_decomp)) (realAbs_add_le _ _)
  exact realLe_congr (realEquiv_refl _) (_root_.AxiomaticCircuits.shared_500_cc_realOfNat_add (realBound (f a)) (N + 1))
    (realLe_trans htri (realAdd_le_add (realAbs_le_realBound (f a)) hdiff_bd))

theorem uniformlyContinuousOn_add {f g : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ωf ωg : Nat → Nat}
    (hf : UniformlyContinuousOn f a b ωf) (hg : UniformlyContinuousOn g a b ωg) :
    UniformlyContinuousOn (fun x => realAdd (f x) (g x)) a b
      (fun k => natMax (ωf (2 * k + 1)) (ωg (2 * k + 1))) := by
  intro k x y hax hxb hay hyb hxy
  have hf1 := hf (2 * k + 1) x y hax hxb hay hyb
    (realLe_trans hxy (realOfRat_invSucc_le (le_natMax_left _ _)))
  have hg1 := hg (2 * k + 1) x y hax hxb hay hyb
    (realLe_trans hxy (realOfRat_invSucc_le (le_natMax_right _ _)))
  have hre : realSub (realAdd (f y) (g y)) (realAdd (f x) (g x)) ≈ᵣ
      realAdd (realSub (f y) (f x)) (realSub (g y) (g x)) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      change ((f y).seq n + (g y).seq n) - ((f x).seq n + (g x).seq n) =
             ((f y).seq n - (f x).seq n) + ((g y).seq n - (g x).seq n)
      rw [sub_eq_add_neg ((f y).seq n + (g y).seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev,
          add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
  exact realLe_congr (realEquiv_refl _) (realOfRat_invSucc_half_add k)
    (realLe_trans (realLe_of_equiv (realAbs_congr hre))
      (realLe_trans (realAbs_add_le _ _) (realAdd_le_add hf1 hg1)))

theorem uniformlyContinuousOn_neg {f : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ωf : Nat → Nat} (hf : UniformlyContinuousOn f a b ωf) :
    UniformlyContinuousOn (fun x => realNeg (f x)) a b ωf := by
  intro k x y hax hxb hay hyb hxy
  have hre : realSub (realNeg (f y)) (realNeg (f x)) ≈ᵣ realNeg (realSub (f y) (f x)) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      change -(f y).seq n - -(f x).seq n = -((f y).seq n - (f x).seq n)
      rw [sub_eq_add_neg (-(f y).seq n), sub_eq_add_neg ((f y).seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev]
  exact realLe_congr
    (realEquiv_symm (realEquiv_trans (realAbs_congr hre) (realAbs_neg _)))
    (realEquiv_refl _)
    (hf k x y hax hxb hay hyb hxy)

theorem uniformlyContinuousOn_sub {f g : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ωf ωg : Nat → Nat}
    (hf : UniformlyContinuousOn f a b ωf) (hg : UniformlyContinuousOn g a b ωg) :
    UniformlyContinuousOn (fun x => realSub (f x) (g x)) a b
      (fun k => natMax (ωf (2 * k + 1)) (ωg (2 * k + 1))) :=
  uniformlyContinuousOn_add hf (uniformlyContinuousOn_neg hg)

/-- **Additivity of the Constructive Riemann Integral**: `∫_a^b (f + g) ≈ᵣ ∫_a^b f + ∫_a^b g`. -/
theorem constructiveIntegral_add {f g : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ωf ωg ωfg : Nat → Nat} (hab : a ≤ᵣ b)
    (hf : UniformlyContinuousOn f a b ωf)
    (hg : UniformlyContinuousOn g a b ωg)
    (hfg : UniformlyContinuousOn (fun x => realAdd (f x) (g x)) a b ωfg) :
    constructiveIntegral (fun x => realAdd (f x) (g x)) a b hab hfg ≈ᵣ
      realAdd (constructiveIntegral f a b hab hf) (constructiveIntegral g a b hab hg) := by
  refine realEquiv_of_tendsto (s := riemannSum (fun x => realAdd (f x) (g x)) a b)
    (fun k => ⟨_, fun N hN => constructiveIntegral_tendsto hab hfg k N hN⟩)
    (fun k => ?_)
  let k2 := 2 * k + 1
  let Nf := natMax (integralModulus a b ωf (realBound (realSub b a) * (2 * (4 * k2 + 3) + 2) - 1)) (4 * k2 + 3)
  let Ng := natMax (integralModulus a b ωg (realBound (realSub b a) * (2 * (4 * k2 + 3) + 2) - 1)) (4 * k2 + 3)
  refine ⟨natMax Nf Ng, fun N hN => ?_⟩
  have htf := constructiveIntegral_tendsto hab hf k2 N (Nat.le_trans (le_natMax_left _ _) hN)
  have htg := constructiveIntegral_tendsto hab hg k2 N (Nat.le_trans (le_natMax_right _ _) hN)
  have hsplit :
      realSub (riemannSum (fun x => realAdd (f x) (g x)) a b N)
        (realAdd (constructiveIntegral f a b hab hf) (constructiveIntegral g a b hab hg)) ≈ᵣ
      realAdd
        (realSub (riemannSum f a b N) (constructiveIntegral f a b hab hf))
        (realSub (riemannSum g a b N) (constructiveIntegral g a b hab hg)) :=
    realEquiv_trans
      (realSub_congr (riemannSum_add f g a b N) (realEquiv_refl _))
      (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
        let rf := (riemannSum f a b N).seq n
        let rg := (riemannSum g a b N).seq n
        let If := (constructiveIntegral f a b hab hf).seq n
        let Ig := (constructiveIntegral g a b hab hg).seq n
        change (rf + rg) - (If + Ig) = (rf - If) + (rg - Ig)
        rw [sub_eq_add_neg (rf + rg), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, add_add_add_comm,
            ← sub_eq_add_neg, ← sub_eq_add_neg])
  exact realLe_congr (realEquiv_refl _) (realOfRat_invSucc_half_add k)
    (realLe_trans (realLe_of_equiv (realAbs_congr hsplit))
      (realLe_trans (realAbs_add_le _ _) (realAdd_le_add htf htg)))

/-- **Subtractivity of the Constructive Riemann Integral**: `∫_a^b (f - g) ≈ᵣ ∫_a^b f - ∫_a^b g`. -/
theorem constructiveIntegral_sub {f g : CauchyReal → CauchyReal} {a b : CauchyReal}
    {ωf ωg ωfg : Nat → Nat} (hab : a ≤ᵣ b)
    (hf : UniformlyContinuousOn f a b ωf)
    (hg : UniformlyContinuousOn g a b ωg)
    (hfg : UniformlyContinuousOn (fun x => realSub (f x) (g x)) a b ωfg) :
    constructiveIntegral (fun x => realSub (f x) (g x)) a b hab hfg ≈ᵣ
      realSub (constructiveIntegral f a b hab hf) (constructiveIntegral g a b hab hg) := by
  have hneg_int :
      constructiveIntegral (fun x => realNeg (g x)) a b hab (uniformlyContinuousOn_neg hg) ≈ᵣ
        realNeg (constructiveIntegral g a b hab hg) := by
    have huc_sc : UniformlyContinuousOn (fun x => realMul (realNeg realOne) (g x)) a b ωg :=
      uniformlyContinuousOn_congr
        (fun x _ _ => realEquiv_symm (realEquiv_trans (realMul_neg_left realOne (g x))
          (realNeg_congr (realOne_mul (g x)))))
        (uniformlyContinuousOn_neg hg)
    have h1 := constructiveIntegral_scale (realNeg realOne) hab hg huc_sc
    have h2 := constructiveIntegral_congr hab (uniformlyContinuousOn_neg hg) huc_sc
      (fun x _ _ => realEquiv_symm (realEquiv_trans (realMul_neg_left realOne (g x))
        (realNeg_congr (realOne_mul (g x)))))
    exact realEquiv_trans h2
      (realEquiv_trans h1
        (realEquiv_trans (realMul_neg_left realOne _) (realNeg_congr (realOne_mul _))))
  have hadd := constructiveIntegral_add hab hf (uniformlyContinuousOn_neg hg) hfg
  exact realEquiv_trans hadd (realAdd_congr (realEquiv_refl _) hneg_int)

/-- **Magnitude Bound for `constructiveIntegral`**: `|∫_a^b f| ≤ᵣ M * (b - a)` whenever `|f| ≤ᵣ M` on `[a, b]`. -/
theorem constructiveIntegral_abs_le {f : CauchyReal → CauchyReal} {a b M : CauchyReal}
    {ωf : Nat → Nat} (hab : a ≤ᵣ b)
    (hf : UniformlyContinuousOn f a b ωf)
    (hM : ∀ x, a ≤ᵣ x → x ≤ᵣ b → realAbs (f x) ≤ᵣ M) :
    realAbs (constructiveIntegral f a b hab hf) ≤ᵣ realMul M (realSub b a) := by
  have hupper : constructiveIntegral f a b hab hf ≤ᵣ realMul M (realSub b a) :=
    realLe_congr (realEquiv_refl _) (constructiveIntegral_const M a b hab)
      (constructiveIntegral_mono hab hf (const_uniformlyContinuousOn M a b)
        (fun x hax hxb => realLe_trans
          (by intro k; refine ⟨0, fun n _ => ?_⟩
              exact _root_.AxiomaticCircuits.m178_rat_le_trans (le_ratAbs_self ((f x).seq n)) (by
                have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (ratAbs ((f x).seq n))
                rwa [add_zero] at hp))
          (hM x hax hxb)))
  have hneg_upper : realNeg (constructiveIntegral f a b hab hf) ≤ᵣ realMul M (realSub b a) := by
    have hneg_int :
        realNeg (constructiveIntegral f a b hab hf) ≈ᵣ
          constructiveIntegral (fun x => realNeg (f x)) a b hab (uniformlyContinuousOn_neg hf) := by
      have hsub0 := constructiveIntegral_sub hab (const_uniformlyContinuousOn realZero a b) hf
        (uniformlyContinuousOn_sub (const_uniformlyContinuousOn realZero a b) hf)
      have hcongr := constructiveIntegral_congr hab (uniformlyContinuousOn_neg hf)
        (uniformlyContinuousOn_sub (const_uniformlyContinuousOn realZero a b) hf)
        (fun x _ _ => realEquiv_symm (realZero_sub (f x)))
      have h0 : constructiveIntegral (fun _ => realZero) a b hab
          (const_uniformlyContinuousOn realZero a b) ≈ᵣ realZero :=
        realEquiv_trans (constructiveIntegral_const realZero a b hab) (realMul_zero_left _)
      exact realEquiv_trans
        (realEquiv_symm (realZero_sub _))
        (realEquiv_trans (realSub_congr (realEquiv_symm h0) (realEquiv_refl _))
          (realEquiv_trans (realEquiv_symm hsub0) (realEquiv_symm hcongr)))
    have hmono := constructiveIntegral_mono hab (uniformlyContinuousOn_neg hf)
      (const_uniformlyContinuousOn M a b)
      (fun x hax hxb => realLe_trans
        (by intro k; refine ⟨0, fun n _ => ?_⟩
            exact _root_.AxiomaticCircuits.m178_rat_le_trans (le_ratAbs_self (-(f x).seq n)) (by
              rw [ratAbs_neg]
              have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (ratAbs ((f x).seq n))
              rwa [add_zero] at hp))
        (hM x hax hxb))
    exact realLe_congr (realEquiv_symm hneg_int) (constructiveIntegral_const M a b hab) hmono
  intro k
  obtain ⟨N1, hN1⟩ := hupper k
  obtain ⟨N2, hN2⟩ := hneg_upper k
  refine ⟨natMax N1 N2, fun n hn => ?_⟩
  have s1 := hN1 n (Nat.le_trans (le_natMax_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (le_natMax_right _ _) hn)
  apply ratAbs_le_iff.mpr
  refine ⟨?_, s1⟩
  have hs2 := cc_neg_le_neg_rat s2
  change -((M.seq n * (b.seq n - a.seq n)) + invSucc k) ≤
    -(-(constructiveIntegral f a b hab hf).seq n) at hs2
  rwa [neg_neg] at hs2

/-- **Full Setoid Congruence of `constructiveIntegral`** in both integration limits and integrand:
    `a₁ ≈ᵣ a₂ → b₁ ≈ᵣ b₂ → f ≈ᵣ g → ∫_{a₁}^{b₁} f ≈ᵣ ∫_{a₂}^{b₂} g`. -/
theorem constructiveIntegral_endpoints_congr
    {f g : CauchyReal → CauchyReal} {a₁ b₁ a₂ b₂ : CauchyReal}
    {ω₁ ω₂ : Nat → Nat}
    (hab₁ : a₁ ≤ᵣ b₁) (hab₂ : a₂ ≤ᵣ b₂)
    (hf₁ : UniformlyContinuousOn f a₁ b₁ ω₁)
    (hg₂ : UniformlyContinuousOn g a₂ b₂ ω₂)
    (ha : a₁ ≈ᵣ a₂) (hb : b₁ ≈ᵣ b₂)
    (hfg : ∀ x₁ x₂, a₁ ≤ᵣ x₁ → x₁ ≤ᵣ b₁ → a₂ ≤ᵣ x₂ → x₂ ≤ᵣ b₂ → x₁ ≈ᵣ x₂ → f x₁ ≈ᵣ g x₂) :
    constructiveIntegral f a₁ b₁ hab₁ hf₁ ≈ᵣ constructiveIntegral g a₂ b₂ hab₂ hg₂ :=
  realEquiv_of_tendsto (s := riemannSum f a₁ b₁)
    (fun k => ⟨_, fun N hN => constructiveIntegral_tendsto hab₁ hf₁ k N hN⟩)
    (fun k => ⟨_, fun N hN => by
      have hstep : stepSize a₁ b₁ N ≈ᵣ stepSize a₂ b₂ N :=
        realMul_congr (realSub_congr hb ha) (realEquiv_refl _)
      have hpt : ∀ i, i < N + 1 →
          f (gridPoint a₁ b₁ N i) ≈ᵣ g (gridPoint a₂ b₂ N i) :=
        fun i hi =>
          hfg (gridPoint a₁ b₁ N i) (gridPoint a₂ b₂ N i)
            (gridPoint_in_interval hab₁ N i (Nat.le_of_lt hi)).1
            (gridPoint_in_interval hab₁ N i (Nat.le_of_lt hi)).2
            (gridPoint_in_interval hab₂ N i (Nat.le_of_lt hi)).1
            (gridPoint_in_interval hab₂ N i (Nat.le_of_lt hi)).2
            (realAdd_congr ha (realMul_congr (realEquiv_refl _) hstep))
      have hrsum : riemannSum f a₁ b₁ N ≈ᵣ riemannSum g a₂ b₂ N :=
        realMul_congr (cc_realSum_congr_lt (N + 1) hpt) hstep
      exact realLe_congr
        (realEquiv_symm (realAbs_congr (realSub_congr hrsum (realEquiv_refl _))))
        (realEquiv_refl _)
        (constructiveIntegral_tendsto hab₂ hg₂ k N hN)⟩)

private theorem cc_gridPoint_endpoint_diff_le (u₁ v₁ u₂ v₂ : CauchyReal)
    (N i : Nat) (hi : i ≤ N + 1) :
    realAbs (realSub (gridPoint u₁ v₁ N i) (gridPoint u₂ v₂ N i)) ≤ᵣ
      realAdd (realAbs (realSub u₁ u₂)) (realAbs (realSub v₁ v₂)) := by
  intro k
  refine ⟨0, fun n _ => ?_⟩
  let du := u₁.seq n - u₂.seq n
  let dv := v₁.seq n - v₂.seq n
  let qN1 := ratNatCast (N + 1)
  let qi := ratNatCast i
  let qrem := ratNatCast (N + 1 - i)
  have hN1_pos : (0 : FieldLeanRat) < qN1 := ratNatCast_pos N
  have hinv_nn : (0 : FieldLeanRat) ≤ invSucc N := invSucc_nonneg N
  have hqi_nn : (0 : FieldLeanRat) ≤ qi := ratNatCast_nonneg i
  have hqrem_nn : (0 : FieldLeanRat) ≤ qrem := ratNatCast_nonneg (N + 1 - i)
  have hsum_nat : (N + 1 - i) + i = N + 1 := _root_.AxiomaticCircuits.nat_sub_add_cancel hi
  have hpart_unity : qrem * invSucc N + qi * invSucc N = 1 := by
    rw [← add_mul, ← ratNatCast_add, hsum_nat, invSucc_eq_inv]
    exact mul_inv_cancel (ne_of_gt hN1_pos)
  have hident :
      (u₁.seq n + qi * ((v₁.seq n - u₁.seq n) * invSucc N)) -
      (u₂.seq n + qi * ((v₂.seq n - u₂.seq n) * invSucc N)) =
      (qrem * invSucc N) * du + (qi * invSucc N) * dv := by
    have h1 : (u₁.seq n + qi * ((v₁.seq n - u₁.seq n) * invSucc N)) -
        (u₂.seq n + qi * ((v₂.seq n - u₂.seq n) * invSucc N)) =
        du + (qi * invSucc N) * (dv - du) := by
      calc (u₁.seq n + qi * ((v₁.seq n - u₁.seq n) * invSucc N)) -
            (u₂.seq n + qi * ((v₂.seq n - u₂.seq n) * invSucc N))
        _ = (u₁.seq n - u₂.seq n) +
            (qi * ((v₁.seq n - u₁.seq n) * invSucc N) - qi * ((v₂.seq n - u₂.seq n) * invSucc N)) := by
            rw [sub_eq_add_neg (u₁.seq n + _), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, add_add_add_comm,
                ← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = du + qi * (((v₁.seq n - u₁.seq n) - (v₂.seq n - u₂.seq n)) * invSucc N) := by
            rw [← cc_mul_sub_expand qi, ← cc_sub_mul_expand]
        _ = du + (qi * invSucc N) * (dv - du) := by
            have hdv_du : (v₁.seq n - u₁.seq n) - (v₂.seq n - u₂.seq n) = dv - du := by
              rw [sub_eq_add_neg (v₁.seq n - u₁.seq n), sub_eq_add_neg (v₁.seq n),
                  sub_eq_add_neg (v₂.seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg,
                  add_add_add_comm (v₁.seq n) (-(u₁.seq n)) (-(v₂.seq n)) (u₂.seq n),
                  ← sub_eq_add_neg (v₁.seq n), add_comm (-(u₁.seq n)) (u₂.seq n),
                  ← sub_eq_add_neg (u₂.seq n), sub_eq_add_neg dv du]
              have hneg_du : u₂.seq n - u₁.seq n = -du := by
                change u₂.seq n - u₁.seq n = -(u₁.seq n - u₂.seq n)
                rw [sub_eq_add_neg (u₁.seq n) (u₂.seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg,
                    add_comm, ← sub_eq_add_neg]
              rw [hneg_du]
            rw [hdv_du, mul_comm (dv - du) (invSucc N), ← mul_assoc]
    have hdu_split : du = (qrem * invSucc N + qi * invSucc N) * du := by
      rw [hpart_unity, one_mul]
    calc (u₁.seq n + qi * ((v₁.seq n - u₁.seq n) * invSucc N)) -
          (u₂.seq n + qi * ((v₂.seq n - u₂.seq n) * invSucc N))
      _ = du + (qi * invSucc N) * (dv - du) := h1
      _ = (qrem * invSucc N + qi * invSucc N) * du + (qi * invSucc N) * (dv - du) :=
          congrArg (fun t => t + (qi * invSucc N) * (dv - du)) hdu_split
      _ = (qrem * invSucc N) * du + (qi * invSucc N) * dv := by
          rw [add_mul, cc_mul_sub_expand (qi * invSucc N) dv du,
              add_assoc ((qrem * invSucc N) * du), sub_eq_add_neg ((qi * invSucc N) * dv),
              ← add_assoc ((qi * invSucc N) * du), add_comm ((qi * invSucc N) * du) ((qi * invSucc N) * dv),
              add_assoc ((qi * invSucc N) * dv), add_neg_cancel, add_zero]
  change ratAbs (((u₁.seq n + qi * ((v₁.seq n - u₁.seq n) * invSucc N)) -
    (u₂.seq n + qi * ((v₂.seq n - u₂.seq n) * invSucc N)))) ≤
    (ratAbs du + ratAbs dv) + invSucc k
  rw [hident]
  have hw1_nn : (0 : FieldLeanRat) ≤ qrem * invSucc N := _root_.AxiomaticCircuits.m178_rat_mul_nonneg hqrem_nn hinv_nn
  have hw2_nn : (0 : FieldLeanRat) ≤ qi * invSucc N := _root_.AxiomaticCircuits.m178_rat_mul_nonneg hqi_nn hinv_nn
  have hw1_le1 : qrem * invSucc N ≤ 1 := by
    have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left hw2_nn (qrem * invSucc N)
    rw [add_zero, hpart_unity] at hp; exact hp
  have hw2_le1 : qi * invSucc N ≤ 1 := by
    have hp := cc_add_le_add_right hw1_nn (qi * invSucc N)
    rw [zero_add, hpart_unity] at hp; exact hp
  have htri := ratAbs_add_le ((qrem * invSucc N) * du) ((qi * invSucc N) * dv)
  rw [ratAbs_mul (qrem * invSucc N) du, ratAbs_mul (qi * invSucc N) dv,
      ratAbs_of_nonneg hw1_nn, ratAbs_of_nonneg hw2_nn] at htri
  have hb1 : (qrem * invSucc N) * ratAbs du ≤ ratAbs du := by
    have hm := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right hw1_le1 (ratAbs_nonneg du)
    rwa [one_mul] at hm
  have hb2 : (qi * invSucc N) * ratAbs dv ≤ ratAbs dv := by
    have hm := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right hw2_le1 (ratAbs_nonneg dv)
    rwa [one_mul] at hm
  have hsum := _root_.AxiomaticCircuits.m178_rat_le_trans htri (_root_.AxiomaticCircuits.m178_rat_add_le_add hb1 hb2)
  have hpad := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg k) (ratAbs du + ratAbs dv)
  rw [add_zero] at hpad
  exact _root_.AxiomaticCircuits.m178_rat_le_trans hsum hpad

/-- **Lipschitz Endpoint Perturbation Bound for `constructiveIntegral`** on subintervals of `[a, c]`. -/
theorem constructiveIntegral_endpoints_perturbation
    {f : CauchyReal → CauchyReal} {a c u₁ v₁ u₂ v₂ : CauchyReal}
    {ω : Nat → Nat}
    (hf : UniformlyContinuousOn f a c ω)
    (hau₁ : a ≤ᵣ u₁) (hu₁v₁ : u₁ ≤ᵣ v₁) (hv₁c : v₁ ≤ᵣ c)
    (hau₂ : a ≤ᵣ u₂) (hu₂v₂ : u₂ ≤ᵣ v₂) (hv₂c : v₂ ≤ᵣ c)
    (m : Nat)
    (hclose : realAdd (realAbs (realSub u₁ u₂)) (realAbs (realSub v₁ v₂)) ≤ᵣ
      realOfRat (invSucc (ω m))) :
    realAbs (realSub
      (constructiveIntegral f u₁ v₁ hu₁v₁ (uniformlyContinuousOn_subinterval hau₁ hv₁c hf))
      (constructiveIntegral f u₂ v₂ hu₂v₂ (uniformlyContinuousOn_subinterval hau₂ hv₂c hf))) ≤ᵣ
    realAdd
      (realMul (realOfRat (invSucc m)) (realSub v₁ u₁))
      (realMul (realOfNat (ucBound f a c ω))
        (realAdd (realAbs (realSub u₁ u₂)) (realAbs (realSub v₁ v₂)))) := by
  let hf₁ := uniformlyContinuousOn_subinterval hau₁ hv₁c hf
  let hf₂ := uniformlyContinuousOn_subinterval hau₂ hv₂c hf
  let Bf := ucBound f a c ω
  let dEnd := realAdd (realAbs (realSub u₁ u₂)) (realAbs (realSub v₁ v₂))
  let rhs := realAdd (realMul (realOfRat (invSucc m)) (realSub v₁ u₁))
    (realMul (realOfNat Bf) dEnd)
  apply cc_le_of_forall_add_invSucc
  intro k
  let k2 := 2 * k + 1
  let N1 := natMax (integralModulus u₁ v₁ ω (realBound (realSub v₁ u₁) * (2 * (4 * k2 + 3) + 2) - 1)) (4 * k2 + 3)
  let N2 := natMax (integralModulus u₂ v₂ ω (realBound (realSub v₂ u₂) * (2 * (4 * k2 + 3) + 2) - 1)) (4 * k2 + 3)
  let N := natMax N1 N2
  have ht1 := constructiveIntegral_tendsto hu₁v₁ hf₁ k2 N (le_natMax_left _ _)
  have ht2 := constructiveIntegral_tendsto hu₂v₂ hf₂ k2 N (le_natMax_right _ _)
  have hr_diff :
      realAbs (realSub (riemannSum f u₁ v₁ N) (riemannSum f u₂ v₂ N)) ≤ᵣ rhs := by
    have hsplit :
        realSub (riemannSum f u₁ v₁ N) (riemannSum f u₂ v₂ N) ≈ᵣ
        realAdd
          (realMul (realSum (fun i => realSub (f (gridPoint u₁ v₁ N i)) (f (gridPoint u₂ v₂ N i))) (N + 1))
            (stepSize u₁ v₁ N))
          (realMul (realSum (fun i => f (gridPoint u₂ v₂ N i)) (N + 1))
            (realSub (stepSize u₁ v₁ N) (stepSize u₂ v₂ N))) := by
      unfold riemannSum
      refine realEquiv_trans ?_
        (realAdd_congr
          (realMul_congr (realEquiv_symm (realSum_sub _ _ (N + 1))) (realEquiv_refl _))
          (realEquiv_refl _))
      exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
        let S1 := (realSum (fun i => f (gridPoint u₁ v₁ N i)) (N + 1)).seq n
        let S2 := (realSum (fun i => f (gridPoint u₂ v₂ N i)) (N + 1)).seq n
        let h1 := (stepSize u₁ v₁ N).seq n
        let h2 := (stepSize u₂ v₂ N).seq n
        change S1 * h1 - S2 * h2 = (S1 - S2) * h1 + S2 * (h1 - h2)
        rw [cc_sub_mul_expand, cc_mul_sub_expand, _root_.AxiomaticCircuits.shared_503_ct_telescope]
    have hpt_diff : ∀ i, i < N + 1 →
        realAbs (realSub (f (gridPoint u₁ v₁ N i)) (f (gridPoint u₂ v₂ N i))) ≤ᵣ
          realOfRat (invSucc m) := by
      intro i hi
      have hi1 := gridPoint_in_interval hu₁v₁ N i (Nat.le_of_lt hi)
      have hi2 := gridPoint_in_interval hu₂v₂ N i (Nat.le_of_lt hi)
      have hgp_le := realLe_trans
        (realLe_of_equiv (realAbs_sub_comm _ _))
        (realLe_trans (cc_gridPoint_endpoint_diff_le u₁ v₁ u₂ v₂ N i (Nat.le_of_lt hi)) hclose)
      exact realLe_congr (realAbs_sub_comm _ _) (realEquiv_refl _)
        (hf m (gridPoint u₁ v₁ N i) (gridPoint u₂ v₂ N i)
          (realLe_trans hau₁ hi1.1) (realLe_trans hi1.2 hv₁c)
          (realLe_trans hau₂ hi2.1) (realLe_trans hi2.2 hv₂c) hgp_le)
    have hpt_bd : ∀ i, i < N + 1 →
        realAbs (f (gridPoint u₂ v₂ N i)) ≤ᵣ realOfNat Bf := by
      intro i hi
      have hi2 := gridPoint_in_interval hu₂v₂ N i (Nat.le_of_lt hi)
      exact uniformlyContinuousOn_bounded hf (realLe_trans hau₂ hi2.1) (realLe_trans hi2.2 hv₂c)
    have hterm1 :
        realAbs (realMul (realSum (fun i => realSub (f (gridPoint u₁ v₁ N i)) (f (gridPoint u₂ v₂ N i))) (N + 1))
          (stepSize u₁ v₁ N)) ≤ᵣ
        realMul (realOfRat (invSucc m)) (realSub v₁ u₁) := by
      have hs := realSum_abs_le_const (N + 1) hpt_diff
      have hstep_abs := realAbs_of_nonneg (stepSize_nonneg hu₁v₁ N)
      have hm1 := realLe_trans
        (realLe_of_equiv (realEquiv_trans (realAbs_mul _ _) (realMul_congr (realEquiv_refl _) hstep_abs)))
        (realMul_le_mul_of_nonneg_right (stepSize_nonneg hu₁v₁ N) hs)
      have hcollapse : realMul (realMul (realOfNat (N + 1)) (realOfRat (invSucc m))) (stepSize u₁ v₁ N) ≈ᵣ
          realMul (realOfRat (invSucc m)) (realSub v₁ u₁) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
          change (ratNatCast (N + 1) * invSucc m) * ((v₁.seq n - u₁.seq n) * invSucc N) =
                 invSucc m * (v₁.seq n - u₁.seq n)
          calc (ratNatCast (N + 1) * invSucc m) * ((v₁.seq n - u₁.seq n) * invSucc N)
            _ = (ratNatCast (N + 1) * invSucc N) * (invSucc m * (v₁.seq n - u₁.seq n)) := by
                rw [mul_comm (v₁.seq n - u₁.seq n) (invSucc N),
                    mul_assoc (ratNatCast (N + 1)) (invSucc m),
                    ← mul_assoc (invSucc m) (invSucc N),
                    mul_comm (invSucc m) (invSucc N),
                    mul_assoc (invSucc N) (invSucc m),
                    ← mul_assoc (ratNatCast (N + 1)) (invSucc N)]
            _ = 1 * (invSucc m * (v₁.seq n - u₁.seq n)) := by
                rw [invSucc_eq_inv N, mul_inv_cancel (ratNatCast_ne_zero N)]
            _ = invSucc m * (v₁.seq n - u₁.seq n) := one_mul _
      exact realLe_congr (realEquiv_refl _) hcollapse hm1
    have hterm2 :
        realAbs (realMul (realSum (fun i => f (gridPoint u₂ v₂ N i)) (N + 1))
          (realSub (stepSize u₁ v₁ N) (stepSize u₂ v₂ N))) ≤ᵣ
        realMul (realOfNat Bf) dEnd := by
      let S2sum := realSum (fun i => f (gridPoint u₂ v₂ N i)) (N + 1)
      let ds := realSub (stepSize u₁ v₁ N) (stepSize u₂ v₂ N)
      have hs : realAbs S2sum ≤ᵣ realMul (realOfNat (N + 1)) (realOfNat Bf) :=
        realSum_abs_le_const (N + 1) hpt_bd
      have hm1 : realAbs (realMul S2sum ds) ≤ᵣ
          realMul (realMul (realOfNat (N + 1)) (realOfNat Bf)) (realAbs ds) :=
        realLe_trans
          (realLe_of_equiv (realAbs_mul S2sum ds))
          (realMul_le_mul_of_nonneg_right (realAbs_nonneg ds) hs)
      have hcollapse :
          realMul (realMul (realOfNat (N + 1)) (realOfNat Bf)) (realAbs ds) ≤ᵣ
          realMul (realOfNat Bf) dEnd := by
        intro j
        refine ⟨0, fun n _ => ?_⟩
        have hstep_sub :
            (stepSize u₁ v₁ N).seq n - (stepSize u₂ v₂ N).seq n =
            ((v₁.seq n - v₂.seq n) - (u₁.seq n - u₂.seq n)) * invSucc N := by
          change (v₁.seq n - u₁.seq n) * invSucc N - (v₂.seq n - u₂.seq n) * invSucc N = _
          rw [← cc_sub_mul_expand]
          have hre : (v₁.seq n - u₁.seq n) - (v₂.seq n - u₂.seq n) =
              (v₁.seq n - v₂.seq n) - (u₁.seq n - u₂.seq n) := by
            rw [sub_eq_add_neg (v₁.seq n - u₁.seq n), sub_eq_add_neg (v₁.seq n),
                sub_eq_add_neg (v₂.seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg,
                add_add_add_comm (v₁.seq n) (-(u₁.seq n)) (-(v₂.seq n)) (u₂.seq n),
                ← sub_eq_add_neg (v₁.seq n), add_comm (-(u₁.seq n)) (u₂.seq n),
                ← sub_eq_add_neg (u₂.seq n), sub_eq_add_neg (v₁.seq n - v₂.seq n)]
            have hneg_u : u₂.seq n - u₁.seq n = -(u₁.seq n - u₂.seq n) := by
              rw [sub_eq_add_neg (u₁.seq n) (u₂.seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg,
                  add_comm, ← sub_eq_add_neg]
            rw [hneg_u]
          rw [hre]
        change (ratNatCast (N + 1) * ratNatCast Bf) *
          ratAbs ((stepSize u₁ v₁ N).seq n - (stepSize u₂ v₂ N).seq n) ≤
          ratNatCast Bf * (ratAbs (u₁.seq n - u₂.seq n) + ratAbs (v₁.seq n - v₂.seq n)) + invSucc j
        rw [hstep_sub, ratAbs_mul, ratAbs_of_nonneg (invSucc_nonneg N)]
        have hcancel : (ratNatCast (N + 1) * ratNatCast Bf) *
            (ratAbs ((v₁.seq n - v₂.seq n) - (u₁.seq n - u₂.seq n)) * invSucc N) =
            ratNatCast Bf * ratAbs ((v₁.seq n - v₂.seq n) - (u₁.seq n - u₂.seq n)) := by
          calc (ratNatCast (N + 1) * ratNatCast Bf) *
                (ratAbs ((v₁.seq n - v₂.seq n) - (u₁.seq n - u₂.seq n)) * invSucc N)
            _ = (ratNatCast (N + 1) * invSucc N) *
                (ratNatCast Bf * ratAbs ((v₁.seq n - v₂.seq n) - (u₁.seq n - u₂.seq n))) := by
                rw [mul_comm (ratAbs _) (invSucc N),
                    mul_assoc (ratNatCast (N + 1)) (ratNatCast Bf),
                    ← mul_assoc (ratNatCast Bf) (invSucc N),
                    mul_comm (ratNatCast Bf) (invSucc N),
                    mul_assoc (invSucc N) (ratNatCast Bf),
                    ← mul_assoc (ratNatCast (N + 1)) (invSucc N)]
            _ = 1 * (ratNatCast Bf * ratAbs ((v₁.seq n - v₂.seq n) - (u₁.seq n - u₂.seq n))) := by
                rw [invSucc_eq_inv N, mul_inv_cancel (ratNatCast_ne_zero N)]
            _ = _ := one_mul _
        rw [hcancel]
        have htri_uv : ratAbs ((v₁.seq n - v₂.seq n) - (u₁.seq n - u₂.seq n)) ≤
            ratAbs (u₁.seq n - u₂.seq n) + ratAbs (v₁.seq n - v₂.seq n) := by
          rw [sub_eq_add_neg (v₁.seq n - v₂.seq n)]
          have ht := ratAbs_add_le (v₁.seq n - v₂.seq n) (-(u₁.seq n - u₂.seq n))
          rw [ratAbs_neg, add_comm (ratAbs (v₁.seq n - v₂.seq n)) (ratAbs (u₁.seq n - u₂.seq n))] at ht
          exact ht
        have hm_uv := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left htri_uv (ratNatCast_nonneg Bf)
        have hpad := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j)
          (ratNatCast Bf * (ratAbs (u₁.seq n - u₂.seq n) + ratAbs (v₁.seq n - v₂.seq n)))
        rw [add_zero] at hpad
        exact _root_.AxiomaticCircuits.m178_rat_le_trans hm_uv hpad
      exact realLe_trans hm1 hcollapse
    exact realLe_trans
      (realLe_of_equiv (realAbs_congr hsplit))
      (realLe_trans (realAbs_add_le _ _) (realAdd_le_add hterm1 hterm2))
  have h3split :
      realSub (constructiveIntegral f u₁ v₁ hu₁v₁ hf₁) (constructiveIntegral f u₂ v₂ hu₂v₂ hf₂) ≈ᵣ
      realAdd
        (realSub (riemannSum f u₁ v₁ N) (riemannSum f u₂ v₂ N))
        (realAdd
          (realNeg (realSub (riemannSum f u₁ v₁ N) (constructiveIntegral f u₁ v₁ hu₁v₁ hf₁)))
          (realSub (riemannSum f u₂ v₂ N) (constructiveIntegral f u₂ v₂ hu₂v₂ hf₂))) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      let I1 := (constructiveIntegral f u₁ v₁ hu₁v₁ hf₁).seq n
      let I2 := (constructiveIntegral f u₂ v₂ hu₂v₂ hf₂).seq n
      let R1 := (riemannSum f u₁ v₁ N).seq n
      let R2 := (riemannSum f u₂ v₂ N).seq n
      change I1 - I2 = (R1 - R2) + (-(R1 - I1) + (R2 - I2))
      rw [sub_eq_add_neg R1 I1, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg,
          add_comm (-R1) I1, ← add_assoc (R1 - R2) (I1 + -R1),
          sub_eq_add_neg R1 R2, add_comm R1 (-R2), add_assoc (-R2) R1 (I1 + -R1),
          add_comm I1 (-R1), ← add_assoc R1 (-R1) I1, add_neg_cancel, zero_add,
          add_comm (-R2) I1, add_assoc I1 (-R2) (R2 - I2),
          sub_eq_add_neg R2 I2, ← add_assoc (-R2) R2 (-I2), neg_add_cancel, zero_add,
          ← sub_eq_add_neg]
  have herr :
      realAbs (realAdd
        (realNeg (realSub (riemannSum f u₁ v₁ N) (constructiveIntegral f u₁ v₁ hu₁v₁ hf₁)))
        (realSub (riemannSum f u₂ v₂ N) (constructiveIntegral f u₂ v₂ hu₂v₂ hf₂))) ≤ᵣ
      realOfRat (invSucc k) :=
    realLe_congr (realEquiv_refl _) (realOfRat_invSucc_half_add k)
      (realLe_trans (realAbs_add_le _ _)
        (realAdd_le_add
          (realLe_congr (realEquiv_symm (realAbs_neg _)) (realEquiv_refl _) ht1)
          ht2))
  exact realLe_trans
    (realLe_of_equiv (realAbs_congr h3split))
    (realLe_trans (realAbs_add_le _ _) (realAdd_le_add hr_diff herr))

/-! ### Exact Grid-Point Chasles Additivity & General `constructiveIntegral_chasles` -/

private theorem cc_chasles_at_gridPoint
    {f : CauchyReal → CauchyReal} {a c : CauchyReal} {ω : Nat → Nat}
    (hac : a ≤ᵣ c) (hf : UniformlyContinuousOn f a c ω)
    (N j₀ : Nat) (hj : j₀ < N) :
    let p := gridPoint a c N (j₀ + 1)
    let hap : a ≤ᵣ p := (gridPoint_in_interval hac N (j₀ + 1) (Nat.le_of_lt (Nat.succ_lt_succ hj))).1
    let hpc : p ≤ᵣ c := (gridPoint_in_interval hac N (j₀ + 1) (Nat.le_of_lt (Nat.succ_lt_succ hj))).2
    realAdd
      (constructiveIntegral f a p hap (uniformlyContinuousOn_subinterval (realLe_refl a) hpc hf))
      (constructiveIntegral f p c hpc (uniformlyContinuousOn_subinterval hap (realLe_refl c) hf)) ≈ᵣ
    constructiveIntegral f a c hac hf := by
  intro p hap hpc
  let r₀ := N - (j₀ + 1)
  have hr_sum : (j₀ + 1) + (r₀ + 1) = N + 1 := by
    have hsub : r₀ + (j₀ + 1) = N := _root_.AxiomaticCircuits.nat_sub_add_cancel hj
    calc (j₀ + 1) + (r₀ + 1)
      _ = ((j₀ + 1) + r₀) + 1 := (Nat.add_assoc (j₀ + 1) r₀ 1).symm
      _ = (r₀ + (j₀ + 1)) + 1 := by rw [Nat.add_comm (j₀ + 1) r₀]
      _ = N + 1 := by rw [hsub]
  let hf_ap := uniformlyContinuousOn_subinterval (realLe_refl a) hpc hf
  let hf_pc := uniformlyContinuousOn_subinterval hap (realLe_refl c) hf
  apply _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv
  apply realEquiv_of_realAbs_le_zero
  apply cc_le_of_forall_add_invSucc
  intro k
  let k3 := 3 * k + 2
  let Kap := natMax (integralModulus a p ω (realBound (realSub p a) * (2 * (4 * k3 + 3) + 2) - 1)) (4 * k3 + 3)
  let Kpc := natMax (integralModulus p c ω (realBound (realSub c p) * (2 * (4 * k3 + 3) + 2) - 1)) (4 * k3 + 3)
  let Kac := natMax (integralModulus a c ω (realBound (realSub c a) * (2 * (4 * k3 + 3) + 2) - 1)) (4 * k3 + 3)
  let K := natMax (natMax Kap Kpc) Kac
  let M_ap := (j₀ + 1) * (K + 1) - 1
  let M_pc := (r₀ + 1) * (K + 1) - 1
  let M_ac := (N + 1) * (K + 1) - 1
  have hMap1 : M_ap + 1 = (j₀ + 1) * (K + 1) :=
    _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos (Nat.succ_pos j₀) (Nat.succ_pos K))
  have hMpc1 : M_pc + 1 = (r₀ + 1) * (K + 1) :=
    _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos (Nat.succ_pos r₀) (Nat.succ_pos K))
  have hMac1 : M_ac + 1 = (N + 1) * (K + 1) :=
    _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos K))
  have hK_le_Map : K ≤ M_ap := by
    have hm : 1 * (K + 1) ≤ (j₀ + 1) * (K + 1) := Nat.mul_le_mul_right (K + 1) (Nat.succ_pos j₀)
    rw [Nat.one_mul] at hm
    exact Nat.sub_le_sub_right hm 1
  have hK_le_Mpc : K ≤ M_pc := by
    have hm : 1 * (K + 1) ≤ (r₀ + 1) * (K + 1) := Nat.mul_le_mul_right (K + 1) (Nat.succ_pos r₀)
    rw [Nat.one_mul] at hm
    exact Nat.sub_le_sub_right hm 1
  have hK_le_Mac : K ≤ M_ac := by
    have hm : 1 * (K + 1) ≤ (N + 1) * (K + 1) := Nat.mul_le_mul_right (K + 1) (Nat.succ_pos N)
    rw [Nat.one_mul] at hm
    exact Nat.sub_le_sub_right hm 1
  have htap := constructiveIntegral_tendsto hap hf_ap k3 M_ap
    (Nat.le_trans (Nat.le_trans (le_natMax_left _ _) (le_natMax_left _ _)) hK_le_Map)
  have htpc := constructiveIntegral_tendsto hpc hf_pc k3 M_pc
    (Nat.le_trans (Nat.le_trans (le_natMax_right _ _) (le_natMax_left _ _)) hK_le_Mpc)
  have htac := constructiveIntegral_tendsto hac hf k3 M_ac
    (Nat.le_trans (le_natMax_right _ _) hK_le_Mac)
  have hstep_ap : ∀ n, (stepSize a p M_ap).seq n = (stepSize a c M_ac).seq n := fun n => by
    change ((a.seq n + ratNatCast (j₀ + 1) * ((c.seq n - a.seq n) * invSucc N)) - a.seq n) * invSucc M_ap =
      (c.seq n - a.seq n) * invSucc M_ac
    have hsub_a : (a.seq n + ratNatCast (j₀ + 1) * ((c.seq n - a.seq n) * invSucc N)) - a.seq n =
        ratNatCast (j₀ + 1) * ((c.seq n - a.seq n) * invSucc N) := by
      rw [add_comm (a.seq n), sub_eq_add_neg _ (a.seq n), add_assoc, add_neg_cancel, add_zero]
    rw [hsub_a, invSucc_eq_inv M_ap, invSucc_eq_inv M_ac, invSucc_eq_inv N,
        hMap1, hMac1, ratNatCast_mul (j₀ + 1) (K + 1), ratNatCast_mul (N + 1) (K + 1)]
    calc (ratNatCast (j₀ + 1) * ((c.seq n - a.seq n) * inv (ratNatCast (N + 1)))) *
          inv (ratNatCast (j₀ + 1) * ratNatCast (K + 1))
      _ = ((c.seq n - a.seq n) * inv (ratNatCast (N + 1))) *
          (ratNatCast (j₀ + 1) * inv (ratNatCast (j₀ + 1) * ratNatCast (K + 1))) := by
          rw [mul_comm (ratNatCast (j₀ + 1)) _, mul_assoc]
      _ = ((c.seq n - a.seq n) * inv (ratNatCast (N + 1))) * inv (ratNatCast (K + 1)) := by
          rw [cc_mul_inv_cancel_left (ratNatCast_ne_zero j₀) (ratNatCast_ne_zero K)]
      _ = (c.seq n - a.seq n) * (inv (ratNatCast (N + 1)) * inv (ratNatCast (K + 1))) := mul_assoc _ _ _
      _ = (c.seq n - a.seq n) * inv (ratNatCast (N + 1) * ratNatCast (K + 1)) := by
          rw [← cc_inv_ratNat_mul (N + 1) (K + 1) (cc_nat_succ_ne_zero N) (cc_nat_succ_ne_zero K),
              ratNatCast_mul]
  have hstep_pc : ∀ n, (stepSize p c M_pc).seq n = (stepSize a c M_ac).seq n := fun n => by
    change (c.seq n - (a.seq n + ratNatCast (j₀ + 1) * ((c.seq n - a.seq n) * invSucc N))) * invSucc M_pc =
      (c.seq n - a.seq n) * invSucc M_ac
    let st := (c.seq n - a.seq n) * invSucc N
    have hsub_p : c.seq n - (a.seq n + ratNatCast (j₀ + 1) * st) = ratNatCast (r₀ + 1) * st := by
      have h1 : c.seq n - a.seq n = ratNatCast (N + 1) * st := by
        change c.seq n - a.seq n = ratNatCast (N + 1) * ((c.seq n - a.seq n) * invSucc N)
        rw [mul_comm (c.seq n - a.seq n) (invSucc N), ← mul_assoc, invSucc_eq_inv N,
            mul_inv_cancel (ratNatCast_ne_zero N), one_mul]
      have h2 : c.seq n - (a.seq n + ratNatCast (j₀ + 1) * st) =
          (c.seq n - a.seq n) - ratNatCast (j₀ + 1) * st := by
        rw [sub_eq_add_neg (c.seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      calc c.seq n - (a.seq n + ratNatCast (j₀ + 1) * st)
        _ = (c.seq n - a.seq n) - ratNatCast (j₀ + 1) * st := h2
        _ = ratNatCast (N + 1) * st - ratNatCast (j₀ + 1) * st := by rw [h1]
        _ = (ratNatCast (j₀ + 1) * st + ratNatCast (r₀ + 1) * st) - ratNatCast (j₀ + 1) * st := by
            rw [← hr_sum, ratNatCast_add, add_mul]
        _ = ratNatCast (r₀ + 1) * st := by
            rw [add_comm (ratNatCast (j₀ + 1) * st), sub_eq_add_neg (_ + _),
                add_assoc, add_neg_cancel, add_zero]
    change (c.seq n - (a.seq n + ratNatCast (j₀ + 1) * st)) * invSucc M_pc =
      (c.seq n - a.seq n) * invSucc M_ac
    rw [hsub_p]
    change (ratNatCast (r₀ + 1) * ((c.seq n - a.seq n) * invSucc N)) * invSucc M_pc =
      (c.seq n - a.seq n) * invSucc M_ac
    rw [invSucc_eq_inv M_pc, invSucc_eq_inv M_ac, invSucc_eq_inv N,
        hMpc1, hMac1, ratNatCast_mul (r₀ + 1) (K + 1), ratNatCast_mul (N + 1) (K + 1)]
    calc (ratNatCast (r₀ + 1) * ((c.seq n - a.seq n) * inv (ratNatCast (N + 1)))) *
          inv (ratNatCast (r₀ + 1) * ratNatCast (K + 1))
      _ = ((c.seq n - a.seq n) * inv (ratNatCast (N + 1))) *
          (ratNatCast (r₀ + 1) * inv (ratNatCast (r₀ + 1) * ratNatCast (K + 1))) := by
          rw [mul_comm (ratNatCast (r₀ + 1)) _, mul_assoc]
      _ = ((c.seq n - a.seq n) * inv (ratNatCast (N + 1))) * inv (ratNatCast (K + 1)) := by
          rw [cc_mul_inv_cancel_left (ratNatCast_ne_zero r₀) (ratNatCast_ne_zero K)]
      _ = (c.seq n - a.seq n) * (inv (ratNatCast (N + 1)) * inv (ratNatCast (K + 1))) := mul_assoc _ _ _
      _ = (c.seq n - a.seq n) * inv (ratNatCast (N + 1) * ratNatCast (K + 1)) := by
          rw [← cc_inv_ratNat_mul (N + 1) (K + 1) (cc_nat_succ_ne_zero N) (cc_nat_succ_ne_zero K),
              ratNatCast_mul]
  have hrsum_split :
      riemannSum f a c M_ac ≈ᵣ realAdd (riemannSum f a p M_ap) (riemannSum f p c M_pc) := by
    unfold riemannSum
    have hcnt : M_ac + 1 = (M_ap + 1) + (M_pc + 1) := by
      rw [hMac1, hMap1, hMpc1, ← hr_sum, Nat.mul_comm ((j₀ + 1) + (r₀ + 1)) (K + 1), Nat.mul_add, Nat.mul_comm (K + 1) (j₀ + 1), Nat.mul_comm (K + 1) (r₀ + 1)]
    have happ := realSum_append (fun i => f (gridPoint a c M_ac i)) (M_ap + 1) (M_pc + 1)
    rw [← hcnt] at happ
    have hleft_congr :
        realSum (fun i => f (gridPoint a c M_ac i)) (M_ap + 1) ≈ᵣ
        realSum (fun i => f (gridPoint a p M_ap i)) (M_ap + 1) :=
      cc_realSum_congr_lt (M_ap + 1) fun i hi =>
        uniformlyContinuousOn_eval_congr hf
          (gridPoint_in_interval hac M_ac i (Nat.le_of_lt (Nat.lt_of_lt_of_le hi (by rw [hcnt]; exact Nat.le_add_right _ _)))).1
          (gridPoint_in_interval hac M_ac i (Nat.le_of_lt (Nat.lt_of_lt_of_le hi (by rw [hcnt]; exact Nat.le_add_right _ _)))).2
          (gridPoint_in_interval hap M_ap i (Nat.le_of_lt hi)).1
          (realLe_trans (gridPoint_in_interval hap M_ap i (Nat.le_of_lt hi)).2 hpc)
          (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
            change a.seq n + ratNatCast i * (stepSize a c M_ac).seq n =
                   a.seq n + ratNatCast i * (stepSize a p M_ap).seq n
            rw [hstep_ap n])
    have hright_congr :
        realSum (fun i => f (gridPoint a c M_ac ((M_ap + 1) + i))) (M_pc + 1) ≈ᵣ
        realSum (fun i => f (gridPoint p c M_pc i)) (M_pc + 1) :=
      cc_realSum_congr_lt (M_pc + 1) fun i hi =>
        uniformlyContinuousOn_eval_congr hf
          (gridPoint_in_interval hac M_ac ((M_ap + 1) + i) (by rw [hcnt]; exact Nat.add_le_add_left (Nat.le_of_lt hi) _)).1
          (gridPoint_in_interval hac M_ac ((M_ap + 1) + i) (by rw [hcnt]; exact Nat.add_le_add_left (Nat.le_of_lt hi) _)).2
          (realLe_trans hap (gridPoint_in_interval hpc M_pc i (Nat.le_of_lt hi)).1)
          (gridPoint_in_interval hpc M_pc i (Nat.le_of_lt hi)).2
          (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
            change a.seq n + ratNatCast ((M_ap + 1) + i) * (stepSize a c M_ac).seq n =
                   (a.seq n + ratNatCast (j₀ + 1) * ((c.seq n - a.seq n) * invSucc N)) +
                     ratNatCast i * (stepSize p c M_pc).seq n
            rw [hstep_pc n, ratNatCast_add, add_mul, ← add_assoc]
            have hp_eq : ratNatCast (M_ap + 1) * (stepSize a c M_ac).seq n =
                ratNatCast (j₀ + 1) * ((c.seq n - a.seq n) * invSucc N) := by
              rw [← hstep_ap n]
              change ratNatCast (M_ap + 1) * ((p.seq n - a.seq n) * invSucc M_ap) =
                ratNatCast (j₀ + 1) * ((c.seq n - a.seq n) * invSucc N)
              rw [mul_comm (p.seq n - a.seq n) (invSucc M_ap), ← mul_assoc,
                  invSucc_eq_inv M_ap, mul_inv_cancel (ratNatCast_ne_zero M_ap), one_mul]
              change (a.seq n + ratNatCast (j₀ + 1) * ((c.seq n - a.seq n) * invSucc N)) - a.seq n = _
              rw [add_comm (a.seq n), sub_eq_add_neg _ (a.seq n), add_assoc, add_neg_cancel, add_zero]
            rw [hp_eq])
    refine realEquiv_trans (realMul_congr happ (realEquiv_refl _)) ?_
    refine realEquiv_trans (realRight_distrib _ _ _) ?_
    exact realAdd_congr
      (realMul_congr hleft_congr (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => (hstep_ap n).symm))
      (realMul_congr hright_congr (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => (hstep_pc n).symm))
  have h3err :
      realSub
        (realAdd (constructiveIntegral f a p hap hf_ap) (constructiveIntegral f p c hpc hf_pc))
        (constructiveIntegral f a c hac hf) ≈ᵣ
      realAdd
        (realAdd
          (realNeg (realSub (riemannSum f a p M_ap) (constructiveIntegral f a p hap hf_ap)))
          (realNeg (realSub (riemannSum f p c M_pc) (constructiveIntegral f p c hpc hf_pc))))
        (realSub (riemannSum f a c M_ac) (constructiveIntegral f a c hac hf)) :=
    realEquiv_trans
      (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
        let Ia := (constructiveIntegral f a p hap hf_ap).seq n
        let Ip := (constructiveIntegral f p c hpc hf_pc).seq n
        let Ic := (constructiveIntegral f a c hac hf).seq n
        let Ra := (riemannSum f a p M_ap).seq n
        let Rp := (riemannSum f p c M_pc).seq n
        change (Ia + Ip) - Ic = (-(Ra - Ia) + -(Rp - Ip)) + ((Ra + Rp) - Ic)
        rw [sub_eq_add_neg Ra Ia, sub_eq_add_neg Rp Ip, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev,
            neg_neg, neg_neg, sub_eq_add_neg (Ra + Rp) Ic,
            add_add_add_comm (-Ra) Ia (-Rp) Ip, ← _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev Ra Rp,
            add_comm (-(Ra + Rp)) (Ia + Ip),
            add_assoc (Ia + Ip) (-(Ra + Rp)) ((Ra + Rp) + -Ic),
            ← add_assoc (-(Ra + Rp)) (Ra + Rp) (-Ic),
            neg_add_cancel, zero_add, ← sub_eq_add_neg])
      (realAdd_congr (realEquiv_refl _)
        (realSub_congr (realEquiv_symm hrsum_split) (realEquiv_refl _)))
  have habs_le :=
    realLe_trans (realLe_of_equiv (realAbs_congr h3err))
      (realLe_trans (realAbs_add3_le _ _ _)
        (realAdd_le_add
          (realAdd_le_add
            (realLe_congr (realEquiv_symm (realAbs_neg _)) (realEquiv_refl _) htap)
            (realLe_congr (realEquiv_symm (realAbs_neg _)) (realEquiv_refl _) htpc))
          htac))
  exact realLe_congr (realEquiv_refl _)
    (realEquiv_trans (realOfRat_invSucc_third_add k) (realEquiv_symm (realZero_add _)))
    habs_le

private def ccFindGridIdx (a c b : FieldLeanRat) (N : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    match instDecidableLeFieldLeanRat (a + ratNatCast (j + 2) * ((c - a) * invSucc N)) b with
    | isTrue _ => j + 1
    | isFalse _ => ccFindGridIdx a c b N j

private theorem ccFindGridIdx_lt (a c b : FieldLeanRat) (N : Nat) :
    ∀ m : Nat, m < N → ccFindGridIdx a c b N m < N
  | 0, h0 => h0
  | j + 1, hj1 => by
    unfold ccFindGridIdx
    cases instDecidableLeFieldLeanRat (a + ratNatCast (j + 2) * ((c - a) * invSucc N)) b with
    | isTrue _ => exact hj1
    | isFalse _ => exact ccFindGridIdx_lt a c b N j (Nat.lt_of_succ_lt hj1)

private theorem ccFindGridIdx_spec (a c b : FieldLeanRat) (N : Nat) :
    ∀ m : Nat,
      let j₀ := ccFindGridIdx a c b N m
      (j₀ = 0 ∧ b < a + ratNatCast 1 * ((c - a) * invSucc N)) ∨
      (a + ratNatCast (j₀ + 1) * ((c - a) * invSucc N) ≤ b ∧
        (j₀ = m ∨ b < a + ratNatCast (j₀ + 2) * ((c - a) * invSucc N)))
  | 0 => by
    dsimp only [ccFindGridIdx]
    cases instDecidableLeFieldLeanRat (a + ratNatCast 1 * ((c - a) * invSucc N)) b with
    | isTrue hle => exact Or.inr ⟨hle, Or.inl rfl⟩
    | isFalse hnot => exact Or.inl ⟨rfl, cc_lt_of_not_le hnot⟩
  | j + 1 => by
    dsimp only [ccFindGridIdx]
    cases hdec : instDecidableLeFieldLeanRat (a + ratNatCast (j + 2) * ((c - a) * invSucc N)) b with
    | isTrue hle =>
      dsimp only []
      exact Or.inr ⟨hle, Or.inl rfl⟩
    | isFalse hnot =>
      dsimp only []
      have hlt : b < a + ratNatCast (j + 2) * ((c - a) * invSucc N) := cc_lt_of_not_le hnot
      cases ccFindGridIdx_spec a c b N j with
      | inl h0 => exact Or.inl h0
      | inr hmid =>
        refine Or.inr ⟨hmid.1, Or.inr ?_⟩
        cases hmid.2 with
        | inl heq => rw [heq]; exact hlt
        | inr hlt2 => exact hlt2

/-- **Chasles Interval Additivity for `constructiveIntegral`**:
    For any `a ≤ᵣ b` and `b ≤ᵣ c` and `UniformlyContinuousOn f a c ω`:
    `∫_a^b f(t) dt + ∫_b^c f(t) dt ≈ᵣ ∫_a^c f(t) dt`. -/
theorem constructiveIntegral_chasles
    {f : CauchyReal → CauchyReal} {a b c : CauchyReal} {ω : Nat → Nat}
    (hab : a ≤ᵣ b) (hbc : b ≤ᵣ c) (hf : UniformlyContinuousOn f a c ω) :
    realAdd
      (constructiveIntegral f a b hab (uniformlyContinuousOn_subinterval (realLe_refl a) hbc hf))
      (constructiveIntegral f b c hbc (uniformlyContinuousOn_subinterval hab (realLe_refl c) hf)) ≈ᵣ
    constructiveIntegral f a c (realLe_trans hab hbc) hf := by
  have hac : a ≤ᵣ c := realLe_trans hab hbc
  let Bf := ucBound f a c ω
  have hBf_pos : 0 < Bf := ucBound_pos f a c ω
  let Bca := realBound (realSub c a)
  have hBca_pos : 0 < Bca := realBound_pos (realSub c a)
  apply _root_.AxiomaticCircuits.shared_797_cc_sub_zero_imp_equiv
  apply realEquiv_of_realAbs_le_zero
  apply cc_le_of_forall_add_invSucc
  intro k
  let k4 := 4 * k + 3
  let m := Bca * (k4 + 1) - 1
  let r := natMax (ω m) (Bf * (k4 + 1) - 1)
  let r6 := 6 * r + 5
  let N := natMax 1 (Bca * (r6 + 1))
  have hN_ge1 : 1 ≤ N := le_natMax_left 1 _
  obtain ⟨Nab, hNab⟩ := hab r6
  obtain ⟨Nbc, hNbc⟩ := hbc r6
  let n₀ := natMax (natMax Nab Nbc)
              (natMax (natMax (a.mod r6) (b.mod r6)) (natMax (c.mod r6) ((realSub c a).mod 0)))
  let j₀ := ccFindGridIdx (a.seq n₀) (c.seq n₀) (b.seq n₀) N (N - 1)
  have hj₀_lt : j₀ < N :=
    ccFindGridIdx_lt (a.seq n₀) (c.seq n₀) (b.seq n₀) N (N - 1)
      (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN_ge1) Nat.zero_lt_one)
  let p := gridPoint a c N (j₀ + 1)
  have hap : a ≤ᵣ p := (gridPoint_in_interval hac N (j₀ + 1) (Nat.le_of_lt (Nat.succ_lt_succ hj₀_lt))).1
  have hpc : p ≤ᵣ c := (gridPoint_in_interval hac N (j₀ + 1) (Nat.le_of_lt (Nat.succ_lt_succ hj₀_lt))).2
  have hpb_close : realAbs (realSub p b) ≤ᵣ realOfRat (invSucc r) := by
    intro j
    let n_start := natMax n₀ (b.mod r6)
    refine ⟨n_start, fun n hn => ?_⟩
    have hn_b : b.mod r6 ≤ n := Nat.le_trans (le_natMax_right _ _) hn
    have hn_a0 : a.mod r6 ≤ n₀ :=
      Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _))
    have hn_b0 : b.mod r6 ≤ n₀ :=
      Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _))
    have hn_c0 : c.mod r6 ≤ n₀ :=
      Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _))
    have hn_ca0 : (realSub c a).mod 0 ≤ n₀ :=
      Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _))
    have hn_a : a.mod r6 ≤ n := Nat.le_trans hn_a0 (Nat.le_trans (le_natMax_left _ _) hn)
    have hn_c : c.mod r6 ≤ n := Nat.le_trans hn_c0 (Nat.le_trans (le_natMax_left _ _) hn)
    have ha_diff : ratAbs (a.seq n - a.seq n₀) ≤ invSucc r6 := a.cauchy r6 n n₀ hn_a hn_a0
    have hb_diff : ratAbs (b.seq n - b.seq n₀) ≤ invSucc r6 := b.cauchy r6 n n₀ hn_b hn_b0
    have hc_diff : ratAbs (c.seq n - c.seq n₀) ≤ invSucc r6 := c.cauchy r6 n n₀ hn_c hn_c0
    have hp_diff : ratAbs (p.seq n - p.seq n₀) ≤ invSucc r6 + invSucc r6 := by
      have hw : ratNatCast (j₀ + 1) * invSucc N ≤ 1 := by
        have hle_nat : j₀ + 1 ≤ N + 1 := Nat.le_of_lt (Nat.succ_lt_succ hj₀_lt)
        have hm1 := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right (ratNatCast_le_mono hle_nat) (invSucc_nonneg N)
        rw [invSucc_eq_inv N, mul_inv_cancel (ratNatCast_ne_zero N)] at hm1
        rwa [invSucc_eq_inv N]
      have hw_nn : (0 : FieldLeanRat) ≤ ratNatCast (j₀ + 1) * invSucc N :=
        _root_.AxiomaticCircuits.m178_rat_mul_nonneg (ratNatCast_nonneg _) (invSucc_nonneg N)
      let w := ratNatCast (j₀ + 1) * invSucc N
      have hpeq : p.seq n - p.seq n₀ = (1 - w) * (a.seq n - a.seq n₀) + w * (c.seq n - c.seq n₀) := by
        change (a.seq n + ratNatCast (j₀ + 1) * ((c.seq n - a.seq n) * invSucc N)) -
               (a.seq n₀ + ratNatCast (j₀ + 1) * ((c.seq n₀ - a.seq n₀) * invSucc N)) = _
        have hlin : ∀ u v : FieldLeanRat,
            u + ratNatCast (j₀ + 1) * ((v - u) * invSucc N) = (1 - w) * u + w * v := fun u v => by
          change u + ratNatCast (j₀ + 1) * ((v - u) * invSucc N) = (1 - w) * u + w * v
          have hrw1 : (1 - w) * u + w * v = u + w * (v - u) := by
            rw [cc_sub_mul_expand 1 w u, one_mul, cc_mul_sub_expand w v u,
                sub_eq_add_neg u (w * u), add_assoc u (-(w * u)),
                sub_eq_add_neg (w * v) (w * u), add_comm (-(w * u)) (w * v)]
          rw [hrw1]
          change u + ratNatCast (j₀ + 1) * ((v - u) * invSucc N) =
                 u + (ratNatCast (j₀ + 1) * invSucc N) * (v - u)
          rw [mul_comm (v - u) (invSucc N), mul_assoc]
        rw [hlin (a.seq n) (c.seq n), hlin (a.seq n₀) (c.seq n₀)]
        rw [sub_eq_add_neg ((1 - w) * a.seq n + w * c.seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev,
            add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg,
            ← cc_mul_sub_expand (1 - w), ← cc_mul_sub_expand w]
      have h1w_nn : (0 : FieldLeanRat) ≤ 1 - w := by
        have hp := cc_add_le_add_right hw (-w)
        rwa [add_neg_cancel, ← sub_eq_add_neg] at hp
      rw [hpeq]
      have htri := ratAbs_add_le ((1 - w) * (a.seq n - a.seq n₀)) (w * (c.seq n - c.seq n₀))
      rw [ratAbs_mul (1 - w) (a.seq n - a.seq n₀), ratAbs_mul w (c.seq n - c.seq n₀),
          ratAbs_of_nonneg h1w_nn, ratAbs_of_nonneg hw_nn] at htri
      have hcomb : (1 - w) * ratAbs (a.seq n - a.seq n₀) + w * ratAbs (c.seq n - c.seq n₀) ≤
          (1 - w) * invSucc r6 + w * invSucc r6 :=
        _root_.AxiomaticCircuits.m178_rat_add_le_add
          (_root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left ha_diff h1w_nn)
          (_root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left hc_diff hw_nn)
      have h1w_add : (1 - w) * invSucc r6 + w * invSucc r6 = invSucc r6 := by
        rw [← add_mul, sub_add_cancel, one_mul]
      rw [h1w_add] at hcomb
      have hpad := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg r6) (invSucc r6)
      rw [add_zero] at hpad
      exact _root_.AxiomaticCircuits.m178_rat_le_trans (_root_.AxiomaticCircuits.m178_rat_le_trans htri hcomb) hpad
    have hab0 : a.seq n₀ ≤ b.seq n₀ + invSucc r6 :=
      hNab n₀ (Nat.le_trans (le_natMax_left _ _) (le_natMax_left _ _))
    have hbc0 : b.seq n₀ ≤ c.seq n₀ + invSucc r6 :=
      hNbc n₀ (Nat.le_trans (le_natMax_right _ _) (le_natMax_left _ _))
    let st := (c.seq n₀ - a.seq n₀) * invSucc N
    have hst_abs : ratAbs st ≤ invSucc r6 := by
      have hca_bd : ratAbs (c.seq n₀ - a.seq n₀) ≤ ratNatCast Bca :=
        realBound_spec (realSub c a) n₀ hn_ca0
      rw [ratAbs_mul, ratAbs_of_nonneg (invSucc_nonneg N)]
      have hN_ge : Bca * (r6 + 1) - 1 ≤ N :=
        Nat.le_trans (Nat.sub_le (Bca * (r6 + 1)) 1) (le_natMax_right 1 _)
      have hm1 := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right hca_bd (invSucc_nonneg N)
      have hm2 := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left (invSucc_le_invSucc hN_ge) (ratNatCast_nonneg Bca)
      have hex : ratNatCast Bca * invSucc (Bca * (r6 + 1) - 1) = invSucc r6 := by
        rw [invSucc_eq_inv, invSucc_eq_inv,
            _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos hBca_pos (Nat.succ_pos r6)), ratNatCast_mul]
        exact cc_mul_inv_cancel_left (cc_ratNatCast_ne_zero_of_pos hBca_pos) (ratNatCast_ne_zero r6)
      rw [hex] at hm2
      exact _root_.AxiomaticCircuits.m178_rat_le_trans hm1 hm2
    have hst_upper : st ≤ invSucc r6 := (ratAbs_le_iff.mp hst_abs).2
    have hp0_b0 : ratAbs (p.seq n₀ - b.seq n₀) ≤ invSucc r6 + invSucc r6 := by
      change ratAbs ((a.seq n₀ + ratNatCast (j₀ + 1) * st) - b.seq n₀) ≤ invSucc r6 + invSucc r6
      cases ccFindGridIdx_spec (a.seq n₀) (c.seq n₀) (b.seq n₀) N (N - 1) with
      | inl hleft =>
        have hj0 : j₀ = 0 := hleft.1
        have hblt : b.seq n₀ < a.seq n₀ + ratNatCast 1 * st := hleft.2
        rw [hj0]
        change ratAbs ((a.seq n₀ + ratNatCast 1 * st) - b.seq n₀) ≤ invSucc r6 + invSucc r6
        have hnn : 0 ≤ (a.seq n₀ + ratNatCast 1 * st) - b.seq n₀ := by
          have hp := cc_add_le_add_right (le_of_lt hblt) (-(b.seq n₀))
          rwa [add_neg_cancel, ← sub_eq_add_neg] at hp
        rw [ratAbs_of_nonneg hnn, _root_.AxiomaticCircuits.ratNatCast_one, one_mul]
        have hab_sub : a.seq n₀ - b.seq n₀ ≤ invSucc r6 := by
          have hp := cc_add_le_add_right hab0 (-(b.seq n₀))
          rwa [add_comm (b.seq n₀), add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at hp
        have hre : (a.seq n₀ + st) - b.seq n₀ = (a.seq n₀ - b.seq n₀) + st := by
          rw [sub_eq_add_neg (a.seq n₀ + st), add_comm (a.seq n₀) st, add_assoc,
              add_comm st, ← sub_eq_add_neg]
        rw [hre]
        exact _root_.AxiomaticCircuits.m178_rat_add_le_add hab_sub hst_upper
      | inr hright =>
        have hple : a.seq n₀ + ratNatCast (j₀ + 1) * st ≤ b.seq n₀ := hright.1
        have hnn : 0 ≤ b.seq n₀ - (a.seq n₀ + ratNatCast (j₀ + 1) * st) := by
          have hp := cc_add_le_add_right hple (-(a.seq n₀ + ratNatCast (j₀ + 1) * st))
          rwa [add_neg_cancel, ← sub_eq_add_neg] at hp
        rw [ratAbs_sub_comm, ratAbs_of_nonneg hnn]
        have hnext : b.seq n₀ ≤ (a.seq n₀ + ratNatCast (j₀ + 2) * st) + invSucc r6 := by
          cases hright.2 with
          | inr hlt2 =>
            have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg r6) (a.seq n₀ + ratNatCast (j₀ + 2) * st)
            rw [add_zero] at hp
            exact _root_.AxiomaticCircuits.m178_rat_le_trans (le_of_lt hlt2) hp
          | inl heq_top =>
            have hj2 : j₀ + 2 = N + 1 := by
              change ccFindGridIdx (a.seq n₀) (c.seq n₀) (b.seq n₀) N (N - 1) + 2 = N + 1
              rw [heq_top]
              have h1 : (N - 1) + 1 = N := _root_.AxiomaticCircuits.nat_sub_add_cancel hN_ge1
              calc (N - 1) + 2 = ((N - 1) + 1) + 1 := rfl
                _ = N + 1 := by rw [h1]
            have htop_c : a.seq n₀ + ratNatCast (j₀ + 2) * st = c.seq n₀ := by
              rw [hj2]
              change a.seq n₀ + ratNatCast (N + 1) * ((c.seq n₀ - a.seq n₀) * invSucc N) = c.seq n₀
              rw [mul_comm (c.seq n₀ - a.seq n₀) (invSucc N), ← mul_assoc, invSucc_eq_inv N,
                  mul_inv_cancel (ratNatCast_ne_zero N), one_mul, add_comm (a.seq n₀), sub_add_cancel]
            rwa [htop_c]
        have hstep2 : a.seq n₀ + ratNatCast (j₀ + 2) * st =
            (a.seq n₀ + ratNatCast (j₀ + 1) * st) + st := by
          rw [show j₀ + 2 = (j₀ + 1) + 1 by rfl, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one,
              add_mul, one_mul, add_assoc]
        rw [hstep2] at hnext
        have hsub1 := cc_add_le_add_right hnext (-(a.seq n₀ + ratNatCast (j₀ + 1) * st))
        have hr_eq : (((a.seq n₀ + ratNatCast (j₀ + 1) * st) + st) + invSucc r6) +
            -(a.seq n₀ + ratNatCast (j₀ + 1) * st) = st + invSucc r6 := by
          rw [add_assoc (a.seq n₀ + ratNatCast (j₀ + 1) * st) st (invSucc r6),
              add_comm (a.seq n₀ + ratNatCast (j₀ + 1) * st) (st + invSucc r6),
              add_assoc (st + invSucc r6), add_neg_cancel, add_zero]
        rw [← sub_eq_add_neg (b.seq n₀), hr_eq] at hsub1
        exact _root_.AxiomaticCircuits.m178_rat_le_trans hsub1 (cc_add_le_add_right hst_upper (invSucc r6))
    have htri1 := ratAbs_sub_le (p.seq n) (p.seq n₀) (b.seq n)
    have htri2 := ratAbs_sub_le (p.seq n₀) (b.seq n₀) (b.seq n)
    rw [ratAbs_sub_comm (b.seq n₀) (b.seq n)] at htri2
    have htot := _root_.AxiomaticCircuits.m178_rat_le_trans htri1 (_root_.AxiomaticCircuits.m178_rat_add_le_add hp_diff (_root_.AxiomaticCircuits.m178_rat_le_trans htri2 (_root_.AxiomaticCircuits.m178_rat_add_le_add hp0_b0 hb_diff)))
    have h5 : (invSucc r6 + invSucc r6) + ((invSucc r6 + invSucc r6) + invSucc r6) =
        ((invSucc r6 + invSucc r6) + invSucc r6) + (invSucc r6 + invSucc r6) := by
      rw [← add_assoc (invSucc r6 + invSucc r6) (invSucc r6 + invSucc r6) (invSucc r6),
          add_assoc (invSucc r6 + invSucc r6) (invSucc r6) (invSucc r6 + invSucc r6),
          add_comm (invSucc r6) (invSucc r6 + invSucc r6),
          ← add_assoc (invSucc r6 + invSucc r6) (invSucc r6 + invSucc r6) (invSucc r6)]
    have h5_le : (invSucc r6 + invSucc r6) + ((invSucc r6 + invSucc r6) + invSucc r6) ≤ invSucc r := by
      rw [h5]
      exact invSucc_five_le_one r
    exact _root_.AxiomaticCircuits.m178_rat_le_trans htot (_root_.AxiomaticCircuits.m178_rat_le_trans h5_le (by
      have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (invSucc r)
      rwa [add_zero] at hp))
  have hgrid_ch := cc_chasles_at_gridPoint hac hf N j₀ hj₀_lt
  have hpb_ωm : realAdd (realAbs (realSub a a)) (realAbs (realSub p b)) ≤ᵣ realOfRat (invSucc (ω m)) :=
    realLe_trans
      (realLe_congr (realEquiv_refl _)
        (realEquiv_trans (realAdd_congr (realEquiv_trans (realAbs_congr (realSub_self a)) realAbs_zero)
          (realEquiv_refl _)) (realZero_add _))
        (realLe_refl _))
      (realLe_trans hpb_close (realOfRat_invSucc_le (le_natMax_left _ _)))
  have hpc_ωm : realAdd (realAbs (realSub p b)) (realAbs (realSub c c)) ≤ᵣ realOfRat (invSucc (ω m)) :=
    realLe_trans
      (realLe_congr (realEquiv_refl _)
        (realEquiv_trans (realAdd_congr (realEquiv_refl _)
          (realEquiv_trans (realAbs_congr (realSub_self c)) realAbs_zero)) (realAdd_zero _))
        (realLe_refl _))
      (realLe_trans hpb_close (realOfRat_invSucc_le (le_natMax_left _ _)))
  have hpert1 := constructiveIntegral_endpoints_perturbation hf
    (realLe_refl a) hap hpc (realLe_refl a) hab hbc m hpb_ωm
  have hpert2 := constructiveIntegral_endpoints_perturbation hf
    hap hpc (realLe_refl c) hab hbc (realLe_refl c) m hpc_ωm
  have hca_le_Bca : realSub c a ≤ᵣ realOfNat Bca :=
    fun j => ⟨(realSub c a).mod 0, fun n hn =>
      _root_.AxiomaticCircuits.m178_rat_le_trans (le_ratAbs_self _) (_root_.AxiomaticCircuits.m178_rat_le_trans (realBound_spec (realSub c a) n hn) (by
        have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (ratNatCast Bca); rwa [add_zero] at hp))⟩
  have hpa_le_Bca : realSub p a ≤ᵣ realOfNat Bca :=
    realLe_trans
      (realLe_congr (realSub_eq_add_neg p a) (realSub_eq_add_neg c a)
        (realAdd_le_add hpc (realLe_refl (realNeg a))))
      hca_le_Bca
  have hcp_le_Bca : realSub c p ≤ᵣ realOfNat Bca :=
    realLe_trans (cc_realSub_le_sub_left c hap) hca_le_Bca
  have hm_Bca : realMul (realOfRat (invSucc m)) (realOfNat Bca) ≈ᵣ realOfRat (invSucc k4) :=
    realEquiv_trans (realMul_comm _ _) (realOfNat_mul_invSucc_cancel Bca hBca_pos k4)
  have hr_Bf : realMul (realOfNat Bf) (realOfRat (invSucc r)) ≤ᵣ realOfRat (invSucc k4) :=
    realLe_congr (realEquiv_refl _) (realOfNat_mul_invSucc_cancel Bf hBf_pos k4)
      (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg Bf)
        (realOfRat_invSucc_le (le_natMax_right _ _)))
  have hbd1 :
      realAbs (realSub
        (constructiveIntegral f a p hap (uniformlyContinuousOn_subinterval (realLe_refl a) hpc hf))
        (constructiveIntegral f a b hab (uniformlyContinuousOn_subinterval (realLe_refl a) hbc hf))) ≤ᵣ
      realAdd (realOfRat (invSucc k4)) (realOfRat (invSucc k4)) := by
    have hd1 : realAdd (realAbs (realSub a a)) (realAbs (realSub p b)) ≈ᵣ realAbs (realSub p b) :=
      realEquiv_trans
        (realAdd_congr (realEquiv_trans (realAbs_congr (realSub_self a)) realAbs_zero) (realEquiv_refl _))
        (realZero_add _)
    exact realLe_trans hpert1
      (realAdd_le_add
        (realLe_congr (realEquiv_refl _) hm_Bca
          (realMul_le_mul_of_nonneg_left (realOfRat_invSucc_nonneg m) hpa_le_Bca))
        (realLe_trans
          (realLe_congr (realMul_congr (realEquiv_refl _) (realEquiv_symm hd1)) (realEquiv_refl _)
            (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg Bf) hpb_close))
          hr_Bf))
  have hbd2 :
      realAbs (realSub
        (constructiveIntegral f p c hpc (uniformlyContinuousOn_subinterval hap (realLe_refl c) hf))
        (constructiveIntegral f b c hbc (uniformlyContinuousOn_subinterval hab (realLe_refl c) hf))) ≤ᵣ
      realAdd (realOfRat (invSucc k4)) (realOfRat (invSucc k4)) := by
    have hd2 : realAdd (realAbs (realSub p b)) (realAbs (realSub c c)) ≈ᵣ realAbs (realSub p b) :=
      realEquiv_trans
        (realAdd_congr (realEquiv_refl _) (realEquiv_trans (realAbs_congr (realSub_self c)) realAbs_zero))
        (realAdd_zero _)
    exact realLe_trans hpert2
      (realAdd_le_add
        (realLe_congr (realEquiv_refl _) hm_Bca
          (realMul_le_mul_of_nonneg_left (realOfRat_invSucc_nonneg m) hcp_le_Bca))
        (realLe_trans
          (realLe_congr (realMul_congr (realEquiv_refl _) (realEquiv_symm hd2)) (realEquiv_refl _)
            (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg Bf) hpb_close))
          hr_Bf))
  have hsplit_tot :
      realSub
        (realAdd
          (constructiveIntegral f a b hab (uniformlyContinuousOn_subinterval (realLe_refl a) hbc hf))
          (constructiveIntegral f b c hbc (uniformlyContinuousOn_subinterval hab (realLe_refl c) hf)))
        (constructiveIntegral f a c hac hf) ≈ᵣ
      realAdd
        (realNeg (realSub
          (constructiveIntegral f a p hap (uniformlyContinuousOn_subinterval (realLe_refl a) hpc hf))
          (constructiveIntegral f a b hab (uniformlyContinuousOn_subinterval (realLe_refl a) hbc hf))))
        (realNeg (realSub
          (constructiveIntegral f p c hpc (uniformlyContinuousOn_subinterval hap (realLe_refl c) hf))
          (constructiveIntegral f b c hbc (uniformlyContinuousOn_subinterval hab (realLe_refl c) hf)))) :=
    realEquiv_trans
      (realSub_congr (realEquiv_refl _) (realEquiv_symm hgrid_ch))
      (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
        let Iab := (constructiveIntegral f a b hab (uniformlyContinuousOn_subinterval (realLe_refl a) hbc hf)).seq n
        let Ibc := (constructiveIntegral f b c hbc (uniformlyContinuousOn_subinterval hab (realLe_refl c) hf)).seq n
        let Iap := (constructiveIntegral f a p hap (uniformlyContinuousOn_subinterval (realLe_refl a) hpc hf)).seq n
        let Ipc := (constructiveIntegral f p c hpc (uniformlyContinuousOn_subinterval hap (realLe_refl c) hf)).seq n
        change (Iab + Ibc) - (Iap + Ipc) = -(Iap - Iab) + -(Ipc - Ibc)
        rw [sub_eq_add_neg Iap Iab, sub_eq_add_neg Ipc Ibc, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev,
            neg_neg, neg_neg, add_add_add_comm (-Iap) Iab (-Ipc) Ibc,
            ← _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev Iap Ipc, add_comm (-(Iap + Ipc)) (Iab + Ibc), ← sub_eq_add_neg])
  have h4_eq :
      realAdd
        (realAdd (realOfRat (invSucc k4)) (realOfRat (invSucc k4)))
        (realAdd (realOfRat (invSucc k4)) (realOfRat (invSucc k4))) ≈ᵣ
      realAdd realZero (realOfRat (invSucc k)) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun _ => by
      change (invSucc k4 + invSucc k4) + (invSucc k4 + invSucc k4) = 0 + invSucc k
      rw [zero_add, ← add_assoc (invSucc k4 + invSucc k4) (invSucc k4) (invSucc k4)]
      exact invSucc_add4_eq k
  exact realLe_congr (realEquiv_refl _) h4_eq
    (realLe_trans (realLe_of_equiv (realAbs_congr hsplit_tot))
      (realLe_trans (realAbs_add_le _ _)
        (realAdd_le_add
          (realLe_congr (realEquiv_symm (realAbs_neg _)) (realEquiv_refl _) hbd1)
          (realLe_congr (realEquiv_symm (realAbs_neg _)) (realEquiv_refl _) hbd2))))

/-! ### `clampInterval`, `indefiniteIntegral`, `orientedIntegral` & FTC Part I (`ftc_part1_constructive`) -/

/-- Trichotomy-free projection of `x` onto `[a, c]` via `max(a, min(c, x))`. -/
def clampInterval (a c x : CauchyReal) : CauchyReal :=
  ccRealMax a (ccRealMin c x)

theorem clampInterval_ge_left (a c x : CauchyReal) : a ≤ᵣ clampInterval a c x :=
  cc_le_realMax_left a (ccRealMin c x)

theorem clampInterval_le_right {a c : CauchyReal} (hac : a ≤ᵣ c) (x : CauchyReal) :
    clampInterval a c x ≤ᵣ c :=
  _root_.AxiomaticCircuits.shared_926_cc_realMax_le hac (cc_realMin_le_left c x)

theorem clampInterval_eq_of_mem {a c x : CauchyReal} (hax : a ≤ᵣ x) (hxc : x ≤ᵣ c) :
    clampInterval a c x ≈ᵣ x := by
  have hmin : ccRealMin c x ≈ᵣ x :=
    realLe_antisymm (cc_realMin_le_right c x) (cc_le_realMin hxc (realLe_refl x))
  exact realEquiv_trans
    (cc_realMax_congr (realEquiv_refl a) hmin)
    (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right hax)

/-- **Constructive Indefinite Integral** `F(x) = ∫_a^{clamp_[a,c](x)} f(t) dt`, defined as a total
    function `CauchyReal → CauchyReal` agreeing with `∫_a^x f(t) dt` for all `x ∈ [a, c]`. -/
def indefiniteIntegral (f : CauchyReal → CauchyReal) (a c : CauchyReal)
    {ω : Nat → Nat} (hac : a ≤ᵣ c) (hf : UniformlyContinuousOn f a c ω)
    (x : CauchyReal) : CauchyReal :=
  constructiveIntegral f a (clampInterval a c x)
    (clampInterval_ge_left a c x)
    (uniformlyContinuousOn_subinterval (realLe_refl a) (clampInterval_le_right hac x) hf)

theorem indefiniteIntegral_eq_constructiveIntegral
    {f : CauchyReal → CauchyReal} {a c x : CauchyReal} {ω : Nat → Nat}
    (hac : a ≤ᵣ c) (hf : UniformlyContinuousOn f a c ω)
    (hax : a ≤ᵣ x) (hxc : x ≤ᵣ c) :
    indefiniteIntegral f a c hac hf x ≈ᵣ
      constructiveIntegral f a x hax (uniformlyContinuousOn_subinterval (realLe_refl a) hxc hf) :=
  constructiveIntegral_endpoints_congr
    (clampInterval_ge_left a c x) hax
    (uniformlyContinuousOn_subinterval (realLe_refl a) (clampInterval_le_right hac x) hf)
    (uniformlyContinuousOn_subinterval (realLe_refl a) hxc hf)
    (realEquiv_refl a) (clampInterval_eq_of_mem hax hxc)
    (fun _ _ hax₁ hx₁ hax₂ hx₂ h12 =>
      uniformlyContinuousOn_eval_congr hf hax₁
        (realLe_trans hx₁ (clampInterval_le_right hac x))
        hax₂ (realLe_trans hx₂ hxc) h12)

/-- **Trichotomy-Free Oriented Integral** `∫_u^v f(t) dt := F(v) - F(u)` for endpoints `u, v ∈ [a, c]`
    without requiring `u ≤ᵣ v` or `v ≤ᵣ u`. -/
def orientedIntegral (f : CauchyReal → CauchyReal) (a c : CauchyReal)
    {ω : Nat → Nat} (hac : a ≤ᵣ c) (hf : UniformlyContinuousOn f a c ω)
    (u v : CauchyReal) : CauchyReal :=
  realSub (indefiniteIntegral f a c hac hf v) (indefiniteIntegral f a c hac hf u)

theorem orientedIntegral_antisymm
    {f : CauchyReal → CauchyReal} {a c : CauchyReal} {ω : Nat → Nat}
    (hac : a ≤ᵣ c) (hf : UniformlyContinuousOn f a c ω) (u v : CauchyReal) :
    orientedIntegral f a c hac hf v u ≈ᵣ realNeg (orientedIntegral f a c hac hf u v) :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    let Fu := (indefiniteIntegral f a c hac hf u).seq n
    let Fv := (indefiniteIntegral f a c hac hf v).seq n
    change Fu - Fv = -(Fv - Fu)
    rw [sub_eq_add_neg Fv Fu, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg]

theorem orientedIntegral_chasles_any
    {f : CauchyReal → CauchyReal} {a c : CauchyReal} {ω : Nat → Nat}
    (hac : a ≤ᵣ c) (hf : UniformlyContinuousOn f a c ω) (u v w : CauchyReal) :
    realAdd (orientedIntegral f a c hac hf u v) (orientedIntegral f a c hac hf v w) ≈ᵣ
      orientedIntegral f a c hac hf u w :=
  _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    let Fu := (indefiniteIntegral f a c hac hf u).seq n
    let Fv := (indefiniteIntegral f a c hac hf v).seq n
    let Fw := (indefiniteIntegral f a c hac hf w).seq n
    change (Fv - Fu) + (Fw - Fv) = Fw - Fu
    rw [add_comm (Fv - Fu) (Fw - Fv)]
    exact _root_.AxiomaticCircuits.shared_503_ct_telescope Fw Fv Fu

theorem orientedIntegral_eq_constructiveIntegral
    {f : CauchyReal → CauchyReal} {a c u v : CauchyReal} {ω : Nat → Nat}
    (hac : a ≤ᵣ c) (hf : UniformlyContinuousOn f a c ω)
    (hau : a ≤ᵣ u) (huv : u ≤ᵣ v) (hvc : v ≤ᵣ c) :
    orientedIntegral f a c hac hf u v ≈ᵣ
      constructiveIntegral f u v huv (uniformlyContinuousOn_subinterval hau hvc hf) := by
  have hav : a ≤ᵣ v := realLe_trans hau huv
  have hFu := indefiniteIntegral_eq_constructiveIntegral hac hf hau (realLe_trans huv hvc)
  have hFv := indefiniteIntegral_eq_constructiveIntegral hac hf hav hvc
  let hf_av := uniformlyContinuousOn_subinterval (realLe_refl a) hvc hf
  let hf_au := uniformlyContinuousOn_subinterval (realLe_refl a) (realLe_trans huv hvc) hf
  let hf_uv := uniformlyContinuousOn_subinterval hau hvc hf
  have hch := constructiveIntegral_chasles hau huv hf_av
  have hch_congr :
      realAdd (constructiveIntegral f a u hau hf_au) (constructiveIntegral f u v huv hf_uv) ≈ᵣ
      constructiveIntegral f a v hav hf_av :=
    realEquiv_trans
      (realAdd_congr
        (constructiveIntegral_congr hau hf_au
          (uniformlyContinuousOn_subinterval (realLe_refl a) huv hf_av) (fun _ _ _ => realEquiv_refl _))
        (constructiveIntegral_congr huv hf_uv
          (uniformlyContinuousOn_subinterval hau (realLe_refl v) hf_av) (fun _ _ _ => realEquiv_refl _)))
      (realEquiv_trans hch
        (constructiveIntegral_congr (realLe_trans hau huv) hf_av hf_av (fun _ _ _ => realEquiv_refl _)))
  refine realEquiv_trans (realSub_congr hFv hFu) ?_
  refine realEquiv_trans (realSub_congr (realEquiv_symm hch_congr) (realEquiv_refl _)) ?_
  exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    let Iau := (constructiveIntegral f a u hau hf_au).seq n
    let Iuv := (constructiveIntegral f u v huv hf_uv).seq n
    change (Iau + Iuv) - Iau = Iuv
    rw [add_comm Iau Iuv, sub_eq_add_neg (Iuv + Iau) Iau, add_assoc, add_neg_cancel, add_zero]

private theorem cc_rat_sub_min_sum (p q : FieldLeanRat) :
    (q - (-(ratMax (-p) (-q)))) + (p - (-(ratMax (-p) (-q)))) = ratAbs (q - p) := by
  unfold ratMax
  cases instDecidableLeFieldLeanRat (-p) (-q) with
  | isTrue hle =>
    rw [neg_neg, sub_self, zero_add]
    have hqp : q ≤ p := by
      have hp := cc_neg_le_neg_rat hle
      rwa [neg_neg, neg_neg] at hp
    have hnn : 0 ≤ p - q := by
      have hp := cc_add_le_add_right hqp (-q)
      rwa [add_neg_cancel, ← sub_eq_add_neg] at hp
    rw [ratAbs_sub_comm, ratAbs_of_nonneg hnn]
  | isFalse hnot =>
    rw [neg_neg, sub_self, add_zero]
    have hlt : -q < -p := cc_lt_of_not_le hnot
    have hpq : p ≤ q := by
      have hp := cc_neg_le_neg_rat (le_of_lt hlt)
      rwa [neg_neg, neg_neg] at hp
    have hnn : 0 ≤ q - p := by
      have hp := cc_add_le_add_right hpq (-p)
      rwa [add_neg_cancel, ← sub_eq_add_neg] at hp
    rw [ratAbs_of_nonneg hnn]

private theorem cc_min_interval_dist_le {x y t : CauchyReal}
    (hlo_t : ccRealMin x y ≤ᵣ t) (hty : t ≤ᵣ y) :
    realAbs (realSub t x) ≤ᵣ realAbs (realSub y x) := by
  intro k
  obtain ⟨N1, hN1⟩ := hlo_t (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hty (2 * k + 1)
  refine ⟨natMax N1 N2, fun n hn => ?_⟩
  have s1 := hN1 n (Nat.le_trans (le_natMax_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (le_natMax_right _ _) hn)
  change -(ratMax (-(x.seq n)) (-(y.seq n))) ≤ t.seq n + invSucc (2 * k + 1) at s1
  change t.seq n ≤ y.seq n + invSucc (2 * k + 1) at s2
  apply ratAbs_le_iff.mpr
  constructor
  · unfold ratMax at s1
    cases hdec : instDecidableLeFieldLeanRat (-(x.seq n)) (-(y.seq n)) with
    | isTrue _ =>
      rw [hdec] at s1
      dsimp only [] at s1
      rw [neg_neg] at s1
      have hy_ge : -(ratAbs (y.seq n - x.seq n)) ≤ y.seq n - x.seq n :=
        (ratAbs_le_iff.mp (le_refl (ratAbs (y.seq n - x.seq n)))).1
      have ht_ge : y.seq n - x.seq n ≤ (t.seq n - x.seq n) + invSucc (2 * k + 1) := by
        have hp := cc_add_le_add_right s1 (-(x.seq n))
        rwa [add_comm (t.seq n), add_assoc, ← sub_eq_add_neg (t.seq n),
             add_comm (invSucc (2 * k + 1)), ← sub_eq_add_neg (y.seq n)] at hp
      have hcomb := _root_.AxiomaticCircuits.m178_rat_le_trans hy_ge ht_ge
      have hp2 := cc_add_le_add_right hcomb (-(invSucc (2 * k + 1)))
      rw [add_assoc, add_neg_cancel, add_zero] at hp2
      have hk_le : -(ratAbs (y.seq n - x.seq n) + invSucc k) ≤
          -(ratAbs (y.seq n - x.seq n)) + -(invSucc (2 * k + 1)) := by
        rw [_root_.AxiomaticCircuits.shared_966_ct_neg_add_rev]
        exact _root_.AxiomaticCircuits.m178_rat_add_le_add_left
          (cc_neg_le_neg_rat (invSucc_le_invSucc (cc_le_two_mul_succ k))) _
      exact _root_.AxiomaticCircuits.m178_rat_le_trans hk_le hp2
    | isFalse _ =>
      rw [hdec] at s1
      dsimp only [] at s1
      rw [neg_neg] at s1
      have ht_ge : 0 ≤ (t.seq n - x.seq n) + invSucc (2 * k + 1) := by
        have hp := cc_add_le_add_right s1 (-(x.seq n))
        rwa [add_neg_cancel, add_comm (t.seq n), add_assoc,
             ← sub_eq_add_neg (t.seq n), add_comm (invSucc (2 * k + 1))] at hp
      have hp2 := cc_add_le_add_right ht_ge (-(invSucc (2 * k + 1)))
      rw [zero_add, add_assoc, add_neg_cancel, add_zero] at hp2
      have hk_le : -(ratAbs (y.seq n - x.seq n) + invSucc k) ≤ -(invSucc (2 * k + 1)) := by
        rw [_root_.AxiomaticCircuits.shared_966_ct_neg_add_rev]
        have h1 := _root_.AxiomaticCircuits.m178_rat_add_le_add (cc_neg_le_neg_rat (ratAbs_nonneg (y.seq n - x.seq n)))
          (cc_neg_le_neg_rat (invSucc_le_invSucc (cc_le_two_mul_succ k)))
        rwa [neg_zero, zero_add] at h1
      exact _root_.AxiomaticCircuits.m178_rat_le_trans hk_le hp2
  · have ht_le : t.seq n - x.seq n ≤ (y.seq n - x.seq n) + invSucc (2 * k + 1) := by
      have hp := cc_add_le_add_right s2 (-(x.seq n))
      rwa [← sub_eq_add_neg (t.seq n), add_comm (y.seq n) (invSucc (2 * k + 1)),
           add_assoc, ← sub_eq_add_neg (y.seq n), add_comm (invSucc (2 * k + 1))] at hp
    have hy_le : y.seq n - x.seq n ≤ ratAbs (y.seq n - x.seq n) := le_ratAbs_self _
    have hk_le : invSucc (2 * k + 1) ≤ invSucc k := invSucc_le_invSucc (cc_le_two_mul_succ k)
    exact _root_.AxiomaticCircuits.m178_rat_le_trans ht_le (_root_.AxiomaticCircuits.m178_rat_add_le_add hy_le hk_le)

private theorem cc_min_left_dist_le {x y t : CauchyReal}
    (hlo_t : ccRealMin x y ≤ᵣ t) (htx : t ≤ᵣ x) :
    realAbs (realSub t x) ≤ᵣ realAbs (realSub y x) := by
  have hnn : realZero ≤ᵣ realSub x t := realSub_nonneg_of_realLe htx
  have hle_lo : realSub x t ≤ᵣ realSub x (ccRealMin x y) := cc_realSub_le_sub_left x hlo_t
  have hlo_le_abs : realSub x (ccRealMin x y) ≤ᵣ realAbs (realSub y x) := by
    have hylo_nn : realZero ≤ᵣ realSub y (ccRealMin x y) :=
      realSub_nonneg_of_realLe (cc_realMin_le_right x y)
    have hsum_eq : realAdd (realSub y (ccRealMin x y)) (realSub x (ccRealMin x y)) ≈ᵣ
        realAbs (realSub y x) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => cc_rat_sub_min_sum (x.seq n) (y.seq n)
    exact realLe_congr (realZero_add _) hsum_eq
      (realAdd_le_add hylo_nn (realLe_refl _))
  exact realLe_congr
    (realEquiv_symm (realEquiv_trans (realAbs_sub_comm t x) (realAbs_of_nonneg hnn)))
    (realEquiv_refl _)
    (realLe_trans hle_lo hlo_le_abs)

/-- **Constructive Fundamental Theorem of Calculus, Part I (`ftc_part1_constructive`)**:
    For any `UniformlyContinuousOn f a c ω` (`hac : a ≤ᵣ c`), the indefinite integral
    `F(x) = ∫_a^{clamp_[a,c](x)} f(t) dt` is uniformly differentiable on `[a, c]` with
    derivative `f` and **exact modulus `ω`** (`HasUniformDeriv F f a c ω`), proved with
    zero trichotomy via the common constructive lower anchor `lo = min(x, y)`. -/
theorem ftc_part1_constructive
    {f : CauchyReal → CauchyReal} {a c : CauchyReal} {ω : Nat → Nat}
    (hac : a ≤ᵣ c) (hf : UniformlyContinuousOn f a c ω) :
    HasUniformDeriv (indefiniteIntegral f a c hac hf) f a c ω := by
  intro k x y hax hxc hay hyc hxy
  let lo := ccRealMin x y
  have halo : a ≤ᵣ lo := cc_le_realMin hax hay
  have hlox : lo ≤ᵣ x := cc_realMin_le_left x y
  have hloy : lo ≤ᵣ y := cc_realMin_le_right x y
  have hor_diff :
      realSub (indefiniteIntegral f a c hac hf y) (indefiniteIntegral f a c hac hf x) ≈ᵣ
      realSub
        (constructiveIntegral f lo y hloy (uniformlyContinuousOn_subinterval halo hyc hf))
        (constructiveIntegral f lo x hlox (uniformlyContinuousOn_subinterval halo hxc hf)) := by
    have h1 := orientedIntegral_eq_constructiveIntegral hac hf halo hloy hyc
    have h2 := orientedIntegral_eq_constructiveIntegral hac hf halo hlox hxc
    refine realEquiv_trans ?_ (realSub_congr h1 h2)
    exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      let Flo := (indefiniteIntegral f a c hac hf lo).seq n
      let Fx := (indefiniteIntegral f a c hac hf x).seq n
      let Fy := (indefiniteIntegral f a c hac hf y).seq n
      change Fy - Fx = (Fy - Flo) - (Fx - Flo)
      rw [sub_eq_add_neg (Fy - Flo) (Fx - Flo), sub_eq_add_neg Fy Flo, sub_eq_add_neg Fx Flo,
          _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, add_assoc Fy (-Flo) (-Fx + Flo),
          add_comm (-Fx) Flo, ← add_assoc (-Flo) Flo (-Fx), neg_add_cancel, zero_add,
          ← sub_eq_add_neg]
  let g : CauchyReal → CauchyReal := fun t => realSub (f t) (f x)
  have hg_uc : UniformlyContinuousOn g a c ω := by
    intro j u v hau huc hav hvc huv
    have hre : realSub (g v) (g u) ≈ᵣ realSub (f v) (f u) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
        change ((f v).seq n - (f x).seq n) - ((f u).seq n - (f x).seq n) = (f v).seq n - (f u).seq n
        rw [sub_eq_add_neg ((f v).seq n - (f x).seq n), sub_eq_add_neg ((f v).seq n),
            sub_eq_add_neg ((f u).seq n), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg,
            add_assoc ((f v).seq n) (-(f x).seq n),
            add_comm (-(f u).seq n) ((f x).seq n),
            ← add_assoc (-(f x).seq n) ((f x).seq n) (-(f u).seq n),
            neg_add_cancel, zero_add, ← sub_eq_add_neg]
    exact realLe_congr (realEquiv_symm (realAbs_congr hre)) (realEquiv_refl _)
      (hf j u v hau huc hav hvc huv)
  have hlin_y :
      realMul (f x) (realSub y lo) ≈ᵣ
      constructiveIntegral (fun _ => f x) lo y hloy (const_uniformlyContinuousOn (f x) lo y) :=
    realEquiv_symm (constructiveIntegral_const (f x) lo y hloy)
  have hlin_x :
      realMul (f x) (realSub x lo) ≈ᵣ
      constructiveIntegral (fun _ => f x) lo x hlox (const_uniformlyContinuousOn (f x) lo x) :=
    realEquiv_symm (constructiveIntegral_const (f x) lo x hlox)
  have hfx_yx :
      realMul (f x) (realSub y x) ≈ᵣ
      realSub (realMul (f x) (realSub y lo)) (realMul (f x) (realSub x lo)) :=
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      let fxn := (f x).seq n
      let xn := x.seq n
      let yn := y.seq n
      let lon := lo.seq n
      change fxn * (yn - xn) = fxn * (yn - lon) - fxn * (xn - lon)
      rw [← cc_mul_sub_expand]
      have hsub : (yn - lon) - (xn - lon) = yn - xn := by
        rw [sub_eq_add_neg (yn - lon), sub_eq_add_neg yn lon, sub_eq_add_neg xn lon,
            _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, add_assoc yn (-lon) (-xn + lon),
            add_comm (-xn) lon, ← add_assoc (-lon) lon (-xn), neg_add_cancel, zero_add,
            ← sub_eq_add_neg]
      rw [hsub]
  have hrem_eq :
      realSub
        (realSub (indefiniteIntegral f a c hac hf y) (indefiniteIntegral f a c hac hf x))
        (realMul (f x) (realSub y x)) ≈ᵣ
      realSub
        (constructiveIntegral g lo y hloy (uniformlyContinuousOn_subinterval halo hyc hg_uc))
        (constructiveIntegral g lo x hlox (uniformlyContinuousOn_subinterval halo hxc hg_uc)) := by
    have hsub_y := constructiveIntegral_sub hloy
      (uniformlyContinuousOn_subinterval halo hyc hf)
      (const_uniformlyContinuousOn (f x) lo y)
      (uniformlyContinuousOn_subinterval halo hyc hg_uc)
    have hsub_x := constructiveIntegral_sub hlox
      (uniformlyContinuousOn_subinterval halo hxc hf)
      (const_uniformlyContinuousOn (f x) lo x)
      (uniformlyContinuousOn_subinterval halo hxc hg_uc)
    refine realEquiv_trans (realSub_congr hor_diff (realEquiv_trans hfx_yx (realSub_congr hlin_y hlin_x))) ?_
    refine realEquiv_trans ?_ (realSub_congr (realEquiv_symm hsub_y) (realEquiv_symm hsub_x))
    exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      let Iy := (constructiveIntegral f lo y hloy (uniformlyContinuousOn_subinterval halo hyc hf)).seq n
      let Ix := (constructiveIntegral f lo x hlox (uniformlyContinuousOn_subinterval halo hxc hf)).seq n
      let Cy := (constructiveIntegral (fun _ => f x) lo y hloy (const_uniformlyContinuousOn (f x) lo y)).seq n
      let Cx := (constructiveIntegral (fun _ => f x) lo x hlox (const_uniformlyContinuousOn (f x) lo x)).seq n
      change (Iy - Ix) - (Cy - Cx) = (Iy - Cy) - (Ix - Cx)
      rw [sub_eq_add_neg (Iy - Ix) (Cy - Cx), sub_eq_add_neg Iy Ix, sub_eq_add_neg Cy Cx,
          _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, add_add_add_comm Iy (-Ix) (-Cy) Cx,
          ← sub_eq_add_neg Iy Cy, add_comm (-Ix) Cx, ← sub_eq_add_neg Cx Ix]
      have hneg_ix : -(Ix - Cx) = Cx - Ix := cc_ring_neg_sub Ix Cx
      rw [sub_eq_add_neg (Iy - Cy) (Ix - Cx), hneg_ix]
  have hgy_bd : ∀ t, lo ≤ᵣ t → t ≤ᵣ y → realAbs (g t) ≤ᵣ realOfRat (invSucc k) := by
    intro t hlot hty
    have hdist := realLe_trans (cc_min_interval_dist_le hlot hty) hxy
    exact hf k x t hax hxc (realLe_trans halo hlot) (realLe_trans hty hyc) hdist
  have hgx_bd : ∀ t, lo ≤ᵣ t → t ≤ᵣ x → realAbs (g t) ≤ᵣ realOfRat (invSucc k) := by
    intro t hlot htx
    have hdist := realLe_trans (cc_min_left_dist_le hlot htx) hxy
    exact hf k x t hax hxc (realLe_trans halo hlot) (realLe_trans htx hxc) hdist
  have hint_y := constructiveIntegral_abs_le hloy
    (uniformlyContinuousOn_subinterval halo hyc hg_uc) hgy_bd
  have hint_x := constructiveIntegral_abs_le hlox
    (uniformlyContinuousOn_subinterval halo hxc hg_uc) hgx_bd
  have hsum_ylo_xlo :
      realAdd (realMul (realOfRat (invSucc k)) (realSub y lo))
              (realMul (realOfRat (invSucc k)) (realSub x lo)) ≈ᵣ
      realMul (realOfRat (invSucc k)) (realAbs (realSub y x)) :=
    realEquiv_trans (realEquiv_symm (realLeft_distrib _ _ _))
      (realMul_congr (realEquiv_refl _)
        (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => cc_rat_sub_min_sum (x.seq n) (y.seq n)))
  have htri :
      realAbs (realSub
        (constructiveIntegral g lo y hloy (uniformlyContinuousOn_subinterval halo hyc hg_uc))
        (constructiveIntegral g lo x hlox (uniformlyContinuousOn_subinterval halo hxc hg_uc))) ≤ᵣ
      realAdd
        (realAbs (constructiveIntegral g lo y hloy (uniformlyContinuousOn_subinterval halo hyc hg_uc)))
        (realAbs (constructiveIntegral g lo x hlox (uniformlyContinuousOn_subinterval halo hxc hg_uc))) :=
    realLe_congr (realEquiv_refl _)
      (realAdd_congr (realEquiv_refl _) (realAbs_neg _))
      (realAbs_add_le _ (realNeg _))
  exact realLe_congr (realEquiv_symm (realAbs_congr hrem_eq)) hsum_ylo_xlo
    (realLe_trans htri (realAdd_le_add hint_y hint_x))

/-! ### Bishop–Bridges Proposition 5.4: Automatic Derivative Uniform Continuity & Bound-Free Calculus -/

/-- Explicit computable modulus of uniform continuity for `f'` derived solely from
    `HasUniformDeriv f f' a b ω` on any non-degenerate interval `hab_pos : RealPos (realSub b a)`. -/
def derivUniformModulus {a b : CauchyReal} (hab_pos : RealPos (realSub b a))
    (ω : Nat → Nat) (k : Nat) : Nat :=
  natMax (4 * (hab_pos.idx + 1) - 1) (2 * ω (4 * k + 3) + 1)

/-- **Bishop–Bridges Proposition 5.4 (`hasUniformDeriv_imp_deriv_uniformlyContinuousOn`)**:
    Every uniformly differentiable function `HasUniformDeriv f f' a b ω` on a non-degenerate
    compact interval (`RealPos (realSub b a)`) automatically has a `UniformlyContinuousOn`
    derivative `f'` on `[a, b]` with explicit modulus `derivUniformModulus hab_pos ω`. -/
theorem hasUniformDeriv_imp_deriv_uniformlyContinuousOn
    {f f' : CauchyReal → CauchyReal} {a b : CauchyReal} {ω : Nat → Nat}
    (hab_pos : RealPos (realSub b a))
    (hd : HasUniformDeriv f f' a b ω) :
    UniformlyContinuousOn f' a b (derivUniformModulus hab_pos ω) := by
  intro k x y hax hxb hay hyb hxy
  let k4 := 4 * k + 3
  let m := derivUniformModulus hab_pos ω k
  let d := invSucc m
  let r4 := 4 * (hab_pos.idx + 1) - 1
  let r8 := 8 * (hab_pos.idx + 1) - 1
  have hr8_eq : r8 = 2 * r4 + 1 := by
    have hp : 1 ≤ 4 * (hab_pos.idx + 1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
    calc 8 * (hab_pos.idx + 1) - 1
      _ = 2 * (4 * (hab_pos.idx + 1)) - 1 := by
          rw [← _root_.FieldLean.Core.uNat_mul_assoc_aux 2 4 (hab_pos.idx + 1)]
      _ = 2 * (r4 + 1) - 1 := by rw [_root_.AxiomaticCircuits.nat_sub_add_cancel hp]
      _ = 2 * r4 + 1 := by rw [Nat.mul_add, Nat.mul_one]; rfl
  have hd_le_2r8 : d ≤ invSucc r8 + invSucc r8 := by
    rw [hr8_eq, invSucc_add_invSucc_eq r4]
    exact invSucc_le_invSucc (le_natMax_left _ _)
  have h8_r8 : ratNatCast 8 * invSucc r8 = invSucc hab_pos.idx := by
    have hp : 1 ≤ 8 * (hab_pos.idx + 1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
    rw [invSucc_eq_inv r8, _root_.AxiomaticCircuits.nat_sub_add_cancel hp, ratNatCast_mul 8 (hab_pos.idx + 1),
        cc_mul_inv_cancel_left (ratNatCast_ne_zero 7) (ratNatCast_ne_zero hab_pos.idx),
        ← invSucc_eq_inv hab_pos.idx]
  let N₀ := natMax4 hab_pos.start (a.mod r8) (b.mod r8) (x.mod r8)
  have hba0 : invSucc hab_pos.idx ≤ b.seq N₀ - a.seq N₀ :=
    hab_pos.bound N₀ (le_natMax4_1 _ _ _ _)
  rw [← h8_r8] at hba0
  have hz_exists :
      (a ≤ᵣ realAdd x (realOfRat d) ∧ realAdd x (realOfRat d) ≤ᵣ b) ∨
      (a ≤ᵣ realSub x (realOfRat d) ∧ realSub x (realOfRat d) ≤ᵣ b) := by
    cases instDecidableLeFieldLeanRat (x.seq N₀ - a.seq N₀) (b.seq N₀ - x.seq N₀) with
    | isTrue hmid =>
      refine Or.inl ⟨realLe_trans hax (by
        intro j; refine ⟨0, fun n _ => ?_⟩
        change x.seq n ≤ (x.seq n + d) + invSucc j
        rw [add_assoc]
        have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (_root_.AxiomaticCircuits.m178_rat_add_le_add (invSucc_nonneg m) (invSucc_nonneg j)) (x.seq n)
        rwa [add_zero, add_zero] at hp), ?_⟩
      intro j
      refine ⟨N₀, fun n hn => ?_⟩
      have h2bx : ratNatCast 8 * invSucc r8 ≤ (b.seq N₀ - x.seq N₀) + (b.seq N₀ - x.seq N₀) := by
        have hsum : (x.seq N₀ - a.seq N₀) + (b.seq N₀ - x.seq N₀) = b.seq N₀ - a.seq N₀ := by
          rw [add_comm (x.seq N₀ - a.seq N₀), _root_.AxiomaticCircuits.shared_503_ct_telescope]
        exact _root_.AxiomaticCircuits.m178_rat_le_trans hba0 (by rw [← hsum]; exact cc_add_le_add_right hmid _)
      have h4bx : ratNatCast 4 * invSucc r8 ≤ b.seq N₀ - x.seq N₀ := by
        have htwo : (b.seq N₀ - x.seq N₀) + (b.seq N₀ - x.seq N₀) =
            ratNatCast 2 * (b.seq N₀ - x.seq N₀) := by
          have h2 : ratNatCast 2 = (1 : FieldLeanRat) + 1 := by
            rw [show (2 : Nat) = 1 + 1 by rfl, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one]
          rw [h2, add_mul, one_mul]
        have h8 : ratNatCast 8 = ratNatCast 2 * ratNatCast 4 := by
          rw [← ratNatCast_mul]
        rw [htwo, h8, mul_assoc] at h2bx
        have hm1 := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left h2bx (le_of_lt (inv_pos (ratNatCast_pos 1)))
        change inv (ratNatCast 2) * (ratNatCast 2 * (ratNatCast 4 * invSucc r8)) ≤
               inv (ratNatCast 2) * (ratNatCast 2 * (b.seq N₀ - x.seq N₀)) at hm1
        rw [← mul_assoc, inv_mul_cancel (ratNatCast_ne_zero 1), one_mul, ← mul_assoc, inv_mul_cancel (ratNatCast_ne_zero 1), one_mul] at hm1
        exact hm1
      have hbn : ratAbs (b.seq N₀ - b.seq n) ≤ invSucc r8 :=
        b.cauchy r8 N₀ n (le_natMax4_3 _ _ _ _) (Nat.le_trans (le_natMax4_3 _ _ _ _) hn)
      have hxn : ratAbs (x.seq n - x.seq N₀) ≤ invSucc r8 :=
        x.cauchy r8 n N₀ (Nat.le_trans (le_natMax4_4 _ _ _ _) hn) (le_natMax4_4 _ _ _ _)
      have hbx_n : invSucc r8 + invSucc r8 ≤ b.seq n - x.seq n := by
        have h4_split : ratNatCast 4 * invSucc r8 =
            ((invSucc r8 + invSucc r8) + invSucc r8) + invSucc r8 := by
          have h4 : ratNatCast 4 = ((1 : FieldLeanRat) + 1 + 1) + 1 := by
            rw [show (4 : Nat) = 1 + 1 + 1 + 1 by rfl,
                ratNatCast_add, ratNatCast_add, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one]
          rw [h4, add_mul, add_mul, add_mul, one_mul]
        rw [h4_split] at h4bx
        have hb_lo : b.seq N₀ - b.seq n ≤ invSucc r8 := (ratAbs_le_iff.mp hbn).2
        have hx_lo : x.seq n - x.seq N₀ ≤ invSucc r8 := (ratAbs_le_iff.mp hxn).2
        have hdecomp := cc_four_diff_ident (b.seq N₀) (x.seq N₀) (b.seq n) (x.seq n)
        rw [hdecomp] at h4bx
        have hstep1 := _root_.AxiomaticCircuits.m178_rat_le_trans h4bx
          (_root_.AxiomaticCircuits.m178_rat_add_le_add_left (_root_.AxiomaticCircuits.m178_rat_add_le_add hb_lo hx_lo) (b.seq n - x.seq n))
        have hstep2 := cc_add_le_add_right hstep1 (-(invSucc r8 + invSucc r8))
        rw [add_assoc (invSucc r8 + invSucc r8) (invSucc r8) (invSucc r8),
            add_assoc (invSucc r8 + invSucc r8) (invSucc r8 + invSucc r8),
            add_neg_cancel, add_zero,
            add_assoc (b.seq n - x.seq n), add_neg_cancel, add_zero] at hstep2
        exact hstep2
      have hd_le_bx : d ≤ b.seq n - x.seq n := _root_.AxiomaticCircuits.m178_rat_le_trans hd_le_2r8 hbx_n
      have hp1 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left hd_le_bx (x.seq n)
      rw [add_comm (x.seq n) (b.seq n - x.seq n), sub_add_cancel] at hp1
      have hp2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (b.seq n)
      rw [add_zero] at hp2
      exact _root_.AxiomaticCircuits.m178_rat_le_trans hp1 hp2
    | isFalse hnot =>
      have hmid : b.seq N₀ - x.seq N₀ ≤ x.seq N₀ - a.seq N₀ := le_of_lt (cc_lt_of_not_le hnot)
      refine Or.inr ⟨?_, realLe_trans (by
        intro j; refine ⟨0, fun n _ => ?_⟩
        change x.seq n - d ≤ x.seq n + invSucc j
        rw [sub_eq_add_neg]
        exact _root_.AxiomaticCircuits.m178_rat_add_le_add_left
          (_root_.AxiomaticCircuits.m178_rat_le_trans (by
            have hn0 := cc_neg_le_neg_rat (invSucc_nonneg m)
            rwa [neg_zero] at hn0) (invSucc_nonneg j)) (x.seq n)) hxb⟩
      intro j
      refine ⟨N₀, fun n hn => ?_⟩
      have h2xa : ratNatCast 8 * invSucc r8 ≤ (x.seq N₀ - a.seq N₀) + (x.seq N₀ - a.seq N₀) := by
        have hsum : (x.seq N₀ - a.seq N₀) + (b.seq N₀ - x.seq N₀) = b.seq N₀ - a.seq N₀ := by
          rw [add_comm (x.seq N₀ - a.seq N₀), _root_.AxiomaticCircuits.shared_503_ct_telescope]
        exact _root_.AxiomaticCircuits.m178_rat_le_trans hba0 (by rw [← hsum]; exact _root_.AxiomaticCircuits.m178_rat_add_le_add_left hmid _)
      have h4xa : ratNatCast 4 * invSucc r8 ≤ x.seq N₀ - a.seq N₀ := by
        have htwo : (x.seq N₀ - a.seq N₀) + (x.seq N₀ - a.seq N₀) =
            ratNatCast 2 * (x.seq N₀ - a.seq N₀) := by
          have h2 : ratNatCast 2 = (1 : FieldLeanRat) + 1 := by
            rw [show (2 : Nat) = 1 + 1 by rfl, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one]
          rw [h2, add_mul, one_mul]
        have h8 : ratNatCast 8 = ratNatCast 2 * ratNatCast 4 := by
          rw [← ratNatCast_mul]
        rw [htwo, h8, mul_assoc] at h2xa
        have hm1 := _root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left h2xa (le_of_lt (inv_pos (ratNatCast_pos 1)))
        change inv (ratNatCast 2) * (ratNatCast 2 * (ratNatCast 4 * invSucc r8)) ≤
               inv (ratNatCast 2) * (ratNatCast 2 * (x.seq N₀ - a.seq N₀)) at hm1
        rw [← mul_assoc, inv_mul_cancel (ratNatCast_ne_zero 1), one_mul, ← mul_assoc, inv_mul_cancel (ratNatCast_ne_zero 1), one_mul] at hm1
        exact hm1
      have han : ratAbs (a.seq n - a.seq N₀) ≤ invSucc r8 :=
        a.cauchy r8 n N₀ (Nat.le_trans (le_natMax4_2 _ _ _ _) hn) (le_natMax4_2 _ _ _ _)
      have hxn : ratAbs (x.seq N₀ - x.seq n) ≤ invSucc r8 :=
        x.cauchy r8 N₀ n (le_natMax4_4 _ _ _ _) (Nat.le_trans (le_natMax4_4 _ _ _ _) hn)
      have hxa_n : invSucc r8 + invSucc r8 ≤ x.seq n - a.seq n := by
        have h4_split : ratNatCast 4 * invSucc r8 =
            ((invSucc r8 + invSucc r8) + invSucc r8) + invSucc r8 := by
          have h4 : ratNatCast 4 = ((1 : FieldLeanRat) + 1 + 1) + 1 := by
            rw [show (4 : Nat) = 1 + 1 + 1 + 1 by rfl,
                ratNatCast_add, ratNatCast_add, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one]
          rw [h4, add_mul, add_mul, add_mul, one_mul]
        rw [h4_split] at h4xa
        have hx_lo : x.seq N₀ - x.seq n ≤ invSucc r8 := (ratAbs_le_iff.mp hxn).2
        have ha_lo : a.seq n - a.seq N₀ ≤ invSucc r8 := (ratAbs_le_iff.mp han).2
        have hdecomp := cc_four_diff_ident (x.seq N₀) (a.seq N₀) (x.seq n) (a.seq n)
        rw [hdecomp] at h4xa
        have hstep1 := _root_.AxiomaticCircuits.m178_rat_le_trans h4xa
          (_root_.AxiomaticCircuits.m178_rat_add_le_add_left (_root_.AxiomaticCircuits.m178_rat_add_le_add hx_lo ha_lo) (x.seq n - a.seq n))
        have hstep2 := cc_add_le_add_right hstep1 (-(invSucc r8 + invSucc r8))
        rw [add_assoc (invSucc r8 + invSucc r8) (invSucc r8) (invSucc r8),
            add_assoc (invSucc r8 + invSucc r8) (invSucc r8 + invSucc r8),
            add_neg_cancel, add_zero,
            add_assoc (x.seq n - a.seq n), add_neg_cancel, add_zero] at hstep2
        exact hstep2
      have hd_le_xa : d ≤ x.seq n - a.seq n := _root_.AxiomaticCircuits.m178_rat_le_trans hd_le_2r8 hxa_n
      have hp1 := cc_add_le_add_right (_root_.AxiomaticCircuits.m178_rat_add_le_add_left hd_le_xa (a.seq n)) (-d)
      rw [add_comm (a.seq n) (x.seq n - a.seq n), sub_add_cancel,
          add_assoc (a.seq n) d (-d), add_neg_cancel, add_zero, ← sub_eq_add_neg] at hp1
      have hp2 := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (x.seq n - d)
      rw [add_zero] at hp2
      exact _root_.AxiomaticCircuits.m178_rat_le_trans hp1 hp2
  have hfinish : ∀ z : CauchyReal, a ≤ᵣ z → z ≤ᵣ b →
      realAbs (realSub z x) ≈ᵣ realOfRat d →
      realAbs (realSub (f' y) (f' x)) ≤ᵣ realOfRat (invSucc k) := by
    intro z haz hzb hzx_abs
    have hm_ge_2w : 2 * ω k4 + 1 ≤ m := le_natMax_right _ _
    have hd_le_w : realOfRat d ≤ᵣ realOfRat (invSucc (ω k4)) :=
      realOfRat_invSucc_le (Nat.le_trans (cc_le_two_mul_succ (ω k4)) hm_ge_2w)
    have h2d_le_w : realAdd (realOfRat d) (realOfRat d) ≤ᵣ realOfRat (invSucc (ω k4)) :=
      realLe_congr (realEquiv_refl _) (realOfRat_invSucc_half_add (ω k4))
        (realAdd_le_add (realOfRat_invSucc_le hm_ge_2w) (realOfRat_invSucc_le hm_ge_2w))
    have hzx_w : realAbs (realSub z x) ≤ᵣ realOfRat (invSucc (ω k4)) :=
      realLe_congr (realEquiv_symm hzx_abs) (realEquiv_refl _) hd_le_w
    have hzy_2d : realAbs (realSub z y) ≤ᵣ realAdd (realOfRat d) (realOfRat d) :=
      realLe_trans (realAbs_sub_le z x y)
        (realAdd_le_add (realLe_of_equiv hzx_abs)
          (realLe_congr (realAbs_sub_comm y x) (realEquiv_refl _) hxy))
    have hzy_w : realAbs (realSub z y) ≤ᵣ realOfRat (invSucc (ω k4)) :=
      realLe_trans hzy_2d h2d_le_w
    have hxy_w : realAbs (realSub x y) ≤ᵣ realOfRat (invSucc (ω k4)) :=
      realLe_trans (realLe_congr (realAbs_sub_comm y x) (realEquiv_refl _) hxy) hd_le_w
    have hA := hd k4 x z hax hxb haz hzb hzx_w
    have hB := hd k4 y z hay hyb haz hzb hzy_w
    have hC := hd k4 y x hay hyb hax hxb hxy_w
    have h3ident :
        realMul (realSub (f' y) (f' x)) (realSub z x) ≈ᵣ
        realAdd
          (realSub
            (realSub (realSub (f z) (f x)) (realMul (f' x) (realSub z x)))
            (realSub (realSub (f z) (f y)) (realMul (f' y) (realSub z y))))
          (realSub (realSub (f x) (f y)) (realMul (f' y) (realSub x y))) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
        let fz := (f z).seq n; let fx := (f x).seq n; let fy := (f y).seq n
        let dfx := (f' x).seq n; let dfy := (f' y).seq n
        let zx := z.seq n - x.seq n; let zy := z.seq n - y.seq n; let xy := x.seq n - y.seq n
        change (dfy - dfx) * zx = (((fz - fx) - dfx * zx) - ((fz - fy) - dfy * zy)) + ((fx - fy) - dfy * xy)
        have hzy_xy : zy - xy = zx := by
          change (z.seq n - y.seq n) - (x.seq n - y.seq n) = z.seq n - x.seq n
          rw [sub_eq_add_neg (z.seq n - y.seq n), sub_eq_add_neg (z.seq n), sub_eq_add_neg (x.seq n),
              _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, add_assoc (z.seq n) (-(y.seq n)),
              add_comm (-(x.seq n)) (y.seq n), ← add_assoc (-(y.seq n)) (y.seq n),
              neg_add_cancel, zero_add, ← sub_eq_add_neg]
        have hBC : (-((fz - fy) - dfy * zy)) + ((fx - fy) - dfy * xy) = -(fz - fx) + dfy * zx := by
          rw [← hzy_xy, cc_mul_sub_expand dfy zy xy,
              sub_eq_add_neg (fz - fy) (dfy * zy), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg,
              sub_eq_add_neg (fx - fy) (dfy * xy),
              sub_eq_add_neg (dfy * zy) (dfy * xy),
              add_add_add_comm (-(fz - fy)) (dfy * zy) (fx - fy) (-(dfy * xy))]
          have hf_cancel : -(fz - fy) + (fx - fy) = -(fz - fx) := by
            rw [cc_ring_neg_sub fz fy, cc_ring_neg_sub fz fx,
                add_comm (fy - fz) (fx - fy), _root_.AxiomaticCircuits.shared_503_ct_telescope fx fy fz]
          rw [hf_cancel]
        rw [sub_eq_add_neg ((fz - fx) - dfx * zx), add_assoc ((fz - fx) - dfx * zx), hBC,
            sub_eq_add_neg (fz - fx) (dfx * zx),
            add_comm (fz - fx) (-(dfx * zx)),
            add_assoc (-(dfx * zx)) (fz - fx) (-(fz - fx) + dfy * zx),
            ← add_assoc (fz - fx) (-(fz - fx)) (dfy * zx),
            add_neg_cancel, zero_add,
            add_comm (-(dfx * zx)) (dfy * zx), ← sub_eq_add_neg, ← cc_sub_mul_expand]
    have hprod_bd :
        realAbs (realMul (realSub (f' y) (f' x)) (realSub z x)) ≤ᵣ
        realMul (realOfRat (invSucc k)) (realOfRat d) := by
      have hA' : realAbs (realSub (realSub (f z) (f x)) (realMul (f' x) (realSub z x))) ≤ᵣ
          realMul (realOfRat (invSucc k4)) (realOfRat d) :=
        realLe_congr (realEquiv_refl _) (realMul_congr (realEquiv_refl _) hzx_abs) hA
      have hB' : realAbs (realSub (realSub (f z) (f y)) (realMul (f' y) (realSub z y))) ≤ᵣ
          realMul (realOfRat (invSucc k4)) (realAdd (realOfRat d) (realOfRat d)) :=
        realLe_trans hB (realMul_le_mul_of_nonneg_left (realOfRat_invSucc_nonneg k4) hzy_2d)
      have hC' : realAbs (realSub (realSub (f x) (f y)) (realMul (f' y) (realSub x y))) ≤ᵣ
          realMul (realOfRat (invSucc k4)) (realOfRat d) :=
        realLe_trans hC
          (realMul_le_mul_of_nonneg_left (realOfRat_invSucc_nonneg k4)
            (realLe_congr (realAbs_sub_comm y x) (realEquiv_refl _) hxy))
      have h4sum :
          realAdd
            (realAdd
              (realMul (realOfRat (invSucc k4)) (realOfRat d))
              (realMul (realOfRat (invSucc k4)) (realAdd (realOfRat d) (realOfRat d))))
            (realMul (realOfRat (invSucc k4)) (realOfRat d)) ≈ᵣ
          realMul (realOfRat (invSucc k)) (realOfRat d) :=
        _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun _ => by
          change (invSucc k4 * d + invSucc k4 * (d + d)) + invSucc k4 * d = invSucc k * d
          rw [mul_add (invSucc k4) d d, ← add_mul, ← add_mul, ← add_mul,
              ← add_assoc (invSucc k4) (invSucc k4) (invSucc k4), invSucc_add4_eq k]
      have htri3 :
          realAbs (realAdd
            (realSub
              (realSub (realSub (f z) (f x)) (realMul (f' x) (realSub z x)))
              (realSub (realSub (f z) (f y)) (realMul (f' y) (realSub z y))))
            (realSub (realSub (f x) (f y)) (realMul (f' y) (realSub x y)))) ≤ᵣ
          realAdd
            (realAdd
              (realAbs (realSub (realSub (f z) (f x)) (realMul (f' x) (realSub z x))))
              (realAbs (realSub (realSub (f z) (f y)) (realMul (f' y) (realSub z y)))))
            (realAbs (realSub (realSub (f x) (f y)) (realMul (f' y) (realSub x y)))) :=
        realLe_trans (realAbs_add_le _ _)
          (realAdd_le_add
            (realLe_congr (realEquiv_refl _) (realAdd_congr (realEquiv_refl _) (realAbs_neg _))
              (realAbs_add_le _ (realNeg _)))
            (realLe_refl _))
      exact realLe_congr (realEquiv_refl _) h4sum
        (realLe_trans (realLe_of_equiv (realAbs_congr h3ident))
          (realLe_trans htri3 (realAdd_le_add (realAdd_le_add hA' hB') hC')))
    have hmul_m1 := realMul_le_mul_of_nonneg_right (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg (m + 1)) hprod_bd
    have hlhs_cancel :
        realMul (realAbs (realMul (realSub (f' y) (f' x)) (realSub z x))) (realOfNat (m + 1)) ≈ᵣ
        realAbs (realSub (f' y) (f' x)) :=
      realEquiv_trans
        (realMul_congr
          (realEquiv_trans (realAbs_mul _ _) (realMul_congr (realEquiv_refl _) hzx_abs))
          (realEquiv_refl _))
        (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
          change (ratAbs ((f' y).seq n - (f' x).seq n) * invSucc m) * ratNatCast (m + 1) =
                 ratAbs ((f' y).seq n - (f' x).seq n)
          rw [mul_assoc, mul_comm (invSucc m), invSucc_eq_inv m,
              mul_inv_cancel (ratNatCast_ne_zero m), mul_one])
    have hrhs_cancel :
        realMul (realMul (realOfRat (invSucc k)) (realOfRat d)) (realOfNat (m + 1)) ≈ᵣ
        realOfRat (invSucc k) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun _ => by
        change (invSucc k * invSucc m) * ratNatCast (m + 1) = invSucc k
        rw [mul_assoc, mul_comm (invSucc m), invSucc_eq_inv m,
            mul_inv_cancel (ratNatCast_ne_zero m), mul_one]
    exact realLe_congr hlhs_cancel hrhs_cancel hmul_m1
  cases hz_exists with
  | inl hplus =>
    refine hfinish (realAdd x (realOfRat d)) hplus.1 hplus.2 ?_
    exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      change ratAbs ((x.seq n + invSucc m) - x.seq n) = invSucc m
      rw [add_comm (x.seq n), sub_eq_add_neg (invSucc m + x.seq n), add_assoc,
          add_neg_cancel, add_zero, ratAbs_of_nonneg (invSucc_nonneg m)]
  | inr hminus =>
    refine hfinish (realSub x (realOfRat d)) hminus.1 hminus.2 ?_
    exact _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      change ratAbs ((x.seq n - invSucc m) - x.seq n) = invSucc m
      have hsub : (x.seq n - invSucc m) - x.seq n = -(invSucc m) := by
        rw [sub_eq_add_neg (x.seq n - invSucc m), sub_eq_add_neg (x.seq n),
            add_comm (x.seq n) (-(invSucc m)), add_assoc, add_neg_cancel, add_zero]
      rw [hsub, ratAbs_neg, ratAbs_of_nonneg (invSucc_nonneg m)]

/-- Every `HasUniformDeriv` function on a non-degenerate compact interval `[a, b]` is automatically
    `UniformlyContinuousOn` `[a, b]` without assuming an external derivative bound. -/
theorem hasUniformDeriv_imp_uniformlyContinuousOn
    {f f' : CauchyReal → CauchyReal} {a b : CauchyReal} {ω : Nat → Nat}
    (hab_pos : RealPos (realSub b a))
    (hd : HasUniformDeriv f f' a b ω) :
    let Mf := ucBound f' a b (derivUniformModulus hab_pos ω)
    UniformlyContinuousOn f a b (fun k => natMax (ω 0) ((Mf + 1) * (k + 1) - 1)) := by
  intro Mf k x y hax hxb hay hyb hxy
  have hf'_uc := hasUniformDeriv_imp_deriv_uniformlyContinuousOn hab_pos hd
  have hf'_bd : ∀ u, a ≤ᵣ u → u ≤ᵣ b → realAbs (f' u) ≤ᵣ realOfNat Mf :=
    fun _ hau hub => uniformlyContinuousOn_bounded hf'_uc hau hub
  have hlip := hasUniformDeriv_lipschitz_of_bound hd hf'_bd hax hxb hay hyb
    (realLe_trans hxy (realOfRat_invSucc_le (le_natMax_left _ _)))
  exact realLe_congr (realEquiv_refl _)
    (realOfNat_mul_invSucc_cancel (Mf + 1) (Nat.succ_pos Mf) k)
    (realLe_trans hlip
      (realMul_le_mul_of_nonneg_left (_root_.AxiomaticCircuits.shared_161_realOfNat_nonneg (Mf + 1))
        (realLe_trans hxy (realOfRat_invSucc_le (le_natMax_right _ _)))))

/-- Automatic computable uniform `Nat` bounds on BOTH `|f x|` and `|f' x|` on `[a, b]`
    from `HasUniformDeriv f f' a b ω` on any non-degenerate interval `RealPos (realSub b a)`. -/
theorem hasUniformDeriv_bounded
    {f f' : CauchyReal → CauchyReal} {a b : CauchyReal} {ω : Nat → Nat}
    (hab_pos : RealPos (realSub b a))
    (hd : HasUniformDeriv f f' a b ω)
    {x : CauchyReal} (hax : a ≤ᵣ x) (hxb : x ≤ᵣ b) :
    let Mf' := ucBound f' a b (derivUniformModulus hab_pos ω)
    let Bf := ucBound f a b (fun k => natMax (ω 0) ((Mf' + 1) * (k + 1) - 1))
    realAbs (f x) ≤ᵣ realOfNat Bf ∧ realAbs (f' x) ≤ᵣ realOfNat Mf' := by
  intro Mf' Bf
  exact ⟨uniformlyContinuousOn_bounded (hasUniformDeriv_imp_uniformlyContinuousOn hab_pos hd) hax hxb,
         uniformlyContinuousOn_bounded (hasUniformDeriv_imp_deriv_uniformlyContinuousOn hab_pos hd) hax hxb⟩

/-- **Derivative-Continuity-Free FTC Part II (`ftc_constructive_of_pos`)**:
    On any non-degenerate compact interval (`hab : a ≤ᵣ b`, `hab_pos : RealPos (realSub b a)`),
    `HasUniformDeriv f f' a b ωd` alone suffices to integrate `f'` and conclude
    `∫_a^b f'(t) dt ≈ᵣ f(b) - f(a)` without passing a separate `UniformlyContinuousOn f'` proof. -/
theorem ftc_constructive_of_pos
    {f f' : CauchyReal → CauchyReal} {a b : CauchyReal} {ωd : Nat → Nat}
    (hab : a ≤ᵣ b) (hab_pos : RealPos (realSub b a))
    (hd : HasUniformDeriv f f' a b ωd) :
    constructiveIntegral f' a b hab
      (hasUniformDeriv_imp_deriv_uniformlyContinuousOn hab_pos hd) ≈ᵣ
    realSub (f b) (f a) :=
  ftc_constructive hab hd (hasUniformDeriv_imp_deriv_uniformlyContinuousOn hab_pos hd)

/-- **Bound-Free Product Rule (`hasUniformDeriv_mul_auto`)**:
    `(f · g)' = f' · g + f · g'` on `[a, b]` (`RealPos (realSub b a)`) with zero manual `Nat` bounds
    and zero auxiliary `UniformlyContinuousOn g` hypothesis. -/
theorem hasUniformDeriv_mul_auto
    {f f' g g' : CauchyReal → CauchyReal} {a b : CauchyReal} {ωf ωg : Nat → Nat}
    (hab_pos : RealPos (realSub b a))
    (hf : HasUniformDeriv f f' a b ωf)
    (hg : HasUniformDeriv g g' a b ωg) :
    let Mf := ucBound f' a b (derivUniformModulus hab_pos ωf)
    let Mg := ucBound g' a b (derivUniformModulus hab_pos ωg)
    let ωfc := fun k => natMax (ωf 0) ((Mf + 1) * (k + 1) - 1)
    let ωgc := fun k => natMax (ωg 0) ((Mg + 1) * (k + 1) - 1)
    let Bf := ucBound f a b ωfc
    let Bg := ucBound g a b ωgc
    HasUniformDeriv
      (fun x => realMul (f x) (g x))
      (fun x => realAdd (realMul (f' x) (g x)) (realMul (f x) (g' x)))
      a b
      (fun k =>
        let k3 := 3 * k + 2
        natMax4
          (ωf 0)
          (ωf (Bg * (k3 + 1) - 1))
          (ωg (Bf * (k3 + 1) - 1))
          (ωgc ((Mf + 1) * (k3 + 1) - 1))) := by
  intro Mf Mg ωfc ωgc Bf Bg
  exact hasUniformDeriv_mul
    (ucBound_pos f a b ωfc)
    (ucBound_pos g a b ωgc)
    hf hg
    (hasUniformDeriv_imp_uniformlyContinuousOn hab_pos hg)
    (fun _ hax hxb => uniformlyContinuousOn_bounded (hasUniformDeriv_imp_uniformlyContinuousOn hab_pos hf) hax hxb)
    (fun _ hax hxb => uniformlyContinuousOn_bounded (hasUniformDeriv_imp_uniformlyContinuousOn hab_pos hg) hax hxb)
    (fun _ hax hxb => uniformlyContinuousOn_bounded (hasUniformDeriv_imp_deriv_uniformlyContinuousOn hab_pos hf) hax hxb)

/-- **Bound-Free Chain Rule (`hasUniformDeriv_comp_auto`)**:
    `(g ∘ f)' = (g' ∘ f) · f'` on non-degenerate `[a, b] → [c, d]` with zero manual `Nat` bounds. -/
theorem hasUniformDeriv_comp_auto
    {g g' f f' : CauchyReal → CauchyReal} {a b c d : CauchyReal} {ωg ωf : Nat → Nat}
    (hab_pos : RealPos (realSub b a))
    (hcd_pos : RealPos (realSub d c))
    (hg : HasUniformDeriv g g' c d ωg)
    (hf : HasUniformDeriv f f' a b ωf)
    (hmaps : ∀ x, a ≤ᵣ x → x ≤ᵣ b → c ≤ᵣ f x ∧ f x ≤ᵣ d) :
    let Mg := ucBound g' c d (derivUniformModulus hcd_pos ωg)
    let Mf := ucBound f' a b (derivUniformModulus hab_pos ωf)
    HasUniformDeriv
      (fun x => g (f x))
      (fun x => realMul (g' (f x)) (f' x))
      a b
      (fun k =>
        let k2 := 2 * k + 1
        natMax3
          (ωf 0)
          (natMax (ωf (Mg * (k2 + 1) - 1)) 0)
          ((Mf + 1) * (ωg ((Mf + 1) * (k2 + 1) - 1) + 1) - 1)) := by
  intro Mg Mf
  exact hasUniformDeriv_comp
    (ucBound_pos g' c d (derivUniformModulus hcd_pos ωg))
    hg hf hmaps
    (fun _ hcu hud => uniformlyContinuousOn_bounded (hasUniformDeriv_imp_deriv_uniformlyContinuousOn hcd_pos hg) hcu hud)
    (fun _ hax hxb => uniformlyContinuousOn_bounded (hasUniformDeriv_imp_deriv_uniformlyContinuousOn hab_pos hf) hax hxb)

/-- **Bound-Free Square Derivative Rule (`hasUniformDeriv_sq_auto`)**:
    `(f(x)²)' = 2 f(x) f'(x)` on non-degenerate `[a, b]` with zero manual `Nat` bounds. -/
theorem hasUniformDeriv_sq_auto
    {f f' : CauchyReal → CauchyReal} {a b : CauchyReal} {ωf : Nat → Nat}
    (hab_pos : RealPos (realSub b a))
    (hf : HasUniformDeriv f f' a b ωf) :
    let Mf := ucBound f' a b (derivUniformModulus hab_pos ωf)
    let ωfc := fun k => natMax (ωf 0) ((Mf + 1) * (k + 1) - 1)
    let Bf := ucBound f a b ωfc
    HasUniformDeriv
      (fun x => realMul (f x) (f x))
      (fun x => realMul (realAdd (f x) (f x)) (f' x))
      a b
      (fun k =>
        let k3 := 3 * k + 2
        natMax4
          (ωf 0)
          (ωf (Bf * (k3 + 1) - 1))
          (ωf (Bf * (k3 + 1) - 1))
          (ωfc ((Mf + 1) * (k3 + 1) - 1))) := by
  intro Mf ωfc Bf
  exact hasUniformDeriv_congr
    (fun _ _ _ => realEquiv_refl _)
    (fun x _ _ => _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      change (f' x).seq n * (f x).seq n + (f x).seq n * (f' x).seq n =
             ((f x).seq n + (f x).seq n) * (f' x).seq n
      rw [add_mul, mul_comm ((f' x).seq n) ((f x).seq n)])
    (hasUniformDeriv_mul_auto hab_pos hf hf)

/-! ### Unclamped Logarithm Differentiation on Compact Positive Subintervals & Trajectories -/

/-- **Unclamped Compact-Interval Logarithm Derivative (`hasUniformDeriv_lnPos_on_compact`)**:
    Any `≈ᵣ`-extensional representation `(lnFn, invFn)` of `(realLnPos, realInvPos)` on a compact
    subinterval `[a, b] ⊆ [c, ∞)` (`hc : RealPos c`, `hca : c ≤ᵣ a`) satisfies
    `HasUniformDeriv lnFn invFn a b` without `ccRealMax` clamping in the statement. -/
theorem hasUniformDeriv_lnPos_on_compact
    {lnFn invFn : CauchyReal → CauchyReal}
    (c : CauchyReal) (hc : RealPos c) (a b : CauchyReal) (hca : c ≤ᵣ a)
    (hln_ext : ∀ x y, a ≤ᵣ x → x ≤ᵣ b → a ≤ᵣ y → y ≤ᵣ b → x ≈ᵣ y → lnFn x ≈ᵣ lnFn y)
    (hinv_ext : ∀ x y, a ≤ᵣ x → x ≤ᵣ b → a ≤ᵣ y → y ≤ᵣ b → x ≈ᵣ y → invFn x ≈ᵣ invFn y)
    (hln_spec : ∀ x (hx : RealPos x), a ≤ᵣ x → x ≤ᵣ b → lnFn x ≈ᵣ realLnPos x hx)
    (hinv_spec : ∀ x (hx : RealPos x), a ≤ᵣ x → x ≤ᵣ b → invFn x ≈ᵣ realInvPos x hx) :
    HasUniformDeriv lnFn invFn a b
      (fun k => (hc.idx + 1) * (hc.idx + 1) * (k + 1) - 1) :=
  hasUniformDeriv_congr
    (fun x hax hxb => by
      let xm := ccRealMax c x
      let hxm_pos : RealPos xm := ccRealMaxPos c hc x
      have haxm : a ≤ᵣ xm := realLe_trans hax (_root_.AxiomaticCircuits.shared_3_cc_le_realMax_right c x)
      have hxmb : xm ≤ᵣ b := _root_.AxiomaticCircuits.shared_926_cc_realMax_le (realLe_trans hca (realLe_trans hax hxb)) hxb
      have hxm_x : xm ≈ᵣ x := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right (realLe_trans hca hax)
      exact realEquiv_trans (realEquiv_symm (hln_spec xm hxm_pos haxm hxmb))
        (hln_ext xm x haxm hxmb hax hxb hxm_x))
    (fun x hax hxb => by
      let xm := ccRealMax c x
      let hxm_pos : RealPos xm := ccRealMaxPos c hc x
      have haxm : a ≤ᵣ xm := realLe_trans hax (_root_.AxiomaticCircuits.shared_3_cc_le_realMax_right c x)
      have hxmb : xm ≤ᵣ b := _root_.AxiomaticCircuits.shared_926_cc_realMax_le (realLe_trans hca (realLe_trans hax hxb)) hxb
      have hxm_x : xm ≈ᵣ x := _root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right (realLe_trans hca hax)
      exact realEquiv_trans (realEquiv_symm (hinv_spec xm hxm_pos haxm hxmb))
        (hinv_ext xm x haxm hxmb hax hxb hxm_x))
    (hasUniformDeriv_lnFrom c hc a b hca)

/-- **Unclamped Positive-Trajectory Logarithm Chain Rule (`hasUniformDeriv_lnPos_comp_auto`)**:
    For any `HasUniformDeriv f f' a b ωf` on non-degenerate `[a, b]` with positivity witness
    `pf : ∀ x, RealPos (f x)` and positive lower bound `c ≤ᵣ f x` (`hc : RealPos c`),
    `(t ↦ realLnPos (f t) (pf t))' = (1 / f(t)) · f'(t)` holds directly on the unclamped
    `realLnPos` and `realInvPos` with zero manual `Nat` bounds. -/
theorem hasUniformDeriv_lnPos_comp_auto
    {f f' : CauchyReal → CauchyReal} {a b c : CauchyReal} {ωf : Nat → Nat}
    (hab_pos : RealPos (realSub b a))
    (hc : RealPos c)
    (hf : HasUniformDeriv f f' a b ωf)
    (pf : ∀ x : CauchyReal, RealPos (f x))
    (hcf : ∀ x : CauchyReal, a ≤ᵣ x → x ≤ᵣ b → c ≤ᵣ f x) :
    let Mf := ucBound f' a b (derivUniformModulus hab_pos ωf)
    let ωfc := fun k => natMax (ωf 0) ((Mf + 1) * (k + 1) - 1)
    let Bf := ucBound f a b ωfc
    let d := realAdd c (realOfNat Bf)
    let hcd_pos : RealPos (realSub d c) :=
      ⟨0, 0, fun n _ => by
        change invSucc 0 ≤ (c.seq n + ratNatCast Bf) - c.seq n
        rw [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one, _root_.AxiomaticCircuits.m178_rat_inv_one,
            add_comm (c.seq n), sub_eq_add_neg (ratNatCast Bf + c.seq n),
            add_assoc, add_neg_cancel, add_zero]
        have h1 : (1 : FieldLeanRat) ≤ ratNatCast Bf := by
          rw [← _root_.AxiomaticCircuits.ratNatCast_one]
          exact ratNatCast_le_mono (ucBound_pos f a b ωfc)
        exact h1⟩
    let ωln := fun k => (hc.idx + 1) * (hc.idx + 1) * (k + 1) - 1
    let Mg := ucBound (realInvFrom c hc) c d (derivUniformModulus hcd_pos ωln)
    HasUniformDeriv
      (fun x => realLnPos (f x) (pf x))
      (fun x => realMul (realInvPos (f x) (pf x)) (f' x))
      a b
      (fun k =>
        let k2 := 2 * k + 1
        natMax3
          (ωf 0)
          (natMax (ωf (Mg * (k2 + 1) - 1)) 0)
          ((Mf + 1) * (ωln ((Mf + 1) * (k2 + 1) - 1) + 1) - 1)) := by
  intro Mf ωfc Bf d hcd_pos ωln Mg
  have hmaps : ∀ x, a ≤ᵣ x → x ≤ᵣ b → c ≤ᵣ f x ∧ f x ≤ᵣ d := by
    intro x hax hxb
    refine ⟨hcf x hax hxb, ?_⟩
    have hbd : f x ≤ᵣ realOfNat Bf :=
      (cc_abs_le_imp_bounds
        (uniformlyContinuousOn_bounded (hasUniformDeriv_imp_uniformlyContinuousOn hab_pos hf) hax hxb)).2
    have hc_nn : realZero ≤ᵣ c := realLe_trans (by
      intro j; refine ⟨0, fun _ _ => ?_⟩
      have hp := _root_.AxiomaticCircuits.m178_rat_add_le_add_left (invSucc_nonneg j) (invSucc hc.idx)
      rw [add_zero] at hp
      exact _root_.AxiomaticCircuits.m178_rat_le_trans (invSucc_nonneg hc.idx) hp) (cc_posFloor_le_self c hc)
    exact realLe_congr (realZero_add (f x)) (realEquiv_refl d) (realAdd_le_add hc_nn hbd)
  have hcomp := hasUniformDeriv_comp_auto hab_pos hcd_pos
    (hasUniformDeriv_lnFrom c hc c d (realLe_refl c)) hf hmaps
  exact hasUniformDeriv_congr
    (fun x hax hxb =>
      realLnPos_congr (ccRealMaxPos c hc (f x)) (pf x) (_root_.AxiomaticCircuits.shared_799_cc_realMax_eq_right (hcf x hax hxb)))
    (fun x hax hxb =>
      realMul_congr
        (realInvFrom_eq_invPos c hc (pf x) (hcf x hax hxb))
        (realEquiv_refl (f' x)))
    hcomp


/-! ### Shared Canonical Lemmas (Zero-Duplication Kernel Promotion) -/
section SharedKernelDedup

theorem m178_rat_sub_nonneg_of_le {a b : FieldLeanRat} (h : a ≤ b) : 0 ≤ b - a := by
  have ht := _root_.AxiomaticCircuits.m178_rat_add_le_add_left h (-a)
  rwa [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at ht

theorem m178_realLeft_distrib_sub (u v w : CauchyReal) :
    realMul u (realSub v w) ≈ᵣ realSub (realMul u v) (realMul u w) := by
  unfold realSub
  exact realEquiv_trans (realLeft_distrib u v (realNeg w))
    (realAdd_congr (realEquiv_refl _) (realMul_neg_right u w))

theorem shared_909_bud_realRight_distrib_sub (u v w : CauchyReal) :
    realMul (realSub u v) w ≈ᵣ realSub (realMul u w) (realMul v w) := fun k =>
  ⟨0, fun n _ => by
    show ratAbs ((u.seq n + -(v.seq n)) * w.seq n - (u.seq n * w.seq n + -(v.seq n * w.seq n))) ≤
      invSucc k
    rw [add_mul, neg_mul, sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

end SharedKernelDedup

end AxiomaticCircuits
