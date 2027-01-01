import FieldLean.Hardware.TurnkeyPcbaCategoricalArchitecture
import FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc

set_option autoImplicit false

/-!
# Turnkey PCBA Formal Impossibility (No-Go) Obstructions & Frontier Mathematical Theorems

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`,
`0 warnings`, `0 maxHeartbeats` overrides) formal obstruction, primal-dual optimization, homological,
and colored-operad theorems complementing `TurnkeyPcbaProofBasedPhysicsCertification` and
`TurnkeyPcbaCategoricalArchitecture`:

1. **Invented Ordered-Field Concave-Quadratic Vertex Principle & 3rd/4th-Order Routh–Hurwitz**:
   - `orderedField_concave_quadratic_vertex_min`: Division-free algebraic identity reducing concave
     quadratic minimization on `[xLo, xHi]` to the 2 endpoints over ANY `[OrderedField F]`.
   - `routhHurwitz_cubic_1corner_and_quartic_4corner_interval_stability` (`TKP-F1`): Exact 1-corner
     cubic Hurwitz equivalence AND exact 4-corner Kharitonov-type quartic Hurwitz equivalence across
     the entire 5D continuous `PosInterval F` box.
2. **Exponential DP State-Space No-Go & Zero-Search-Tree Exact Submodular Primal-Dual Certificate**:
   - `fin_pigeonhole_not_injective`: Constructive zero-axiom finite pigeonhole principle (`Fin n → Fin m`).
   - `turnkey_feeder_dp_exponential_state_lower_bound` (`TKP-NG1`): Myhill–Nerode injectivity across all
     `2^K` active SKU masks proving NO DP state summary into `Fin M` (`M < 2^K`) can be exact.
   - `submodular_feeder_primal_dual_gap_and_lagrangian_certificate` (`TKP-OOB1`): Subtraction-free
     additive primal-dual gap identity, universal weak Lagrangian duality, and zero-search-tree
     `O(∑_i |C_i|)` linear-time global optimality certificate via complementary slackness.
3. **Power-Electronics & Analog Synthesis No-Go Obstructions**:
   - `buck_ripple_loadDump_uncertainty_product_bound` (`TKP-NG2`): Exact `L`- and `V_out`-invariant
     ripple × load-dump uncertainty product refuting simultaneous spec over-tightening across ALL `L > 0`.
   - `electrothermal_supercritical_runaway_obstruction` (`TKP-NG3A`): For `κ ≥ 1`, non-existence of any
     finite equilibrium `T* ≥ T_amb` and unbounded linear Picard divergence `Φⁿ(T₀) ≥ T_amb + n·Δ₀`.
   - `ldo_efficiency_and_thermal_dissipation_bound` (`TKP-NG3B`): Universal LDO efficiency ceiling `V_out/V_in`
     and inevitable junction thermal overrun for all `I_Q ≥ 0`.
   - `divider_tolerance_precision_lower_bound` (`TKP-NG4A`): Universal scale-invariant worst-case
     divider fractional error `2 τ_R ρ / ((1 + ρ)(1 - τ_R))` refuting ALL `±τ_R` resistor pairs.
   - `passive_rc_real_pole_quality_factor_bound` (`TKP-NG4B`): Exact `Q_RC² ≤ 1/4` real-pole barrier
     refuting passive-RC Butterworth (`Q² = 1/2`) synthesis without active gain or inductance.
4. **Geometric, Packing, DRC/LVS Separation, Homological & Colored-Operad Theorems**:
   - `poka_yoke_three_noncollinear_fiducials_minimal` (`TKP-NG5`): Exact `ℤ²`
     `180°` inversion symmetry for `n = 1`, all `n = 2`, and all 4-corner rectangles, vs exact
     asymmetry of every 3 non-collinear SMEMA fiducials (`det ≠ 0`).
   - `manhattan_cut_congestion_packing_lower_bound` (`TKP-NG6`): Unsorted 1D integer interval-packing lower
     bound `(k + 1) w + k gap ≤ R - L` refuting over-congested Manhattan channels.
   - `net_tagged_drc_insufficient_for_blind_lvs` (`TKP-NG7`): Concrete counterexamples directly
     on `checkPairwiseDiffNetDisjoint` vs `checkBlindPinPartitionLvsBool` proving `DRC ↛ LVS` for
     both open-circuit disconnects and forged-tag copper shorts.
   - `spanning_forest_euler_betti_and_loop_cyclomatic_count` (`TKP-OOB2A`): Exact spanning-forest
     Euler identity `E_forest + β_0 = V`, strict depth-descent acyclicity (`β_1(forest) = 0`), and
     subtraction-free Euler–Poincaré loop rank `V + β_1 = E_tot + β_0`.
   - `pcba_colored_operad_lax_cost_and_strict_stability_algebras` (`TKP-OOB2B`): Arbitrary `n`-ary
     multi-rail `PcbaStageTree` colored operad with Pareto-monotone subadditive lax cost algebra
     and strict contractive-stability operad algebra with tree-wide Middlebrook ideal absorption.
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

universe u

/-! ## Part 1: Ordered-Field Concave-Quadratic Vertex Principle & 3rd/4th-Order Routh–Hurwitz -/

/-- Concave quadratic polynomial `q(x) = -(a * x²) + b * x + c` over `[OrderedField F]`. -/
def concaveQuadEval {F : Type u} [OrderedField F] (a b c x : F) : F :=
  -(a * (x * x)) + b * x + c

/-- **Invented Theorem (`orderedField_concave_quadratic_vertex_min`)**:
    Over ANY `[OrderedField F]` (zero calculus, zero square roots, zero axioms):
    1. **Exact Division-Free Concave Interpolation Identity** (holds unconditionally for all `a b c xLo xHi x`):
       `(xHi - xLo) * q(x) = (xHi - x) * q(xLo) + (x - xLo) * q(xHi) + a * (xHi - xLo) * (x - xLo) * (xHi - x)`.
    2. **Weak Endpoint Minimization:** If `0 ≤ a`, `xLo ≤ x ≤ xHi`, `m ≤ q(xLo)`, `m ≤ q(xHi)`, then `m ≤ q(x)`.
    3. **Strict Endpoint Minimization:** If `0 ≤ a`, `xLo ≤ x ≤ xHi`, `m < q(xLo)`, `m < q(xHi)`, then `m < q(x)`. -/
theorem orderedField_concave_quadratic_vertex_min
    {F : Type u} [OrderedField F]
    (a b c xLo xHi x : F) :
    ((xHi - xLo) * concaveQuadEval a b c x =
      (xHi - x) * concaveQuadEval a b c xLo +
      (x - xLo) * concaveQuadEval a b c xHi +
      a * ((xHi - xLo) * ((x - xLo) * (xHi - x)))) ∧
    ((0 : F) ≤ a → xLo ≤ x → x ≤ xHi →
      ∀ m : F, m ≤ concaveQuadEval a b c xLo → m ≤ concaveQuadEval a b c xHi →
        m ≤ concaveQuadEval a b c x) ∧
    ((0 : F) ≤ a → xLo ≤ x → x ≤ xHi →
      ∀ m : F, m < concaveQuadEval a b c xLo → m < concaveQuadEval a b c xHi →
        m < concaveQuadEval a b c x) := by
  have hNegNeg : ∀ u : F, -(-u) = u := fun u => by
    calc -(-u)
      _ = -(-u) + 0 := (add_zero _).symm
      _ = -(-u) + (-u + u) := by rw [neg_add_cancel]
      _ = (-(-u) + -u) + u := (add_assoc _ _ _).symm
      _ = 0 + u := by rw [neg_add_cancel]
      _ = u := zero_add u
  have hSubAdd : ∀ u v w : F, (u - v) + (v - w) = u - w := fun u v w => by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc u (-v) (v + -w), ← add_assoc (-v) v (-w),
        neg_add_cancel, zero_add]
  have hSubEq : ∀ u v : F, u - v = 0 → u = v := fun u v h => by
    calc u = u + 0 := (add_zero u).symm
      _ = u + (-v + v) := by rw [neg_add_cancel]
      _ = (u + -v) + v := (add_assoc u (-v) v).symm
      _ = (u - v) + v := by rw [← sub_eq_add_neg]
      _ = 0 + v := by rw [h]
      _ = v := zero_add v
  have hQuadDiff : ∀ p q r : F,
      (r - p) * (q * q) + (q - p) * ((r - q) * (r - p)) =
        (r - q) * (p * p) + (q - p) * (r * r) := fun p q r => by
    have hDiffSq : ∀ u v : F, u * u - v * v = (u - v) * (u + v) := fun u v => by
      rw [sub_eq_add_neg u v, NonOrderedField.right_distrib, mul_add, mul_add,
          _root_.AxiomaticCircuits.shared_828_neg_mul,
          _root_.AxiomaticCircuits.shared_828_neg_mul,
          mul_comm v u, add_assoc (u * u) (u * v),
          ← add_assoc (u * v) (-(u * v)) (-(v * v)),
          add_neg_cancel, zero_add, ← sub_eq_add_neg]
    have hStep1 : (r - q) * (q * q - p * p) = (q - p) * (r * r - q * q) -
        (q - p) * ((r - q) * (r - p)) := by
      rw [hDiffSq q p, hDiffSq r q]
      have hComm1 : (r - q) * ((q - p) * (q + p)) = ((q - p) * (r - q)) * (q + p) := by
        rw [← mul_assoc, mul_comm (r - q) (q - p)]
      have hComm2 : (q - p) * ((r - q) * (r + q)) = ((q - p) * (r - q)) * (r + q) :=
        (mul_assoc (q - p) (r - q) (r + q)).symm
      have hComm3 : (q - p) * ((r - q) * (r - p)) = ((q - p) * (r - q)) * (r - p) :=
        (mul_assoc (q - p) (r - q) (r - p)).symm
      rw [hComm1, hComm2, hComm3,
          sub_eq_add_neg (((q - p) * (r - q)) * (r + q)),
          ← _root_.AxiomaticCircuits.shared_614_mul_neg, ← mul_add]
      apply congrArg (fun z => ((q - p) * (r - q)) * z)
      rw [sub_eq_add_neg r p, _root_.AxiomaticCircuits.shared_631_foc_neg_add, hNegNeg,
          add_comm (-r) p, add_assoc r q (p + -r), add_comm q (p + -r),
          ← add_assoc r (p + -r) q, add_comm p (-r), ← add_assoc r (-r) p,
          add_neg_cancel, zero_add, add_comm p q]
    have hReorg : ∀ A B C : F, A = B - C → A + C = B := fun A B C h => by
      rw [h, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    have hEq2 := hReorg _ _ _ hStep1
    have hExpL : (r - q) * (q * q - p * p) = (r - q) * (q * q) - (r - q) * (p * p) := by
      rw [sub_eq_add_neg (q * q), mul_add, _root_.AxiomaticCircuits.shared_614_mul_neg, ← sub_eq_add_neg]
    have hExpR : (q - p) * (r * r - q * q) = (q - p) * (r * r) - (q - p) * (q * q) := by
      rw [sub_eq_add_neg (r * r), mul_add, _root_.AxiomaticCircuits.shared_614_mul_neg, ← sub_eq_add_neg]
    rw [hExpL, hExpR] at hEq2
    have hAddBoth : ((r - q) * (q * q) - (r - q) * (p * p) + (q - p) * ((r - q) * (r - p))) +
        ((r - q) * (p * p) + (q - p) * (q * q)) =
        ((q - p) * (r * r) - (q - p) * (q * q)) + ((r - q) * (p * p) + (q - p) * (q * q)) :=
      congrArg (fun z => z + ((r - q) * (p * p) + (q - p) * (q * q))) hEq2
    have hLSimp : ((r - q) * (q * q) - (r - q) * (p * p) + (q - p) * ((r - q) * (r - p))) +
        ((r - q) * (p * p) + (q - p) * (q * q)) =
        (r - p) * (q * q) + (q - p) * ((r - q) * (r - p)) := by
      rw [sub_eq_add_neg]
      calc (((r - q) * (q * q) + -((r - q) * (p * p))) + (q - p) * ((r - q) * (r - p))) +
              ((r - q) * (p * p) + (q - p) * (q * q))
        _ = ((r - q) * (q * q) + (q - p) * ((r - q) * (r - p))) +
              (-((r - q) * (p * p)) + ((r - q) * (p * p) + (q - p) * (q * q))) := by
            rw [add_assoc ((r - q) * (q * q)) (-((r - q) * (p * p))) ((q - p) * ((r - q) * (r - p))),
                add_comm (-((r - q) * (p * p))) ((q - p) * ((r - q) * (r - p))),
                ← add_assoc ((r - q) * (q * q)) ((q - p) * ((r - q) * (r - p))) (-((r - q) * (p * p))),
                add_assoc ((r - q) * (q * q) + (q - p) * ((r - q) * (r - p)))]
        _ = ((r - q) * (q * q) + (q - p) * ((r - q) * (r - p))) + (q - p) * (q * q) := by
            rw [← add_assoc (-((r - q) * (p * p))), neg_add_cancel, zero_add]
        _ = ((r - q) * (q * q) + (q - p) * (q * q)) + (q - p) * ((r - q) * (r - p)) := by
            rw [add_assoc, add_comm ((q - p) * ((r - q) * (r - p))), ← add_assoc]
        _ = ((r - q) + (q - p)) * (q * q) + (q - p) * ((r - q) * (r - p)) := by
            rw [← NonOrderedField.right_distrib]
        _ = (r - p) * (q * q) + (q - p) * ((r - q) * (r - p)) := by rw [hSubAdd r q p]
    have hRSimp : ((q - p) * (r * r) - (q - p) * (q * q)) +
        ((r - q) * (p * p) + (q - p) * (q * q)) =
        (r - q) * (p * p) + (q - p) * (r * r) := by
      rw [sub_eq_add_neg, add_comm ((r - q) * (p * p)) ((q - p) * (q * q)),
          add_assoc ((q - p) * (r * r)), ← add_assoc (-((q - p) * (q * q))),
          neg_add_cancel, zero_add, add_comm]
    rw [hLSimp, hRSimp] at hAddBoth
    exact hAddBoth
  have hLinearTerm : (xHi - xLo) * (b * x) =
      (xHi - x) * (b * xLo) + (x - xLo) * (b * xHi) := by
    have hCore : (xHi - xLo) * x = (xHi - x) * xLo + (x - xLo) * xHi := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          NonOrderedField.right_distrib, NonOrderedField.right_distrib,
          NonOrderedField.right_distrib,
          _root_.AxiomaticCircuits.shared_828_neg_mul,
          _root_.AxiomaticCircuits.shared_828_neg_mul,
          _root_.AxiomaticCircuits.shared_828_neg_mul,
          mul_comm xHi xLo, add_assoc (xLo * xHi) (-(x * xLo)),
          add_comm (-(x * xLo)) (x * xHi + -(xLo * xHi)),
          add_assoc (x * xHi) (-(xLo * xHi)) (-(x * xLo)),
          ← add_assoc (xLo * xHi) (x * xHi),
          add_comm (xLo * xHi) (x * xHi),
          add_assoc (x * xHi) (xLo * xHi),
          ← add_assoc (xLo * xHi) (-(xLo * xHi)) (-(x * xLo)),
          add_neg_cancel, zero_add, mul_comm x xHi, mul_comm x xLo]
    calc (xHi - xLo) * (b * x)
      _ = b * ((xHi - xLo) * x) := by rw [← mul_assoc, mul_comm (xHi - xLo) b, mul_assoc]
      _ = b * ((xHi - x) * xLo + (x - xLo) * xHi) := by rw [hCore]
      _ = b * ((xHi - x) * xLo) + b * ((x - xLo) * xHi) := mul_add b _ _
      _ = (xHi - x) * (b * xLo) + (x - xLo) * (b * xHi) := by
        rw [← mul_assoc b (xHi - x) xLo, mul_comm b (xHi - x), mul_assoc (xHi - x) b xLo,
            ← mul_assoc b (x - xLo) xHi, mul_comm b (x - xLo), mul_assoc (x - xLo) b xHi]
  have hConstTerm : (xHi - xLo) * c = (xHi - x) * c + (x - xLo) * c := by
    rw [← NonOrderedField.right_distrib, hSubAdd xHi x xLo]
  have hQuadTerm : (xHi - xLo) * (-(a * (x * x))) =
      (xHi - x) * (-(a * (xLo * xLo))) + (x - xLo) * (-(a * (xHi * xHi))) +
        a * ((xHi - xLo) * ((x - xLo) * (xHi - x))) := by
    have hQD := hQuadDiff xLo x xHi
    have hScaled : a * ((xHi - xLo) * (x * x) + (x - xLo) * ((xHi - x) * (xHi - xLo))) =
        a * ((xHi - x) * (xLo * xLo) + (x - xLo) * (xHi * xHi)) :=
      congrArg (fun z => a * z) hQD
    have hSwap : (x - xLo) * ((xHi - x) * (xHi - xLo)) =
        (xHi - xLo) * ((x - xLo) * (xHi - x)) := by
      rw [← mul_assoc, mul_comm ((x - xLo) * (xHi - x)) (xHi - xLo)]
    rw [hSwap, mul_add, mul_add] at hScaled
    have hNegBoth := congrArg Neg.neg hScaled
    rw [_root_.AxiomaticCircuits.shared_631_foc_neg_add,
        _root_.AxiomaticCircuits.shared_631_foc_neg_add] at hNegBoth
    have hAddTail := congrArg (fun z => z + a * ((xHi - xLo) * ((x - xLo) * (xHi - x)))) hNegBoth
    dsimp only at hAddTail
    rw [add_assoc (-(a * ((xHi - xLo) * (x * x)))), neg_add_cancel, add_zero] at hAddTail
    have hPull : ∀ u v : F, u * (-(a * v)) = -(a * (u * v)) := fun u v => by
      rw [_root_.AxiomaticCircuits.shared_614_mul_neg, ← mul_assoc u a v, mul_comm u a, mul_assoc]
    rw [hPull (xHi - xLo) (x * x), hPull (xHi - x) (xLo * xLo), hPull (x - xLo) (xHi * xHi)]
    exact hAddTail
  have hId : (xHi - xLo) * concaveQuadEval a b c x =
      (xHi - x) * concaveQuadEval a b c xLo +
      (x - xLo) * concaveQuadEval a b c xHi +
      a * ((xHi - xLo) * ((x - xLo) * (xHi - x))) := by
    unfold concaveQuadEval
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
        hQuadTerm, hLinearTerm, hConstTerm]
    -- Reassociate sums of 7 terms cleanly
    let Q1 := (xHi - x) * (-(a * (xLo * xLo)))
    let Q2 := (x - xLo) * (-(a * (xHi * xHi)))
    let Q3 := a * ((xHi - xLo) * ((x - xLo) * (xHi - x)))
    let L1 := (xHi - x) * (b * xLo)
    let L2 := (x - xLo) * (b * xHi)
    let C1 := (xHi - x) * c
    let C2 := (x - xLo) * c
    change ((Q1 + Q2 + Q3) + (L1 + L2)) + (C1 + C2) =
      ((Q1 + L1 + C1) + (Q2 + L2 + C2)) + Q3
    calc ((Q1 + Q2 + Q3) + (L1 + L2)) + (C1 + C2)
      _ = ((Q1 + Q2) + (L1 + L2)) + (C1 + C2) + Q3 := by
        rw [add_assoc (Q1 + Q2) Q3 (L1 + L2), add_comm Q3 (L1 + L2),
            ← add_assoc (Q1 + Q2) (L1 + L2) Q3,
            add_assoc ((Q1 + Q2) + (L1 + L2)) Q3 (C1 + C2),
            add_comm Q3 (C1 + C2),
            ← add_assoc ((Q1 + Q2) + (L1 + L2)) (C1 + C2) Q3]
      _ = ((Q1 + L1 + C1) + (Q2 + L2 + C2)) + Q3 := by
        apply congrArg (fun z => z + Q3)
        have hSwap4 : ∀ p1 p2 q1 q2 : F, (p1 + p2) + (q1 + q2) = (p1 + q1) + (p2 + q2) :=
          fun p1 p2 q1 q2 => by
            rw [add_assoc p1 p2 (q1 + q2), ← add_assoc p2 q1 q2, add_comm p2 q1,
                add_assoc q1 p2 q2, ← add_assoc p1 q1 (p2 + q2)]
        rw [hSwap4 Q1 Q2 L1 L2, hSwap4 (Q1 + L1) (Q2 + L2) C1 C2]
  have hWeak : (0 : F) ≤ a → xLo ≤ x → x ≤ xHi →
      ∀ m : F, m ≤ concaveQuadEval a b c xLo → m ≤ concaveQuadEval a b c xHi →
        m ≤ concaveQuadEval a b c x := by
    intro ha hLo hHi m hmLo hmHi
    have hLoHi : xLo ≤ xHi := _root_.AxiomaticCircuits.hyst_le_trans hLo hHi
    cases (OrderedField.le_def xLo xHi).1 hLoHi with
    | inr hEq =>
      have hxEq : x = xLo := _root_.AxiomaticCircuits.hyst_le_antisymm (hEq ▸ hHi) hLo
      rw [hxEq]; exact hmLo
    | inl hLt =>
      have hSpanPos : (0 : F) < xHi - xLo := by
        have h := OrderedField.add_lt_add_left hLt (-xLo)
        rw [neg_add_cancel, add_comm (-xLo) xHi, ← sub_eq_add_neg] at h; exact h
      have hDx1 : (0 : F) ≤ x - xLo := _root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hLo
      have hDx2 : (0 : F) ≤ xHi - x := _root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hHi
      have hT1 : (xHi - x) * m ≤ (xHi - x) * concaveQuadEval a b c xLo :=
        _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left hDx2 hmLo
      have hT2 : (x - xLo) * m ≤ (x - xLo) * concaveQuadEval a b c xHi :=
        _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left hDx1 hmHi
      have hBonus : (0 : F) ≤ a * ((xHi - xLo) * ((x - xLo) * (xHi - x))) :=
        mul_nonneg ha (mul_nonneg (le_of_lt hSpanPos) (mul_nonneg hDx1 hDx2))
      have hSum : (xHi - xLo) * m ≤ (xHi - xLo) * concaveQuadEval a b c x := by
        rw [hId]
        have hM : (xHi - xLo) * m = (xHi - x) * m + (x - xLo) * m := by
          rw [← NonOrderedField.right_distrib, hSubAdd xHi x xLo]
        rw [hM]
        have h12 := _root_.AxiomaticCircuits.hyst_add_le_add hT1 hT2
        have hAddB : (xHi - x) * concaveQuadEval a b c xLo + (x - xLo) * concaveQuadEval a b c xHi + 0 ≤
            (xHi - x) * concaveQuadEval a b c xLo + (x - xLo) * concaveQuadEval a b c xHi +
              a * ((xHi - xLo) * ((x - xLo) * (xHi - x))) :=
          _root_.AxiomaticCircuits.hyst_add_le_add (le_refl _) hBonus
        rw [add_zero] at hAddB
        exact _root_.AxiomaticCircuits.hyst_le_trans h12 hAddB
      have hFin := _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt (inv_pos hSpanPos)) hSum
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt hSpanPos), one_mul, one_mul] at hFin
      exact hFin
  have hStrict : (0 : F) ≤ a → xLo ≤ x → x ≤ xHi →
      ∀ m : F, m < concaveQuadEval a b c xLo → m < concaveQuadEval a b c xHi →
        m < concaveQuadEval a b c x := by
    intro ha hLo hHi m hmLo hmHi
    cases (OrderedField.le_def xLo x).1 hLo with
    | inr hEqLo => rw [← hEqLo]; exact hmLo
    | inl hLtLo =>
      cases (OrderedField.le_def x xHi).1 hHi with
      | inr hEqHi => rw [hEqHi]; exact hmHi
      | inl hLtHi =>
        have hSpanPos : (0 : F) < xHi - xLo := by
          have h := OrderedField.add_lt_add_left (OrderedField.lt_trans hLtLo hLtHi) (-xLo)
          rw [neg_add_cancel, add_comm (-xLo) xHi, ← sub_eq_add_neg] at h; exact h
        have hDx1 : (0 : F) < x - xLo := by
          have h := OrderedField.add_lt_add_left hLtLo (-xLo)
          rw [neg_add_cancel, add_comm (-xLo) x, ← sub_eq_add_neg] at h; exact h
        have hDx2 : (0 : F) < xHi - x := by
          have h := OrderedField.add_lt_add_left hLtHi (-x)
          rw [neg_add_cancel, add_comm (-x) xHi, ← sub_eq_add_neg] at h; exact h
        have hT1 : (xHi - x) * m < (xHi - x) * concaveQuadEval a b c xLo :=
          _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hmLo hDx2
        have hT2 : (x - xLo) * m < (x - xLo) * concaveQuadEval a b c xHi :=
          _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hmHi hDx1
        have hBonus : (0 : F) ≤ a * ((xHi - xLo) * ((x - xLo) * (xHi - x))) :=
          mul_nonneg ha (mul_nonneg (le_of_lt hSpanPos) (mul_nonneg (le_of_lt hDx1) (le_of_lt hDx2)))
        have hSumLt : (xHi - xLo) * m < (xHi - xLo) * concaveQuadEval a b c x := by
          rw [hId]
          have hM : (xHi - xLo) * m = (xHi - x) * m + (x - xLo) * m := by
            rw [← NonOrderedField.right_distrib, hSubAdd xHi x xLo]
          rw [hM]
          have h12 : (xHi - x) * m + (x - xLo) * m <
              (xHi - x) * concaveQuadEval a b c xLo + (x - xLo) * concaveQuadEval a b c xHi := by
            have hA := OrderedField.add_lt_add_left hT2 ((xHi - x) * m)
            have hB := OrderedField.add_lt_add_left hT1 ((x - xLo) * concaveQuadEval a b c xHi)
            rw [add_comm ((x - xLo) * concaveQuadEval a b c xHi),
                add_comm ((x - xLo) * concaveQuadEval a b c xHi)] at hB
            exact OrderedField.lt_trans hA hB
          cases (OrderedField.le_def 0 (a * ((xHi - xLo) * ((x - xLo) * (xHi - x))))).1 hBonus with
          | inr hZero => rw [← hZero, add_zero]; exact h12
          | inl hPos =>
            have hStep := OrderedField.add_lt_add_left hPos
              ((xHi - x) * concaveQuadEval a b c xLo + (x - xLo) * concaveQuadEval a b c xHi)
            rw [add_zero] at hStep
            exact OrderedField.lt_trans h12 hStep
        have hFin := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hSumLt (inv_pos hSpanPos)
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt hSpanPos), one_mul, one_mul] at hFin
        exact hFin
  exact ⟨hId, hWeak, hStrict⟩

/-- 3rd-order Routh–Hurwitz stability determinant `Δ₂ = a₁ a₂ - a₀ a₃` (`a₀ s³ + a₁ s² + a₂ s + a₃`). -/
def routhHurwitzCubicDet {F : Type u} [OrderedField F] (a0 a1 a2 a3 : F) : F :=
  a1 * a2 - a0 * a3

/-- 4th-order Routh–Hurwitz stability determinant `Δ₃ = a₁ a₂ a₃ - a₀ a₃² - a₁² a₄`
    (`a₀ s⁴ + a₁ s³ + a₂ s² + a₃ s + a₄`). -/
def routhHurwitzQuarticDet {F : Type u} [OrderedField F] (a0 a1 a2 a3 a4 : F) : F :=
  (a1 * a2) * a3 - a0 * (a3 * a3) - (a1 * a1) * a4

/-- **Theorem TKP-F1 (`routhHurwitz_cubic_1corner_and_quartic_4corner_interval_stability`)**:
    Exact finite-corner Routh–Hurwitz stability equivalences across continuous positive-interval
    tolerance hypercubes (`PosInterval F`, `0` axioms):
    1. **Cubic 1-Corner Equivalence:** `Δ₂ > 0` across ALL `(a₀, a₁, a₂, a₃) ∈ I₀ × I₁ × I₂ × I₃`
       iff `Δ₂(I₀⁺, I₁⁻, I₂⁻, I₃⁺) > 0`.
    2. **Quartic 4-Corner Kharitonov-Type Equivalence (32 corners → 4 corners):**
       `Δ₃ > 0` across the entire 5D continuous box `I₀ × I₁ × I₂ × I₃ × I₄` iff `Δ₃ > 0` at the
       **4 `(a₁, a₃)` vertices** `(I₀⁺, I₁±, I₂⁻, I₃±, I₄⁺)` — proved via biconcave quadratic
       vertex minimization (`orderedField_concave_quadratic_vertex_min`)! -/
theorem routhHurwitz_cubic_1corner_and_quartic_4corner_interval_stability
    {F : Type u} [OrderedField F]
    (I0 I1 I2 I3 I4 : PosInterval F) :
    ((∀ a0 a1 a2 a3 : F, I0.mem a0 → I1.mem a1 → I2.mem a2 → I3.mem a3 →
        (0 : F) < routhHurwitzCubicDet a0 a1 a2 a3) ↔
      (0 : F) < routhHurwitzCubicDet I0.hi I1.lo I2.lo I3.hi) ∧
    ((∀ a0 a1 a2 a3 a4 : F, I0.mem a0 → I1.mem a1 → I2.mem a2 → I3.mem a3 → I4.mem a4 →
        (0 : F) < routhHurwitzQuarticDet a0 a1 a2 a3 a4) ↔
      ((0 : F) < routhHurwitzQuarticDet I0.hi I1.lo I2.lo I3.lo I4.hi ∧
       (0 : F) < routhHurwitzQuarticDet I0.hi I1.lo I2.lo I3.hi I4.hi ∧
       (0 : F) < routhHurwitzQuarticDet I0.hi I1.hi I2.lo I3.lo I4.hi ∧
       (0 : F) < routhHurwitzQuarticDet I0.hi I1.hi I2.lo I3.hi I4.hi)) := by
  have hMemLo : ∀ I : PosInterval F, I.mem I.lo := fun I => ⟨le_refl I.lo, I.hLe⟩
  have hMemHi : ∀ I : PosInterval F, I.mem I.hi := fun I => ⟨I.hLe, le_refl I.hi⟩
  have hMulLe : ∀ {p q r s : F}, (0 : F) ≤ q → (0 : F) ≤ r → p ≤ q → r ≤ s → p * r ≤ q * s :=
    fun hq hr hpq hrs =>
      _root_.AxiomaticCircuits.hyst_le_trans
        (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hpq hr)
        (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left hq hrs)
  have hLtOfLe : ∀ {x y z : F}, x < y → y ≤ z → x < z := fun hxy hyz =>
    match (OrderedField.le_def _ _).1 hyz with
    | .inl hlt => OrderedField.lt_trans hxy hlt
    | .inr heq => heq ▸ hxy
  have hCubic :
      (∀ a0 a1 a2 a3 : F, I0.mem a0 → I1.mem a1 → I2.mem a2 → I3.mem a3 →
        (0 : F) < routhHurwitzCubicDet a0 a1 a2 a3) ↔
      (0 : F) < routhHurwitzCubicDet I0.hi I1.lo I2.lo I3.hi := by
    refine ⟨fun hAll => hAll I0.hi I1.lo I2.lo I3.hi (hMemHi I0) (hMemLo I1) (hMemLo I2) (hMemHi I3),
            fun hCorner a0 a1 a2 a3 h0 h1 h2 h3 => ?_⟩
    unfold routhHurwitzCubicDet at hCorner ⊢
    have h12 : I1.lo * I2.lo ≤ a1 * a2 :=
      hMulLe (le_of_lt (I1.mem_pos h1)) (le_of_lt I2.hPos) h1.1 h2.1
    have h03 : a0 * a3 ≤ I0.hi * I3.hi :=
      hMulLe (le_of_lt I0.hi_pos) (le_of_lt (I3.mem_pos h3)) h0.2 h3.2
    exact hLtOfLe hCorner (_root_.AxiomaticCircuits.shared_45_w1a4_sub_le_sub_of_le_of_le h12 h03)
  have hQuartic :
      (∀ a0 a1 a2 a3 a4 : F, I0.mem a0 → I1.mem a1 → I2.mem a2 → I3.mem a3 → I4.mem a4 →
        (0 : F) < routhHurwitzQuarticDet a0 a1 a2 a3 a4) ↔
      ((0 : F) < routhHurwitzQuarticDet I0.hi I1.lo I2.lo I3.lo I4.hi ∧
       (0 : F) < routhHurwitzQuarticDet I0.hi I1.lo I2.lo I3.hi I4.hi ∧
       (0 : F) < routhHurwitzQuarticDet I0.hi I1.hi I2.lo I3.lo I4.hi ∧
       (0 : F) < routhHurwitzQuarticDet I0.hi I1.hi I2.lo I3.hi I4.hi) := by
    refine ⟨fun hAll =>
        ⟨hAll _ _ _ _ _ (hMemHi I0) (hMemLo I1) (hMemLo I2) (hMemLo I3) (hMemHi I4),
         hAll _ _ _ _ _ (hMemHi I0) (hMemLo I1) (hMemLo I2) (hMemHi I3) (hMemHi I4),
         hAll _ _ _ _ _ (hMemHi I0) (hMemHi I1) (hMemLo I2) (hMemLo I3) (hMemHi I4),
         hAll _ _ _ _ _ (hMemHi I0) (hMemHi I1) (hMemLo I2) (hMemHi I3) (hMemHi I4)⟩,
      fun ⟨hLL, hLH, hHL, hHH⟩ a0 a1 a2 a3 a4 h0 h1 h2 h3 h4 => ?_⟩
    -- Step 1: Express `Δ₃(I0.hi, a1, I2.lo, x, I4.hi)` as a concave quadratic in `x = a3`
    have hQuadInA3 : ∀ u x : F,
        routhHurwitzQuarticDet I0.hi u I2.lo x I4.hi =
          concaveQuadEval I0.hi (u * I2.lo) (-((u * u) * I4.hi)) x := fun u x => by
      unfold routhHurwitzQuarticDet concaveQuadEval
      rw [sub_eq_add_neg, sub_eq_add_neg, add_comm ((u * I2.lo) * x) (-(I0.hi * (x * x)))]
    -- Step 2: For BOTH `u = I1.lo` and `u = I1.hi`, `Δ₃(I0.hi, u, I2.lo, a3, I4.hi) > 0`
    have hA1LoPos : (0 : F) < routhHurwitzQuarticDet I0.hi I1.lo I2.lo a3 I4.hi := by
      rw [hQuadInA3 I1.lo a3]
      rw [hQuadInA3 I1.lo I3.lo] at hLL
      rw [hQuadInA3 I1.lo I3.hi] at hLH
      exact (orderedField_concave_quadratic_vertex_min
        I0.hi (I1.lo * I2.lo) (-((I1.lo * I1.lo) * I4.hi)) I3.lo I3.hi a3).2.2
        (le_of_lt I0.hi_pos) h3.1 h3.2 0 hLL hLH
    have hA1HiPos : (0 : F) < routhHurwitzQuarticDet I0.hi I1.hi I2.lo a3 I4.hi := by
      rw [hQuadInA3 I1.hi a3]
      rw [hQuadInA3 I1.hi I3.lo] at hHL
      rw [hQuadInA3 I1.hi I3.hi] at hHH
      exact (orderedField_concave_quadratic_vertex_min
        I0.hi (I1.hi * I2.lo) (-((I1.hi * I1.hi) * I4.hi)) I3.lo I3.hi a3).2.2
        (le_of_lt I0.hi_pos) h3.1 h3.2 0 hHL hHH
    -- Step 3: Express `Δ₃(I0.hi, x, I2.lo, a3, I4.hi)` as a concave quadratic in `x = a1`
    have hQuadInA1 : ∀ x : F,
        routhHurwitzQuarticDet I0.hi x I2.lo a3 I4.hi =
          concaveQuadEval I4.hi (I2.lo * a3) (-(I0.hi * (a3 * a3))) x := fun x => by
      unfold routhHurwitzQuarticDet concaveQuadEval
      rw [sub_eq_add_neg, sub_eq_add_neg,
          mul_comm (x * x) I4.hi, mul_assoc x I2.lo a3, mul_comm x (I2.lo * a3),
          add_assoc ((I2.lo * a3) * x) (-(I0.hi * (a3 * a3))) (-(I4.hi * (x * x))),
          add_comm (-(I0.hi * (a3 * a3))) (-(I4.hi * (x * x))),
          ← add_assoc ((I2.lo * a3) * x) (-(I4.hi * (x * x))) (-(I0.hi * (a3 * a3))),
          add_comm ((I2.lo * a3) * x) (-(I4.hi * (x * x)))]
    have hFixedA13 : (0 : F) < routhHurwitzQuarticDet I0.hi a1 I2.lo a3 I4.hi := by
      rw [hQuadInA1 a1]
      rw [hQuadInA1 I1.lo] at hA1LoPos
      rw [hQuadInA1 I1.hi] at hA1HiPos
      exact (orderedField_concave_quadratic_vertex_min
        I4.hi (I2.lo * a3) (-(I0.hi * (a3 * a3))) I1.lo I1.hi a1).2.2
        (le_of_lt I4.hi_pos) h1.1 h1.2 0 hA1LoPos hA1HiPos
    -- Step 4: Monotonicity in `(a0, a2, a4)` lifts to arbitrary `(a0, a1, a2, a3, a4)`
    have hMono024 : routhHurwitzQuarticDet I0.hi a1 I2.lo a3 I4.hi ≤
        routhHurwitzQuarticDet a0 a1 a2 a3 a4 := by
      unfold routhHurwitzQuarticDet
      have hT1 : (a1 * I2.lo) * a3 ≤ (a1 * a2) * a3 :=
        _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right
          (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt (I1.mem_pos h1)) h2.1)
          (le_of_lt (I3.mem_pos h3))
      have hT2 : a0 * (a3 * a3) ≤ I0.hi * (a3 * a3) :=
        _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right h0.2
          (_root_.AxiomaticCircuits.sq_nonneg a3)
      have hT3 : (a1 * a1) * a4 ≤ (a1 * a1) * I4.hi :=
        _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left
          (_root_.AxiomaticCircuits.sq_nonneg a1) h4.2
      exact _root_.AxiomaticCircuits.shared_45_w1a4_sub_le_sub_of_le_of_le
        (_root_.AxiomaticCircuits.shared_45_w1a4_sub_le_sub_of_le_of_le hT1 hT2) hT3
    exact hLtOfLe hFixedA13 hMono024
  exact ⟨hCubic, hQuartic⟩

/-! ## Part 2: Exponential DP State-Space No-Go & Zero-Search-Tree Submodular Primal-Dual Certificate -/

private def findFinHitGo {n : Nat} (p : Fin n → Bool) :
    (k : Nat) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    let idx : Fin n := ⟨k, hk⟩
    if p idx then some idx
    else findFinHitGo p k (Nat.le_of_lt hk)

private theorem findFinHitGo_spec {n : Nat} (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      match findFinHitGo p k hk with
      | some idx => p idx = true
      | none => ∀ (i : Fin n), i.val < k → p i = false
  | 0, _ => fun i hi => nomatch hi
  | k + 1, hk => by
    unfold findFinHitGo
    dsimp only
    cases hP : p ⟨k, hk⟩ with
    | true => rw [if_pos rfl]; exact hP
    | false =>
      rw [if_neg Bool.noConfusion]
      have ih := findFinHitGo_spec p k (Nat.le_of_lt hk)
      cases hRec : findFinHitGo p k (Nat.le_of_lt hk) with
      | some idx => rw [hRec] at ih; exact ih
      | none =>
        rw [hRec] at ih
        intro i hi
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hLt => exact ih i hLt
        | inr hEq =>
          have hFinEq : i = ⟨k, hk⟩ := Fin.ext hEq
          rw [hFinEq]; exact hP

/-- **Constructive Finite Pigeonhole Principle (`fin_pigeonhole_not_injective`)**:
    For all `n m : Nat` with `m < n`, NO function `f : Fin n → Fin m` can be injective (`0` axioms). -/
theorem fin_pigeonhole_not_injective :
    ∀ (m n : Nat), m < n →
      ∀ (f : Fin n → Fin m), ¬ (∀ x y : Fin n, f x = f y → x = y) := by
  intro m
  induction m with
  | zero =>
    intro n hn f _
    exact nomatch (f ⟨0, hn⟩)
  | succ m0 ih =>
    intro n hn f hInj
    cases n with
    | zero => exact nomatch hn
    | succ n0 =>
      have hmLtN0 : m0 < n0 := Nat.lt_of_succ_lt_succ hn
      let last : Fin (n0 + 1) := ⟨n0, Nat.lt_succ_self n0⟩
      let hitPred : Fin n0 → Bool := fun i => Nat.beq (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val m0
      have hSpec := findFinHitGo_spec hitPred n0 (Nat.le_refl n0)
      cases hFind : findFinHitGo hitPred n0 (Nat.le_refl n0) with
      | none =>
        rw [hFind] at hSpec
        have hLtM0 : ∀ i : Fin n0, (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < m0 := fun i => by
          have hNeB : Nat.beq (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val m0 = false := hSpec i i.isLt
          have hLe : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≤ m0 :=
            Nat.le_of_lt_succ (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
          cases Nat.lt_or_eq_of_le hLe with
          | inl hLt => exact hLt
          | inr hEq =>
            have hBeqRefl : ∀ x : Nat, Nat.beq x x = true := fun x => by
              induction x with | zero => rfl | succ _ ih => exact ih
            have hTr : Nat.beq (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val m0 = true := by
              rw [hEq]; exact hBeqRefl m0
            rw [hTr] at hNeB; exact nomatch hNeB
        let g : Fin n0 → Fin m0 := fun i => ⟨(f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hLtM0 i⟩
        refine ih n0 hmLtN0 g (fun x y hxy => ?_)
        have hFVal : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val = (f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val :=
          congrArg (Fin.val (n := m0)) hxy
        have hF : f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ :=
          Fin.ext hFVal
        exact Fin.ext (congrArg (Fin.val (n := n0 + 1)) (hInj _ _ hF))
      | some i0 =>
        rw [hFind] at hSpec
        dsimp only [hitPred] at hSpec
        have hI0Val : (f ⟨i0.val, Nat.lt_succ_of_lt i0.isLt⟩).val = m0 :=
          Nat.eq_of_beq_eq_true hSpec
        have hI0EqM0 : f ⟨i0.val, Nat.lt_succ_of_lt i0.isLt⟩ = ⟨m0, Nat.lt_succ_self m0⟩ :=
          Fin.ext hI0Val
        have hNotM0 : ∀ (j : Fin (n0 + 1)), j.val ≠ i0.val → (f j).val < m0 := fun j hNe => by
          have hLe : (f j).val ≤ m0 := Nat.le_of_lt_succ (f j).isLt
          cases Nat.lt_or_eq_of_le hLe with
          | inl hLt => exact hLt
          | inr hEq =>
            have hFeq : f j = f ⟨i0.val, Nat.lt_succ_of_lt i0.isLt⟩ := by
              rw [hI0EqM0]; exact Fin.ext hEq
            exact False.elim (hNe (congrArg (Fin.val (n := n0 + 1)) (hInj j ⟨i0.val, Nat.lt_succ_of_lt i0.isLt⟩ hFeq)))
        let g : Fin n0 → Fin m0 := fun i =>
          if hEq : i.val = i0.val then
            ⟨(f last).val, hNotM0 last (Nat.ne_of_gt i0.isLt)⟩
          else
            ⟨(f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hNotM0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hEq⟩
        refine ih n0 hmLtN0 g (fun x y hxy => ?_)
        dsimp only [g] at hxy
        by_cases hx : x.val = i0.val
        · by_cases hy : y.val = i0.val
          · exact Fin.ext (hx.trans hy.symm)
          · rw [dif_pos hx, dif_neg hy] at hxy
            have hF : f last = f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ :=
              Fin.ext (congrArg (Fin.val (n := m0)) hxy)
            have hEqLast := congrArg (Fin.val (n := n0 + 1)) (hInj last ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ hF)
            exact False.elim (Nat.ne_of_gt y.isLt hEqLast)
        · by_cases hy : y.val = i0.val
          · rw [dif_neg hx, dif_pos hy] at hxy
            have hF : f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = f last :=
              Fin.ext (congrArg (Fin.val (n := m0)) hxy)
            have hEqLast := congrArg (Fin.val (n := n0 + 1)) (hInj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last hF)
            exact False.elim (Nat.ne_of_lt x.isLt hEqLast)
          · rw [dif_neg hx, dif_neg hy] at hxy
            have hF : f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ :=
              Fin.ext (congrArg (Fin.val (n := m0)) hxy)
            exact Fin.ext (congrArg (Fin.val (n := n0 + 1)) (hInj _ _ hF))

/-- Structurally recursive parity bit (`n % 2 == 1`, `0` axioms). -/
def natOddBit : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => natOddBit n

/-- Encode natural number `n` into a length-`K` little-endian binary `SkuMask` (`0` axioms). -/
def natToSkuMask : Nat → Nat → SkuMask
  | 0, _ => []
  | k + 1, n => natOddBit n :: natToSkuMask k (natHalf n)

/-- Singleton `SkuMask` active solely at SKU index `i`. -/
def singletonSkuMask : Nat → SkuMask
  | 0 => [true]
  | i + 1 => false :: singletonSkuMask i

private theorem skuMask_bit_eq_of_eq :
    ∀ (k n1 n2 : Nat), n1 < 2 ^ k → n2 < 2 ^ k →
      natToSkuMask k n1 = natToSkuMask k n2 → n1 = n2
  | 0, n1, n2, h1, h2, _ => by
    have h1z : n1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h1)
    have h2z : n2 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h2)
    rw [h1z, h2z]
  | k + 1, n1, n2, h1, h2, hEq => by
    have hHalfBitDecomp : ∀ n : Nat,
        2 * natHalf n + (if natOddBit n then 1 else 0) = n := by
      have hPair : ∀ m : Nat,
          (2 * natHalf m + (if natOddBit m then 1 else 0) = m) ∧
          (2 * natHalf (m + 1) + (if natOddBit (m + 1) then 1 else 0) = m + 1) := by
        intro m; induction m with
        | zero => exact ⟨rfl, rfl⟩
        | succ m0 ih =>
          refine ⟨ih.2, ?_⟩
          change 2 * (natHalf m0 + 1) + (if natOddBit m0 then 1 else 0) = m0 + 2
          rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc (2 * natHalf m0) 2,
              Nat.add_comm 2 (if natOddBit m0 then 1 else 0), ← Nat.add_assoc, ih.1]
      intro n; exact (hPair n).1
    unfold natToSkuMask at hEq
    injection hEq with hBit hTail
    have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      change 2 ^ k * 2 = 2 * 2 ^ k; exact Nat.mul_comm _ _
    have hHalfLt : ∀ a : Nat, a < 2 * 2 ^ k → natHalf a < 2 ^ k := fun a ha => by
      cases Nat.lt_or_ge (natHalf a) (2 ^ k) with
      | inl h => exact h
      | inr hGe =>
        have h1' : 2 * 2 ^ k ≤ 2 * natHalf a := Nat.mul_le_mul_left 2 hGe
        have h2' : 2 * natHalf a ≤ a :=
          Nat.le_trans (Nat.le_add_right (2 * natHalf a) (if natOddBit a then 1 else 0))
            (Nat.le_of_eq (hHalfBitDecomp a))
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h1' h2') ha)
    have hDivEq : natHalf n1 = natHalf n2 :=
      skuMask_bit_eq_of_eq k (natHalf n1) (natHalf n2)
        (hHalfLt n1 (hPow ▸ h1)) (hHalfLt n2 (hPow ▸ h2)) hTail
    rw [← hHalfBitDecomp n1, ← hHalfBitDecomp n2, hDivEq, hBit]

private theorem skuFeederFee_union_singleton :
    ∀ (fees : List Nat) (m : SkuMask) (i : Nat),
      skuFeederFee fees (skuMaskUnion m (singletonSkuMask i)) =
        skuFeederFee fees m + (if m.getD i false then 0 else fees.getD i 0) := by
  intro fees
  induction fees with
  | nil =>
    intro m i
    have hZ : ∀ s : SkuMask, skuFeederFee [] s = 0 := fun s => by cases s <;> rfl
    rw [hZ, hZ]
    have hGet : ([].getD i 0) = 0 := by cases i <;> rfl
    rw [hGet]
    cases m.getD i false <;> rfl
  | cons f fs ih =>
    intro m i
    cases i with
    | zero =>
      cases m with
      | nil =>
        have hNil : skuFeederFee fs [] = 0 := by cases fs <;> rfl
        dsimp only [skuMaskUnion, singletonSkuMask, skuFeederFee, List.getD, List.get?, Option.getD]
        rw [hNil, Nat.add_zero, Nat.zero_add]; rfl
      | cons b bs =>
        dsimp only [skuMaskUnion, singletonSkuMask, skuFeederFee, List.getD, List.get?, Option.getD]
        have hUnionNilR : ∀ s : SkuMask, skuMaskUnion s [] = s := fun s => by cases s <;> rfl
        rw [hUnionNilR]
        cases b with
        | true =>
          change f + skuFeederFee fs bs = (f + skuFeederFee fs bs) + 0
          rw [Nat.add_zero]
        | false =>
          change f + skuFeederFee fs bs = (0 + skuFeederFee fs bs) + f
          rw [Nat.zero_add, Nat.add_comm]
    | succ i0 =>
      cases m with
      | nil =>
        have hRec := ih [] i0
        have hNil : skuFeederFee fs [] = 0 := by cases fs <;> rfl
        have hEmptyGet : ([].getD i0 false) = false := by cases i0 <;> rfl
        have hEmptyGetS : ([].getD (i0 + 1) false) = false := rfl
        rw [hNil, Nat.zero_add, hEmptyGet] at hRec
        change 0 + skuFeederFee fs (singletonSkuMask i0) =
          0 + (if ([].getD (i0 + 1) false) then 0 else (f :: fs).getD (i0 + 1) 0)
        rw [hEmptyGetS, Nat.zero_add, Nat.zero_add]
        exact hRec
      | cons b bs =>
        have hOr : (b || false) = b := by cases b <;> rfl
        have hRec := ih bs i0
        change (if (b || false) then f else 0) + skuFeederFee fs (skuMaskUnion bs (singletonSkuMask i0)) =
          ((if b then f else 0) + skuFeederFee fs bs) +
          (if bs.getD i0 false then 0 else fs.getD i0 0)
        rw [hOr, hRec, Nat.add_assoc]

private theorem exists_diff_bit_of_ne_mask :
    ∀ (k : Nat) (m1 m2 : SkuMask), m1.length = k → m2.length = k → m1 ≠ m2 →
      ∃ i : Nat, i < k ∧ m1.getD i false ≠ m2.getD i false
  | 0, [], [], _, _, hNe => False.elim (hNe rfl)
  | 0, _ :: _, _, hL1, _, _ => nomatch hL1
  | 0, [], _ :: _, _, hL2, _ => nomatch hL2
  | k + 1, [], _, hL1, _, _ => nomatch hL1
  | k + 1, _ :: _, [], _, hL2, _ => nomatch hL2
  | k + 1, b1 :: t1, b2 :: t2, hL1, hL2, hNe => by
    by_cases hb : b1 = b2
    · have htNe : t1 ≠ t2 := fun h => hNe (by rw [hb, h])
      have ⟨i0, hi0, hDiff⟩ := exists_diff_bit_of_ne_mask k t1 t2
        (Nat.succ.inj hL1) (Nat.succ.inj hL2) htNe
      exact ⟨i0 + 1, Nat.succ_lt_succ hi0, hDiff⟩
    · exact ⟨0, Nat.zero_lt_succ k, hb⟩

private theorem feeder_dp_prefix_summary_injective
    (fees : List Nat) (K : Nat)
    (hPosFees : ∀ i : Nat, i < K → 0 < fees.getD i 0)
    {α : Type u} (q : TurnkeyCostVal → α) (step : α → TurnkeyCostVal → α) (eval : α → Nat)
    (hExact : ∀ c e : TurnkeyCostVal,
      eval (step (q c) e) = turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine c e))
    (x y : Fin (2 ^ K))
    (hqEq : q { unitMicroUsd := 0, activeSkus := natToSkuMask K x.val } =
            q { unitMicroUsd := 0, activeSkus := natToSkuMask K y.val }) : x = y := by
  have hMaskLen : ∀ (k n : Nat), (natToSkuMask k n).length = k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k0 ih => intro n; exact congrArg Nat.succ (ih (natHalf n))
  have hUnionNil : ∀ m : SkuMask, skuMaskUnion m [] = m := fun m => by cases m <;> rfl
  let cx : TurnkeyCostVal := { unitMicroUsd := 0, activeSkus := natToSkuMask K x.val }
  let cy : TurnkeyCostVal := { unitMicroUsd := 0, activeSkus := natToSkuMask K y.val }
  by_cases hMaskEq : natToSkuMask K x.val = natToSkuMask K y.val
  · exact Fin.ext (skuMask_bit_eq_of_eq K x.val y.val x.isLt y.isLt hMaskEq)
  · have ⟨i, hiK, hBitNe⟩ :=
      exists_diff_bit_of_ne_mask K (natToSkuMask K x.val) (natToSkuMask K y.val)
        (hMaskLen K x.val) (hMaskLen K y.val) hMaskEq
    have hBaseEq : turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine cx { unitMicroUsd := 0, activeSkus := [] }) =
        turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine cy { unitMicroUsd := 0, activeSkus := [] }) := by
      rw [← hExact cx _, ← hExact cy _, hqEq]
    unfold turnkeyTotalMicroUsd TurnkeyCostVal.combine at hBaseEq
    dsimp only [cx, cy] at hBaseEq
    rw [hUnionNil, hUnionNil, Nat.zero_add, Nat.zero_add] at hBaseEq
    let probe : TurnkeyCostVal := { unitMicroUsd := 0, activeSkus := singletonSkuMask i }
    have hProbeEq : turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine cx probe) =
        turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine cy probe) := by
      rw [← hExact cx probe, ← hExact cy probe, hqEq]
    unfold turnkeyTotalMicroUsd TurnkeyCostVal.combine at hProbeEq
    dsimp only [cx, cy, probe] at hProbeEq
    rw [Nat.zero_add, Nat.zero_add, skuFeederFee_union_singleton, skuFeederFee_union_singleton, hBaseEq] at hProbeEq
    have hNatAddLeftCancel : ∀ (a b c : Nat), a + b = a + c → b = c := by
      intro a; induction a with
      | zero => intro b c h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
      | succ a0 ih =>
        intro b c h; rw [Nat.succ_add, Nat.succ_add] at h
        exact ih b c (Nat.succ.inj h)
    have hAddEq : (if (natToSkuMask K x.val).getD i false then 0 else fees.getD i 0) =
        (if (natToSkuMask K y.val).getD i false then 0 else fees.getD i 0) :=
      hNatAddLeftCancel _ _ _ hProbeEq
    have hFeePos : 0 < fees.getD i 0 := hPosFees i hiK
    cases hBx : (natToSkuMask K x.val).getD i false with
    | false =>
      cases hBy : (natToSkuMask K y.val).getD i false with
      | false => exact False.elim (hBitNe (hBx.trans hBy.symm))
      | true =>
        rw [hBx, hBy] at hAddEq
        change fees.getD i 0 = 0 at hAddEq
        rw [hAddEq] at hFeePos; exact nomatch hFeePos
    | true =>
      cases hBy : (natToSkuMask K y.val).getD i false with
      | false =>
        rw [hBx, hBy] at hAddEq
        change 0 = fees.getD i 0 at hAddEq
        rw [← hAddEq] at hFeePos; exact nomatch hFeePos
      | true => exact False.elim (hBitNe (hBx.trans hBy.symm))

/-- **Theorem TKP-NG1 (`turnkey_feeder_dp_exponential_state_lower_bound`)**:
    Formal Myhill–Nerode exponential state-space impossibility theorem for multi-stage SMT feeder
    sharing (`0` axioms):
    Whenever the first `K` catalog SKUs carry strictly positive extended feeder fees
    (`∀ i < K, 0 < fees.getD i 0`):
    1. **Exact `2^K` Myhill–Nerode Injectivity:** ANY state summary `(q, step, eval)` into ANY state
       type `α` that computes exact incremental turnkey cost
       `∀ c e, eval (step (q c) e) = turnkeyTotalMicroUsd fees (c.combine e)` MUST distinguish all
       `2^K` binary SKU masks (`fun x : Fin (2 ^ K) => q ⟨0, natToSkuMask K x.val⟩` is injective!).
    2. **Sub-Exponential DP Impossibility:** For EVERY `M < 2^K`, NO dynamic-programming summary
       into `Fin M` (`q : TurnkeyCostVal → Fin M`) can compute exact multi-stage turnkey PCBA cost! -/
theorem turnkey_feeder_dp_exponential_state_lower_bound
    (fees : List Nat) (K : Nat)
    (hPosFees : ∀ i : Nat, i < K → 0 < fees.getD i 0) :
    (∀ {α : Type u} (q : TurnkeyCostVal → α) (step : α → TurnkeyCostVal → α) (eval : α → Nat),
      (∀ c e : TurnkeyCostVal,
        eval (step (q c) e) = turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine c e)) →
      ∀ x y : Fin (2 ^ K),
        q { unitMicroUsd := 0, activeSkus := natToSkuMask K x.val } =
          q { unitMicroUsd := 0, activeSkus := natToSkuMask K y.val } → x = y) ∧
    (∀ (M : Nat), M < 2 ^ K →
      ¬ ∃ (q : TurnkeyCostVal → Fin M) (step : Fin M → TurnkeyCostVal → Fin M) (eval : Fin M → Nat),
          ∀ c e : TurnkeyCostVal,
            eval (step (q c) e) = turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine c e)) := by
  refine ⟨fun q step eval hExact x y hqEq => feeder_dp_prefix_summary_injective fees K hPosFees q step eval hExact x y hqEq,
          fun M hMLt hEx => ?_⟩
  rcases hEx with ⟨q, step, eval, hExact⟩
  exact fin_pigeonhole_not_injective M (2 ^ K) hMLt
    (fun x => q { unitMicroUsd := 0, activeSkus := natToSkuMask K x.val })
    (fun x y hqEq => feeder_dp_prefix_summary_injective fees K hPosFees q step eval hExact x y hqEq)

/-- Fold monoidal `TurnkeyCostVal.combine` across an arbitrary list of circuit stages. -/
def combineCostList : List TurnkeyCostVal → TurnkeyCostVal
  | [] => { unitMicroUsd := 0, activeSkus := [] }
  | c :: cs => TurnkeyCostVal.combine c (combineCostList cs)

/-- Pointwise addition of two fee/weight vectors (`0`-padded on the shorter side, non-overlapping). -/
def listNatPointwiseAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: listNatPointwiseAdd xs ys

/-- Pointwise subtraction `fees - w` of two fee/weight vectors (`Nat` truncating, non-overlapping). -/
def listNatPointwiseSub : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: listNatPointwiseSub xs ys

/-- Pointwise `≤` feasibility of dual feeder allocation `w ≤ fees` (`0`-padded, non-overlapping). -/
def listNatPointwiseLe : List Nat → List Nat → Prop
  | [], _ => True
  | x :: xs, [] => x = 0 ∧ listNatPointwiseLe xs []
  | x :: xs, y :: ys => x ≤ y ∧ listNatPointwiseLe xs ys

/-- Sum a list of per-stage dual feeder-weight vectors pointwise. -/
def sumWeightVecs : List (List Nat) → List Nat
  | [] => []
  | w :: ws => listNatPointwiseAdd w (sumWeightVecs ws)

/-- Sum of independent per-stage dual-weighted costs `∑_i (unit_i + skuFeederFee w_i mask_i)` (non-overlapping). -/
def dualStageCostSum : List (List Nat) → List TurnkeyCostVal → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | w :: ws, c :: cs => turnkeyTotalMicroUsd w c + dualStageCostSum ws cs

/-- Complementary slackness term 1 (uncharged-stage active slack, non-overlapping):
    `∑_i skuFeederFee w_i (U \ mask_i)` across stages not using an active board SKU in `U`. -/
def dualUnchargedActiveSlack (U : SkuMask) : List (List Nat) → List TurnkeyCostVal → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | w :: ws, c :: cs =>
    skuFeederFee w (skuMaskDiff U c.activeSkus) + dualUnchargedActiveSlack U ws cs

/-- Complementary slackness term 2 (unallocated dual budget slack on active board SKUs `U`):
    `skuFeederFee (fees - ∑_i w_i) U`. -/
def dualBudgetActiveSlack (fees : List Nat) (dualAlloc : List (List Nat)) (U : SkuMask) : Nat :=
  skuFeederFee (listNatPointwiseSub fees (sumWeightVecs dualAlloc)) U

/-- Stagewise membership of a candidate tuple in the multi-stage Cartesian product (non-overlapping). -/
def TupleInStageCands : List TurnkeyCostVal → List (List TurnkeyCostVal) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | c :: cs, C :: Cs => c ∈ C ∧ TupleInStageCands cs Cs

/-- Per-stage independent dual optimality (linear `O(∑_i |C_i|)` check, non-overlapping). -/
def TupleStagewiseDualMin : List (List Nat) → List TurnkeyCostVal → List (List TurnkeyCostVal) → Prop
  | [], [], [] => True
  | w :: ws, opt :: opts, C :: Cs =>
    (∀ c, c ∈ C → turnkeyTotalMicroUsd w opt ≤ turnkeyTotalMicroUsd w c) ∧
    TupleStagewiseDualMin ws opts Cs
  | [], [], _ :: _ => False
  | [], _ :: _, _ => False
  | _ :: _, [], _ => False
  | _ :: _, _ :: _, [] => False

private theorem skuFeederFee_pointwiseAdd :
    ∀ (a b : List Nat) (m : SkuMask),
      skuFeederFee (listNatPointwiseAdd a b) m = skuFeederFee a m + skuFeederFee b m := by
  intro a
  induction a with
  | nil =>
    intro b m
    have hAddNil : listNatPointwiseAdd [] b = b := by cases b <;> rfl
    rw [hAddNil]
    have hZ : skuFeederFee [] m = 0 := by cases m <;> rfl
    rw [hZ, Nat.zero_add]
  | cons x xs ih =>
    intro b m
    cases b with
    | nil =>
      change skuFeederFee (x :: xs) m = skuFeederFee (x :: xs) m + skuFeederFee [] m
      have hZ : skuFeederFee [] m = 0 := by cases m <;> rfl
      rw [hZ, Nat.add_zero]
    | cons y ys =>
      cases m with
      | nil => rfl
      | cons bit bs =>
        change (if bit then x + y else 0) + skuFeederFee (listNatPointwiseAdd xs ys) bs =
          ((if bit then x else 0) + skuFeederFee xs bs) +
          ((if bit then y else 0) + skuFeederFee ys bs)
        rw [ih ys bs, _root_.AxiomaticCircuits.shared_248_n_swap_inner_b]
        cases bit <;> rfl

private theorem skuFeederFee_pointwiseLe_split :
    ∀ (w fees : List Nat) (m : SkuMask),
      listNatPointwiseLe w fees →
      skuFeederFee w m + skuFeederFee (listNatPointwiseSub fees w) m = skuFeederFee fees m := by
  intro w
  induction w with
  | nil =>
    intro fees m _
    have hSubNil : listNatPointwiseSub fees [] = fees := by cases fees <;> rfl
    rw [hSubNil]
    have hZ : skuFeederFee [] m = 0 := by cases m <;> rfl
    rw [hZ, Nat.zero_add]
  | cons x xs ih =>
    intro fees m hLe
    cases fees with
    | nil =>
      cases m with
      | nil => rfl
      | cons bit bs =>
        change ((if bit then x else 0) + skuFeederFee xs bs) + 0 = 0
        rw [hLe.1, Nat.add_zero]
        have hBitZ : (if bit then 0 else 0) = 0 := by cases bit <;> rfl
        rw [hBitZ, Nat.zero_add]
        have hRec := ih [] bs hLe.2
        have hSubEmpty : listNatPointwiseSub [] xs = [] := by cases xs <;> rfl
        have hNil : skuFeederFee [] bs = 0 := by cases bs <;> rfl
        rw [hSubEmpty, hNil, Nat.add_zero] at hRec
        exact hRec
    | cons y ys =>
      cases m with
      | nil => rfl
      | cons bit bs =>
        change ((if bit then x else 0) + skuFeederFee xs bs) +
          ((if bit then y - x else 0) + skuFeederFee (listNatPointwiseSub ys xs) bs) =
          (if bit then y else 0) + skuFeederFee ys bs
        rw [_root_.AxiomaticCircuits.shared_248_n_swap_inner_b, ih ys bs hLe.2]
        cases bit with
        | false => rfl
        | true =>
          have hAddSub : ∀ (a b : Nat), a ≤ b → a + (b - a) = b := by
            intro a; induction a with
            | zero => intro b _; rw [Nat.sub_zero, Nat.zero_add]
            | succ a0 iha =>
              intro b hab; cases b with
              | zero => exact nomatch hab
              | succ b0 => rw [Nat.succ_sub_succ, Nat.succ_add]; exact congrArg Nat.succ (iha b0 (Nat.le_of_succ_le_succ hab))
          change (x + (y - x)) + _ = y + _
          rw [hAddSub x y hLe.1]

/-- **Invented Theorem TKP-OOB1 (`submodular_feeder_primal_dual_gap_and_lagrangian_certificate`)**:
    Exact subtraction-free primal-dual duality and zero-search-tree global optimality certificate
    for multi-stage submodular SMT feeder-sharing optimization (`0` axioms):
    Given any dual-feasible per-stage feeder-weight allocation (`listNatPointwiseLe (sumWeightVecs dualAlloc) fees`):
    1. **Exact Additive Primal-Dual Gap Identity:** For EVERY stage tuple `chosen` of matching length,
       `dualStageCostSum dualAlloc chosen + dualUnchargedActiveSlack U dualAlloc chosen + dualBudgetActiveSlack fees dualAlloc U = turnkeyTotalMicroUsd fees (combineCostList chosen)`
       (where `U := (combineCostList chosen).activeSkus`).
    2. **Universal Weak Lagrangian Duality:** `dualStageCostSum dualAlloc chosen ≤ turnkeyTotalMicroUsd fees (combineCostList chosen)`.
    3. **Zero-Search-Tree Linear-Time Global Optimality (Complementary Slackness):**
       If `opt` independently minimizes each stage's dual cost (`TupleStagewiseDualMin dualAlloc opt stageCands`,
       verifiable in `O(∑_i |C_i|)` time!) AND closes the complementary slackness gap
       (`dualUnchargedActiveSlack U_opt dualAlloc opt = 0 ∧ dualBudgetActiveSlack fees dualAlloc U_opt = 0`),
       then `opt` is **globally optimal over the ENTIRE exponential Cartesian product** `TupleInStageCands cand stageCands`! -/
theorem submodular_feeder_primal_dual_gap_and_lagrangian_certificate
    (fees : List Nat) (dualAlloc : List (List Nat))
    (hDualFeas : listNatPointwiseLe (sumWeightVecs dualAlloc) fees) :
    (∀ chosen : List TurnkeyCostVal, dualAlloc.length = chosen.length →
      let U := (combineCostList chosen).activeSkus
      dualStageCostSum dualAlloc chosen +
        dualUnchargedActiveSlack U dualAlloc chosen +
        dualBudgetActiveSlack fees dualAlloc U =
        turnkeyTotalMicroUsd fees (combineCostList chosen) ∧
      dualStageCostSum dualAlloc chosen ≤
        turnkeyTotalMicroUsd fees (combineCostList chosen)) ∧
    (∀ (stageCands : List (List TurnkeyCostVal)) (opt : List TurnkeyCostVal),
      TupleStagewiseDualMin dualAlloc opt stageCands →
      dualUnchargedActiveSlack (combineCostList opt).activeSkus dualAlloc opt = 0 →
      dualBudgetActiveSlack fees dualAlloc (combineCostList opt).activeSkus = 0 →
      ∀ cand : List TurnkeyCostVal,
        TupleInStageCands cand stageCands →
        turnkeyTotalMicroUsd fees (combineCostList opt) ≤
          turnkeyTotalMicroUsd fees (combineCostList cand)) := by
  have hSubUnionR : ∀ (a b : SkuMask), skuMaskSubset b (skuMaskUnion a b) := by
    intro a; induction a with
    | nil => intro b; exact (skuMaskSubset_refl_and_trans [] b b b []).1
    | cons x _ ih =>
      intro b; cases b with
      | nil => exact trivial
      | cons y ys =>
        refine ⟨fun hy => by rw [hy]; cases x <;> rfl, ih ys⟩
  have hStageGap : ∀ (ws : List (List Nat)) (cs : List TurnkeyCostVal) (U : SkuMask),
      ws.length = cs.length →
      skuMaskSubset (combineCostList cs).activeSkus U →
      dualStageCostSum ws cs + dualUnchargedActiveSlack U ws cs =
        (combineCostList cs).unitMicroUsd + skuFeederFee (sumWeightVecs ws) U := by
    intro ws
    induction ws with
    | nil =>
      intro cs U hLen _
      cases cs with
      | nil =>
        have hZ : skuFeederFee [] U = 0 := by cases U <;> rfl
        change 0 + 0 = 0 + skuFeederFee [] U
        rw [hZ]
      | cons _ _ => exact nomatch hLen
    | cons w ws ih =>
      intro cs U hLen hSubU
      cases cs with
      | nil => exact nomatch hLen
      | cons c cs' =>
        have hSubHead : skuMaskSubset c.activeSkus U :=
          (skuMaskSubset_refl_and_trans [] c.activeSkus (skuMaskUnion c.activeSkus (combineCostList cs').activeSkus) U []).2.1
            (skuMaskSubset_refl_and_trans [] c.activeSkus c.activeSkus c.activeSkus (combineCostList cs').activeSkus).2.2.1
            hSubU
        have hSubTail : skuMaskSubset (combineCostList cs').activeSkus U :=
          (skuMaskSubset_refl_and_trans [] (combineCostList cs').activeSkus
            (skuMaskUnion c.activeSkus (combineCostList cs').activeSkus) U []).2.1
            (hSubUnionR c.activeSkus (combineCostList cs').activeSkus) hSubU
        have hHeadSplit : skuFeederFee w c.activeSkus + skuFeederFee w (skuMaskDiff U c.activeSkus) =
            skuFeederFee w U :=
          ((skuMaskSubset_refl_and_trans w c.activeSkus U U []).2.2.2 hSubHead).1
        have hRec := ih cs' U (Nat.succ.inj hLen) hSubTail
        unfold dualStageCostSum dualUnchargedActiveSlack turnkeyTotalMicroUsd sumWeightVecs combineCostList TurnkeyCostVal.combine
        dsimp only
        rw [skuFeederFee_pointwiseAdd w (sumWeightVecs ws) U]
        calc (c.unitMicroUsd + skuFeederFee w c.activeSkus + dualStageCostSum ws cs') +
              (skuFeederFee w (skuMaskDiff U c.activeSkus) + dualUnchargedActiveSlack U ws cs')
          _ = ((c.unitMicroUsd + skuFeederFee w c.activeSkus) + skuFeederFee w (skuMaskDiff U c.activeSkus)) +
                (dualStageCostSum ws cs' + dualUnchargedActiveSlack U ws cs') :=
              _root_.AxiomaticCircuits.shared_248_n_swap_inner_b _ _ _ _
          _ = (c.unitMicroUsd + (skuFeederFee w c.activeSkus + skuFeederFee w (skuMaskDiff U c.activeSkus))) +
                ((combineCostList cs').unitMicroUsd + skuFeederFee (sumWeightVecs ws) U) := by
              rw [Nat.add_assoc c.unitMicroUsd, hRec]
          _ = (c.unitMicroUsd + skuFeederFee w U) +
                ((combineCostList cs').unitMicroUsd + skuFeederFee (sumWeightVecs ws) U) := by
              rw [hHeadSplit]
          _ = (c.unitMicroUsd + (combineCostList cs').unitMicroUsd) +
                (skuFeederFee w U + skuFeederFee (sumWeightVecs ws) U) :=
              _root_.AxiomaticCircuits.shared_248_n_swap_inner_b _ _ _ _
  have hExactAndWeak : ∀ chosen : List TurnkeyCostVal, dualAlloc.length = chosen.length →
      let U := (combineCostList chosen).activeSkus
      dualStageCostSum dualAlloc chosen +
        dualUnchargedActiveSlack U dualAlloc chosen +
        dualBudgetActiveSlack fees dualAlloc U =
        turnkeyTotalMicroUsd fees (combineCostList chosen) ∧
      dualStageCostSum dualAlloc chosen ≤
        turnkeyTotalMicroUsd fees (combineCostList chosen) := by
    intro chosen hLen
    dsimp only
    let U := (combineCostList chosen).activeSkus
    have hGap := hStageGap dualAlloc chosen U hLen (skuMaskSubset_refl_and_trans [] U U U []).1
    have hFull : dualStageCostSum dualAlloc chosen +
        dualUnchargedActiveSlack U dualAlloc chosen +
        dualBudgetActiveSlack fees dualAlloc U =
        turnkeyTotalMicroUsd fees (combineCostList chosen) := by
      rw [hGap]
      unfold dualBudgetActiveSlack turnkeyTotalMicroUsd
      rw [Nat.add_assoc, skuFeederFee_pointwiseLe_split (sumWeightVecs dualAlloc) fees U hDualFeas]
    refine ⟨hFull, ?_⟩
    rw [← hFull]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hStageDualLe : ∀ (ws : List (List Nat)) (opt cand : List TurnkeyCostVal)
      (Cs : List (List TurnkeyCostVal)),
      TupleStagewiseDualMin ws opt Cs → TupleInStageCands cand Cs →
      ws.length = opt.length ∧ ws.length = cand.length ∧
      dualStageCostSum ws opt ≤ dualStageCostSum ws cand := by
    intro ws
    induction ws with
    | nil =>
      intro opt cand Cs hMin hIn
      cases opt with
      | cons _ _ => exact nomatch hMin
      | nil =>
        cases Cs with
        | cons _ _ => exact nomatch hMin
        | nil =>
          cases cand with
          | cons _ _ => exact nomatch hIn
          | nil => exact ⟨rfl, rfl, Nat.le_refl 0⟩
    | cons w ws ih =>
      intro opt cand Cs hMin hIn
      cases opt with
      | nil => exact nomatch hMin
      | cons o os =>
        cases Cs with
        | nil => exact nomatch hMin
        | cons C Cs' =>
          cases cand with
          | nil => exact nomatch hIn
          | cons c cs =>
            have ⟨hLenO, hLenC, hTailLe⟩ := ih os cs Cs' hMin.2 hIn.2
            exact ⟨congrArg Nat.succ hLenO, congrArg Nat.succ hLenC,
              Nat.add_le_add (hMin.1 c hIn.1) hTailLe⟩
  refine ⟨hExactAndWeak, fun stageCands opt hMin hSlack1 hSlack2 cand hIn => ?_⟩
  have ⟨hLenO, hLenC, hDualLe⟩ := hStageDualLe dualAlloc opt cand stageCands hMin hIn
  have hOptEq := (hExactAndWeak opt hLenO).1
  rw [hSlack1, hSlack2, Nat.add_zero] at hOptEq
  have hCandWeak := (hExactAndWeak cand hLenC).2
  rw [← hOptEq]
  exact Nat.le_trans hDualLe hCandWeak

/-! ## Part 3: Power-Electronics & Analog Synthesis No-Go Obstruction Theorems -/

/-- **Theorem TKP-NG2 (`buck_ripple_loadDump_uncertainty_product_bound`)**:
    Inductor- and output-voltage-invariant Buck uncertainty principle (`0` axioms):
    1. For EVERY `L > 0`, the product of inductor ripple `ΔI_L` and Lyapunov load-dump overshoot
       ceiling `δ_max = L · ΔI² / (2 C V_out)` cancels BOTH `L` and `V_out` identically:
       `syncBuckRipplePp vIn vOut L fSw * ((L * (dI * dI)) / ((2 * C) * vOut)) = ((vIn - vOut) * (dI * dI)) / (((2 * C) * fSw) * vIn)`.
    2. **Simultaneous Spec Impossibility:** Whenever `epsI * epsV < ((vIn - vOut) * (dI * dI)) / (((2 * C) * fSw) * vIn)`,
       NO inductor `L > 0` in ANY finite or infinite catalog can simultaneously meet both bounds! -/
theorem buck_ripple_loadDump_uncertainty_product_bound
    {F : Type u} [OrderedField F]
    {vIn vOut C fSw dI epsI epsV : F}
    (hvOutPos : (0 : F) < vOut) (hvInPos : (0 : F) < vIn) (hvOutLe : vOut ≤ vIn)
    (hCPos : (0 : F) < C) (hfPos : (0 : F) < fSw)
    (hEpsI : (0 : F) ≤ epsI) :
    (∀ L : F, (0 : F) < L →
      syncBuckRipplePp vIn vOut L fSw * ((L * (dI * dI)) / ((2 * C) * vOut)) =
        ((vIn - vOut) * (dI * dI)) / (((2 * C) * fSw) * vIn)) ∧
    (epsI * epsV < ((vIn - vOut) * (dI * dI)) / (((2 * C) * fSw) * vIn) →
      ¬ ∃ L : F, (0 : F) < L ∧
        syncBuckRipplePp vIn vOut L fSw ≤ epsI ∧
        (L * (dI * dI)) / ((2 * C) * vOut) ≤ epsV) := by
  have h2CPos : (0 : F) < 2 * C := OrderedField.mul_pos _root_.AxiomaticCircuits.two_pos hCPos
  have hInvMul : ∀ {p q : F}, p ≠ 0 → q ≠ 0 → inv (p * q) = inv p * inv q := fun {p q} hp hq => by
    have hProd : (p * q) * (inv p * inv q) = 1 := by
      rw [mul_assoc p q (inv p * inv q), ← mul_assoc q (inv p) (inv q), mul_comm q (inv p),
          mul_assoc (inv p) q (inv q), ← mul_assoc p (inv p), mul_inv_cancel hp,
          mul_inv_cancel hq, one_mul]
    have hNe : p * q ≠ 0 := fun h0 => by
      have h1 : (p * q) * (inv p * inv q) = 0 := by rw [h0, zero_mul]
      exact NonOrderedField.zero_ne_one (h1.symm.trans hProd)
    calc inv (p * q) = inv (p * q) * 1 := (mul_one _).symm
      _ = inv (p * q) * ((p * q) * (inv p * inv q)) := by rw [hProd]
      _ = (inv (p * q) * (p * q)) * (inv p * inv q) := (mul_assoc _ _ _).symm
      _ = 1 * (inv p * inv q) := by rw [inv_mul_cancel hNe]
      _ = inv p * inv q := one_mul _
  have hProdId : ∀ L : F, (0 : F) < L →
      syncBuckRipplePp vIn vOut L fSw * ((L * (dI * dI)) / ((2 * C) * vOut)) =
        ((vIn - vOut) * (dI * dI)) / (((2 * C) * fSw) * vIn) := by
    intro L hL
    unfold syncBuckRipplePp
    have hLNe : L ≠ 0 := ne_of_gt hL
    have hfNe : fSw ≠ 0 := ne_of_gt hfPos
    have hvInNe : vIn ≠ 0 := ne_of_gt hvInPos
    have hvOutNe : vOut ≠ 0 := ne_of_gt hvOutPos
    have h2CNe : (2 * C) ≠ 0 := ne_of_gt h2CPos
    have hLFNe : L * fSw ≠ 0 := ne_of_gt (OrderedField.mul_pos hL hfPos)
    have h2CfNe : (2 * C) * fSw ≠ 0 := ne_of_gt (OrderedField.mul_pos h2CPos hfPos)
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        hInvMul hLFNe hvInNe, hInvMul hLNe hfNe, hInvMul h2CNe hvOutNe,
        hInvMul h2CfNe hvInNe, hInvMul h2CNe hfNe]
    calc (vOut * (vIn - vOut)) * ((inv L * inv fSw) * inv vIn) *
            ((L * (dI * dI)) * (inv (2 * C) * inv vOut))
      _ = ((vOut * inv vOut) * (L * inv L)) *
            (((vIn - vOut) * (dI * dI)) * ((inv (2 * C) * inv fSw) * inv vIn)) := by
          -- Step-by-step associative/commutative grouping of the 8 factors
          have hA : (vOut * (vIn - vOut)) * ((inv L * inv fSw) * inv vIn) =
              vOut * (inv L * ((vIn - vOut) * (inv fSw * inv vIn))) := by
            rw [mul_assoc vOut (vIn - vOut),
                mul_assoc (inv L) (inv fSw) (inv vIn),
                ← mul_assoc (vIn - vOut) (inv L) (inv fSw * inv vIn),
                mul_comm (vIn - vOut) (inv L),
                mul_assoc (inv L) (vIn - vOut) (inv fSw * inv vIn)]
          have hB : (L * (dI * dI)) * (inv (2 * C) * inv vOut) =
              inv vOut * (L * ((dI * dI) * inv (2 * C))) := by
            rw [mul_comm (inv (2 * C)) (inv vOut), ← mul_assoc (L * (dI * dI)) (inv vOut) (inv (2 * C)),
                mul_comm (L * (dI * dI)) (inv vOut), mul_assoc (inv vOut) (L * (dI * dI)) (inv (2 * C)),
                mul_assoc L (dI * dI) (inv (2 * C))]
          rw [hA, hB]
          have hStep1 :
              (vOut * (inv L * ((vIn - vOut) * (inv fSw * inv vIn)))) *
                (inv vOut * (L * ((dI * dI) * inv (2 * C)))) =
              (vOut * inv vOut) *
                ((inv L * ((vIn - vOut) * (inv fSw * inv vIn))) * (L * ((dI * dI) * inv (2 * C)))) := by
            rw [mul_assoc vOut, ← mul_assoc (inv L * _ ) (inv vOut),
                mul_comm (inv L * _) (inv vOut), mul_assoc (inv vOut),
                ← mul_assoc vOut (inv vOut)]
          rw [hStep1, mul_assoc (vOut * inv vOut)]
          apply congrArg (fun z => (vOut * inv vOut) * z)
          have hStep2 :
              (inv L * ((vIn - vOut) * (inv fSw * inv vIn))) * (L * ((dI * dI) * inv (2 * C))) =
              (L * inv L) * (((vIn - vOut) * (inv fSw * inv vIn)) * ((dI * dI) * inv (2 * C))) := by
            rw [mul_assoc (inv L), ← mul_assoc ((vIn - vOut) * _) L,
                mul_comm ((vIn - vOut) * _) L, mul_assoc L, ← mul_assoc (inv L) L, mul_comm (inv L) L]
          rw [hStep2]
          apply congrArg (fun z => (L * inv L) * z)
          rw [mul_assoc (vIn - vOut) (inv fSw * inv vIn) ((dI * dI) * inv (2 * C)),
              ← mul_assoc (inv fSw * inv vIn) (dI * dI) (inv (2 * C)),
              mul_comm (inv fSw * inv vIn) (dI * dI),
              mul_assoc (dI * dI) (inv fSw * inv vIn) (inv (2 * C)),
              ← mul_assoc (vIn - vOut) (dI * dI),
              mul_comm (inv fSw * inv vIn) (inv (2 * C)),
              ← mul_assoc (inv (2 * C)) (inv fSw) (inv vIn)]
      _ = ((vIn - vOut) * (dI * dI)) * ((inv (2 * C) * inv fSw) * inv vIn) := by
          rw [mul_inv_cancel hvOutNe, mul_inv_cancel hLNe, one_mul, one_mul]
  refine ⟨hProdId, fun hFloor ⟨L, hLPos, hI, hV⟩ => ?_⟩
  have hDipNonneg : (0 : F) ≤ syncBuckRipplePp vIn vOut L fSw := by
    unfold syncBuckRipplePp
    rw [div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (le_of_lt hvOutPos) (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hvOutLe))
      (le_of_lt (inv_pos (OrderedField.mul_pos (OrderedField.mul_pos hLPos hfPos) hvInPos)))
  have hDelNonneg : (0 : F) ≤ (L * (dI * dI)) / ((2 * C) * vOut) := by
    rw [div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt hLPos) (_root_.AxiomaticCircuits.sq_nonneg dI))
      (le_of_lt (inv_pos (OrderedField.mul_pos h2CPos hvOutPos)))
  have hProdLe : syncBuckRipplePp vIn vOut L fSw * ((L * (dI * dI)) / ((2 * C) * vOut)) ≤ epsI * epsV :=
    _root_.AxiomaticCircuits.hyst_le_trans
      (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hI hDelNonneg)
      (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left hEpsI hV)
  rw [hProdId L hLPos] at hProdLe
  have hFalse : epsI * epsV < epsI * epsV :=
    match (OrderedField.le_def _ _).1 hProdLe with
    | .inl hlt => OrderedField.lt_trans hFloor hlt
    | .inr heq => heq ▸ hFloor
  exact OrderedField.lt_irrefl (epsI * epsV) hFalse

/-- **Theorem TKP-NG3A (`electrothermal_supercritical_runaway_obstruction`)**:
    Supercritical positive-TCR thermal runaway impossibility (`0` axioms):
    Let `κ := R_θ I² R_0 α` and `Δ₀ := R_θ (P_fixed + I² R_0)`.
    Whenever `1 ≤ κ` and `0 < Δ₀`:
    1. **No Finite Equilibrium:** There does NOT exist ANY `T* ≥ T_amb` solving `Φ(T*) = T*`.
    2. **Unbounded Linear Picard Divergence:** For ALL `n : Nat` and ALL `T₀ ≥ T_amb`,
       `T_amb + n · Δ₀ ≤ Φⁿ(T₀)` (guaranteeing thermal destruction past ANY finite ceiling `T_Jmax`!). -/
theorem electrothermal_supercritical_runaway_obstruction
    {F : Type u} [OrderedField F]
    (tAmb rTheta pFixed iLoad r0 alpha : F)
    (hKappaGe1 : (1 : F) ≤ rTheta * ((iLoad * iLoad) * (r0 * alpha)))
    (hDelta0Pos : (0 : F) < rTheta * (pFixed + (iLoad * iLoad) * r0)) :
    let delta0 := rTheta * (pFixed + (iLoad * iLoad) * r0)
    (¬ ∃ tStar : F, tAmb ≤ tStar ∧ electrothermalMap tAmb rTheta pFixed iLoad r0 alpha tStar = tStar) ∧
    (∀ (n : Nat) (T0 : F), tAmb ≤ T0 →
      tAmb + _root_.AxiomaticCircuits.smc_natCastField n * delta0 ≤
        electrothermalIter tAmb rTheta pFixed iLoad r0 alpha n T0) := by
  intro delta0
  let kappa : F := rTheta * ((iLoad * iLoad) * (r0 * alpha))
  have hMapSplit : ∀ T : F,
      electrothermalMap tAmb rTheta pFixed iLoad r0 alpha T =
        tAmb + delta0 + kappa * (T - tAmb) := fun T => by
    unfold electrothermalMap
    dsimp only [delta0, kappa]
    rw [mul_add r0 1 (alpha * (T - tAmb)), mul_one,
        mul_add (iLoad * iLoad) r0 (r0 * (alpha * (T - tAmb))),
        ← add_assoc pFixed ((iLoad * iLoad) * r0),
        mul_add rTheta (pFixed + (iLoad * iLoad) * r0),
        ← add_assoc tAmb (rTheta * (pFixed + (iLoad * iLoad) * r0)),
        ← mul_assoc r0 alpha (T - tAmb),
        ← mul_assoc (iLoad * iLoad) (r0 * alpha) (T - tAmb),
        ← mul_assoc rTheta ((iLoad * iLoad) * (r0 * alpha)) (T - tAmb)]
  have hStepGe : ∀ T : F, tAmb ≤ T →
      T + delta0 ≤ electrothermalMap tAmb rTheta pFixed iLoad r0 alpha T := fun T hT => by
    rw [hMapSplit T]
    have hDiffNonneg : (0 : F) ≤ T - tAmb := _root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hT
    have hKMul : 1 * (T - tAmb) ≤ kappa * (T - tAmb) :=
      _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hKappaGe1 hDiffNonneg
    rw [one_mul] at hKMul
    have hLhs : T + delta0 = tAmb + delta0 + (T - tAmb) := by
      rw [add_assoc tAmb delta0 (T - tAmb), add_comm delta0 (T - tAmb),
          ← add_assoc tAmb (T - tAmb) delta0, sub_eq_add_neg, add_comm T (-tAmb),
          ← add_assoc tAmb (-tAmb) T, add_neg_cancel, zero_add]
    rw [hLhs]
    exact _root_.AxiomaticCircuits.hyst_add_le_add (le_refl (tAmb + delta0)) hKMul
  have hNoEq : ¬ ∃ tStar : F, tAmb ≤ tStar ∧
      electrothermalMap tAmb rTheta pFixed iLoad r0 alpha tStar = tStar := by
    rintro ⟨tStar, hGe, hFix⟩
    have hGeStep := hStepGe tStar hGe
    rw [hFix] at hGeStep
    have hLt : tStar < tStar + delta0 := by
      have h := OrderedField.add_lt_add_left hDelta0Pos tStar
      rw [add_zero] at h; exact h
    have hContra : tStar < tStar :=
      match (OrderedField.le_def _ _).1 hGeStep with
      | .inl h => OrderedField.lt_trans hLt h
      | .inr heq => by rw [heq] at hLt; exact hLt
    exact OrderedField.lt_irrefl tStar hContra
  have hDiv : ∀ (n : Nat) (T0 : F), tAmb ≤ T0 →
      tAmb + _root_.AxiomaticCircuits.smc_natCastField n * delta0 ≤
        electrothermalIter tAmb rTheta pFixed iLoad r0 alpha n T0 := by
    intro n
    induction n with
    | zero =>
      intro T0 hT0
      change tAmb + (0 : F) * delta0 ≤ T0
      rw [zero_mul, add_zero]
      exact hT0
    | succ n0 ih =>
      intro T0 hT0
      have hPrev := ih T0 hT0
      have hNatPos : (0 : F) ≤ _root_.AxiomaticCircuits.smc_natCastField n0 := by
        clear hPrev ih
        induction n0 with
        | zero => exact le_refl 0
        | succ k ihk =>
          change (0 : F) ≤ _root_.AxiomaticCircuits.smc_natCastField k + 1
          exact add_nonneg ihk (le_of_lt OrderedField.zero_lt_one)
      have hPrevGeAmb : tAmb ≤ electrothermalIter tAmb rTheta pFixed iLoad r0 alpha n0 T0 := by
        have h0 : tAmb + 0 ≤ tAmb + _root_.AxiomaticCircuits.smc_natCastField n0 * delta0 :=
          _root_.AxiomaticCircuits.hyst_add_le_add (le_refl tAmb) (mul_nonneg hNatPos (le_of_lt hDelta0Pos))
        rw [add_zero] at h0
        exact _root_.AxiomaticCircuits.hyst_le_trans h0 hPrev
      have hStep := hStepGe _ hPrevGeAmb
      have hSuccCast : _root_.AxiomaticCircuits.smc_natCastField (n0 + 1) * delta0 =
          _root_.AxiomaticCircuits.smc_natCastField n0 * delta0 + delta0 := by
        change (_root_.AxiomaticCircuits.smc_natCastField n0 + 1) * delta0 = _
        rw [NonOrderedField.right_distrib, one_mul]
      change tAmb + _root_.AxiomaticCircuits.smc_natCastField (n0 + 1) * delta0 ≤
        electrothermalMap tAmb rTheta pFixed iLoad r0 alpha
          (electrothermalIter tAmb rTheta pFixed iLoad r0 alpha n0 T0)
      rw [hSuccCast, ← add_assoc]
      exact _root_.AxiomaticCircuits.hyst_le_trans
        (_root_.AxiomaticCircuits.hyst_add_le_add hPrev (le_refl delta0)) hStep
  exact ⟨hNoEq, hDiv⟩

/-- **Theorem TKP-NG3B (`ldo_efficiency_and_thermal_dissipation_bound`)**:
    Linear-regulator efficiency ceiling and thermal-wall impossibility (`0` axioms):
    For any `0 < V_out < V_in`, `0 < I_L`, `0 ≤ I_Q`, `0 < R_θJA`:
    1. **Efficiency Ceiling:** `(V_out * I_L) / (V_in * (I_L + I_Q)) ≤ V_out / V_in` (no LDO can beat `V_out/V_in`).
    2. **Thermal Overrun Wall:** Whenever `T_Jmax - T_amb < R_θJA * ((V_in - V_out) * I_L)`, EVERY LDO
       with thermal resistance `R_θJA` and ANY quiescent current `I_Q ≥ 0` strictly violates `T_Jmax`! -/
theorem ldo_efficiency_and_thermal_dissipation_bound
    {F : Type u} [OrderedField F]
    {vIn vOut iLoad iQ rThetaJa tAmb tJMax : F}
    (hvOutPos : (0 : F) < vOut) (hvOutLt : vOut < vIn)
    (hiLoadPos : (0 : F) < iLoad) (hiQNonneg : (0 : F) ≤ iQ)
    (hrThetaPos : (0 : F) < rThetaJa) :
    ((vOut * iLoad) / (vIn * (iLoad + iQ)) ≤ vOut / vIn) ∧
    (tJMax - tAmb < rThetaJa * ((vIn - vOut) * iLoad) →
      tJMax < tAmb + rThetaJa * ((vIn - vOut) * iLoad + vIn * iQ)) := by
  have hvInPos : (0 : F) < vIn := OrderedField.lt_trans hvOutPos hvOutLt
  have hILSumPos : (0 : F) < iLoad + iQ := add_pos_of_pos_of_nonneg hiLoadPos hiQNonneg
  have hILeSum : iLoad ≤ iLoad + iQ := by
    have h := _root_.AxiomaticCircuits.hyst_add_le_add (le_refl iLoad) hiQNonneg
    rw [add_zero] at h; exact h
  have hEff : (vOut * iLoad) / (vIn * (iLoad + iQ)) ≤ vOut / vIn := by
    have hDenLe : vIn * iLoad ≤ vIn * (iLoad + iQ) :=
      _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt hvInPos) hILeSum
    have hInvLe : inv (vIn * (iLoad + iQ)) ≤ inv (vIn * iLoad) :=
      _root_.AxiomaticCircuits.shared_138_inv_le_inv_of_pos (OrderedField.mul_pos hvInPos hiLoadPos) hDenLe
    have hEqR : (vOut * iLoad) * inv (vIn * iLoad) = vOut / vIn := by
      have hInvMul : inv (vIn * iLoad) = inv vIn * inv iLoad := by
        have hP : (vIn * iLoad) * (inv vIn * inv iLoad) = 1 := by
          rw [mul_assoc vIn iLoad (inv vIn * inv iLoad), ← mul_assoc iLoad (inv vIn) (inv iLoad),
              mul_comm iLoad (inv vIn), mul_assoc (inv vIn) iLoad (inv iLoad), ← mul_assoc vIn (inv vIn),
              mul_inv_cancel (ne_of_gt hvInPos), mul_inv_cancel (ne_of_gt hiLoadPos), one_mul]
        calc inv (vIn * iLoad) = inv (vIn * iLoad) * 1 := (mul_one _).symm
          _ = inv (vIn * iLoad) * ((vIn * iLoad) * (inv vIn * inv iLoad)) := by rw [hP]
          _ = (inv (vIn * iLoad) * (vIn * iLoad)) * (inv vIn * inv iLoad) := (mul_assoc _ _ _).symm
          _ = 1 * (inv vIn * inv iLoad) := by rw [inv_mul_cancel (ne_of_gt (OrderedField.mul_pos hvInPos hiLoadPos))]
          _ = inv vIn * inv iLoad := one_mul _
      rw [hInvMul, div_eq_mul_inv, mul_assoc vOut iLoad (inv vIn * inv iLoad),
          ← mul_assoc iLoad (inv vIn) (inv iLoad), mul_comm iLoad (inv vIn),
          mul_assoc (inv vIn) iLoad (inv iLoad), mul_inv_cancel (ne_of_gt hiLoadPos), mul_one]
    rw [div_eq_mul_inv, ← hEqR]
    exact _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left
      (le_of_lt (OrderedField.mul_pos hvOutPos hiLoadPos)) hInvLe
  refine ⟨hEff, fun hWall => ?_⟩
  have hQNonneg : (0 : F) ≤ rThetaJa * (vIn * iQ) :=
    mul_nonneg (le_of_lt hrThetaPos) (mul_nonneg (le_of_lt hvInPos) hiQNonneg)
  have hAddAmb := OrderedField.add_lt_add_left hWall tAmb
  have hCancel : tAmb + (tJMax - tAmb) = tJMax := by
    rw [sub_eq_add_neg, add_comm tJMax (-tAmb), ← add_assoc, add_neg_cancel, zero_add]
  rw [hCancel] at hAddAmb
  rw [mul_add rThetaJa ((vIn - vOut) * iLoad) (vIn * iQ), ← add_assoc]
  cases (OrderedField.le_def 0 (rThetaJa * (vIn * iQ))).1 hQNonneg with
  | inr hZ => rw [← hZ, add_zero]; exact hAddAmb
  | inl hP =>
    have hMore := OrderedField.add_lt_add_left hP (tAmb + rThetaJa * ((vIn - vOut) * iLoad))
    rw [add_zero] at hMore
    exact OrderedField.lt_trans hAddAmb hMore

/-- **Theorem TKP-NG4A (`divider_tolerance_precision_lower_bound`)**:
    Scale-invariant resistive feedback-divider accuracy floor (`0` axioms):
    For any `V_ref > 0`, `R_bot > 0`, nominal ratio `ρ = R_top / R_bot > 0`, and resistor tolerance
    `0 < τ_R < 1`, the worst-case upper corner `(R_top⁺ = (1 + τ_R) R_top, R_bot⁻ = (1 - τ_R) R_bot)`
    has exact scale-invariant fractional error
    `(V_out⁺ - V_out_nom) / V_out_nom = (2 * τ_R * ρ) / ((1 + ρ) * (1 - τ_R))`.
    Hence whenever `τ_spec < (2 * τ_R * ρ) / ((1 + ρ) * (1 - τ_R))`, NO pair of `±τ_R` resistors
    at ANY impedance scale `R_bot > 0` can meet the output-voltage tolerance! -/
theorem divider_tolerance_precision_lower_bound
    {F : Type u} [OrderedField F]
    {vRef rho tauR tauSpec : F}
    (hvRefPos : (0 : F) < vRef) (hRhoPos : (0 : F) < rho)
    (_hTauPos : (0 : F) < tauR) (hTauLt1 : tauR < 1) :
    (∀ rBot : F, (0 : F) < rBot →
      let rTop := rho * rBot
      let vNom := vRef * (1 + rTop / rBot)
      let vHi  := vRef * (1 + ((1 + tauR) * rTop) / ((1 - tauR) * rBot))
      (vHi - vNom) / vNom = ((2 * tauR) * rho) / ((1 + rho) * (1 - tauR))) ∧
    (tauSpec < ((2 * tauR) * rho) / ((1 + rho) * (1 - tauR)) →
      ¬ ∃ rBot : F, (0 : F) < rBot ∧
        let rTop := rho * rBot
        let vNom := vRef * (1 + rTop / rBot)
        let vHi  := vRef * (1 + ((1 + tauR) * rTop) / ((1 - tauR) * rBot))
        (vHi - vNom) / vNom ≤ tauSpec) := by
  have h1mTauPos : (0 : F) < 1 - tauR := by
    have h := OrderedField.add_lt_add_left hTauLt1 (-tauR)
    rw [neg_add_cancel, add_comm (-tauR) 1, ← sub_eq_add_neg] at h; exact h
  have h1pRhoPos : (0 : F) < 1 + rho := add_pos OrderedField.zero_lt_one hRhoPos
  have hInvMul : ∀ {p q : F}, p ≠ 0 → q ≠ 0 → inv (p * q) = inv p * inv q := fun {p q} hp hq => by
    have hProd : (p * q) * (inv p * inv q) = 1 := by
      rw [mul_assoc p q (inv p * inv q), ← mul_assoc q (inv p) (inv q), mul_comm q (inv p),
          mul_assoc (inv p) q (inv q), ← mul_assoc p (inv p), mul_inv_cancel hp,
          mul_inv_cancel hq, one_mul]
    have hNe : p * q ≠ 0 := fun h0 => by
      have h1 : (p * q) * (inv p * inv q) = 0 := by rw [h0, zero_mul]
      exact NonOrderedField.zero_ne_one (h1.symm.trans hProd)
    calc inv (p * q) = inv (p * q) * 1 := (mul_one _).symm
      _ = inv (p * q) * ((p * q) * (inv p * inv q)) := by rw [hProd]
      _ = (inv (p * q) * (p * q)) * (inv p * inv q) := (mul_assoc _ _ _).symm
      _ = 1 * (inv p * inv q) := by rw [inv_mul_cancel hNe]
      _ = inv p * inv q := one_mul _
  have hExact : ∀ rBot : F, (0 : F) < rBot →
      let rTop := rho * rBot
      let vNom := vRef * (1 + rTop / rBot)
      let vHi  := vRef * (1 + ((1 + tauR) * rTop) / ((1 - tauR) * rBot))
      (vHi - vNom) / vNom = ((2 * tauR) * rho) / ((1 + rho) * (1 - tauR)) := by
    intro rBot hrBot
    dsimp only
    have hrBotNe : rBot ≠ 0 := ne_of_gt hrBot
    have h1mTauNe : 1 - tauR ≠ 0 := ne_of_gt h1mTauPos
    have h1pRhoNe : 1 + rho ≠ 0 := ne_of_gt h1pRhoPos
    have hvRefNe : vRef ≠ 0 := ne_of_gt hvRefPos
    have hRatioNom : (rho * rBot) / rBot = rho := by
      rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hrBotNe, mul_one]
    have hRatioHi : ((1 + tauR) * (rho * rBot)) / ((1 - tauR) * rBot) =
        ((1 + tauR) * rho) / (1 - tauR) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, hInvMul h1mTauNe hrBotNe,
          ← mul_assoc (1 + tauR) rho rBot, mul_assoc ((1 + tauR) * rho) rBot (inv (1 - tauR) * inv rBot),
          ← mul_assoc rBot (inv (1 - tauR)) (inv rBot), mul_comm rBot (inv (1 - tauR)),
          mul_assoc (inv (1 - tauR)) rBot (inv rBot), mul_inv_cancel hrBotNe, mul_one]
    rw [hRatioNom, hRatioHi]
    have hDiffFrac : ((1 + tauR) * rho) / (1 - tauR) - rho = ((2 * tauR) * rho) / (1 - tauR) := by
      have hRhoAs : rho = (rho * (1 - tauR)) / (1 - tauR) := by
        rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel h1mTauNe, mul_one]
      have hNum : (1 + tauR) * rho - rho * (1 - tauR) = (2 * tauR) * rho := by
        have h2 : (2 : F) = 1 + 1 := rfl
        rw [mul_comm rho (1 - tauR), sub_eq_add_neg,
            ← _root_.AxiomaticCircuits.shared_828_neg_mul, ← NonOrderedField.right_distrib]
        apply congrArg (fun z => z * rho)
        rw [sub_eq_add_neg, _root_.AxiomaticCircuits.shared_631_foc_neg_add]
        have hNN : -(-tauR) = tauR := by
          calc -(-tauR) = -(-tauR) + 0 := (add_zero _).symm
            _ = -(-tauR) + (-tauR + tauR) := by rw [neg_add_cancel]
            _ = (-(-tauR) + -tauR) + tauR := (add_assoc _ _ _).symm
            _ = 0 + tauR := by rw [neg_add_cancel]
            _ = tauR := zero_add tauR
        rw [hNN, add_assoc 1 tauR, add_comm tauR (-1 + tauR),
            ← add_assoc 1 (-1 + tauR) tauR, ← add_assoc 1 (-1) tauR,
            add_neg_cancel, zero_add, h2, NonOrderedField.right_distrib, one_mul]
      calc ((1 + tauR) * rho) / (1 - tauR) - rho
        _ = ((1 + tauR) * rho) / (1 - tauR) - (rho * (1 - tauR)) / (1 - tauR) := by
            conv => lhs; rhs; rw [hRhoAs]
        _ = ((1 + tauR) * rho - rho * (1 - tauR)) * inv (1 - tauR) := by
            rw [div_eq_mul_inv, div_eq_mul_inv,
                sub_eq_add_neg (((1 + tauR) * rho) * inv (1 - tauR)),
                ← _root_.AxiomaticCircuits.shared_828_neg_mul,
                ← NonOrderedField.right_distrib, ← sub_eq_add_neg]
        _ = ((2 * tauR) * rho) / (1 - tauR) := by rw [hNum, div_eq_mul_inv]
    have hSubV : vRef * (1 + ((1 + tauR) * rho) / (1 - tauR)) - vRef * (1 + rho) =
        vRef * (((2 * tauR) * rho) / (1 - tauR)) := by
      rw [sub_eq_add_neg, ← _root_.AxiomaticCircuits.shared_614_mul_neg, ← mul_add]
      apply congrArg (fun z => vRef * z)
      rw [_root_.AxiomaticCircuits.shared_631_foc_neg_add,
          add_assoc 1 (((1 + tauR) * rho) / (1 - tauR)),
          add_comm (((1 + tauR) * rho) / (1 - tauR)) (-1 + -rho),
          ← add_assoc 1 (-1 + -rho) (((1 + tauR) * rho) / (1 - tauR)),
          ← add_assoc 1 (-1) (-rho), add_neg_cancel, zero_add,
          add_comm (-rho), ← sub_eq_add_neg, hDiffFrac]
    rw [hSubV, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        hInvMul hvRefNe h1pRhoNe, hInvMul h1pRhoNe h1mTauNe]
    calc (vRef * (((2 * tauR) * rho) * inv (1 - tauR))) * (inv vRef * inv (1 + rho))
      _ = (vRef * inv vRef) * ((((2 * tauR) * rho) * inv (1 - tauR)) * inv (1 + rho)) := by
          rw [mul_assoc vRef, ← mul_assoc (((2 * tauR) * rho) * inv (1 - tauR)) (inv vRef),
              mul_comm (((2 * tauR) * rho) * inv (1 - tauR)) (inv vRef),
              mul_assoc (inv vRef), ← mul_assoc vRef (inv vRef)]
      _ = ((2 * tauR) * rho) * (inv (1 + rho) * inv (1 - tauR)) := by
          rw [mul_inv_cancel hvRefNe, one_mul, mul_assoc ((2 * tauR) * rho),
              mul_comm (inv (1 - tauR)) (inv (1 + rho))]
  refine ⟨hExact, fun hFloor ⟨rBot, hrBot, hLe⟩ => ?_⟩
  have hEq := hExact rBot hrBot
  dsimp only at hEq hLe
  rw [hEq] at hLe
  have hContra : tauSpec < tauSpec :=
    match (OrderedField.le_def _ _).1 hLe with
    | .inl h => OrderedField.lt_trans hFloor h
    | .inr heq => heq ▸ hFloor
  exact OrderedField.lt_irrefl tauSpec hContra

/-- Squared quality factor of any 2-pole passive RC network `(s + p₁)(s + p₂)` (`p₁, p₂ > 0`). -/
def passiveRcQualityFactorSq {F : Type u} [OrderedField F] (p1 p2 : F) : F :=
  (p1 * p2) / ((p1 + p2) * (p1 + p2))

/-- **Theorem TKP-NG4B (`passive_rc_real_pole_quality_factor_bound`)**:
    Universal passive-RC real-pole `Q ≤ 1/2` barrier (`0` axioms):
    1. Exact AM–GM algebraic identity: `(p₁ + p₂)² - 4 p₁ p₂ = (p₁ - p₂)² ≥ 0`.
    2. For ALL `p₁, p₂ > 0`, `passiveRcQualityFactorSq p₁ p₂ ≤ 1 / 4`, with equality iff `p₁ = p₂`.
    3. **Butterworth Impossibility:** NO passive RC network (`p₁, p₂ > 0`) can achieve `Q² ≥ 1 / 2`
       (active gain or inductance is mathematically mandatory for Butterworth / peaking filters!). -/
theorem passive_rc_real_pole_quality_factor_bound
    {F : Type u} [OrderedField F] (p1 p2 : F)
    (hp1 : (0 : F) < p1) (hp2 : (0 : F) < p2) :
    ((p1 + p2) * (p1 + p2) - 4 * (p1 * p2) = (p1 - p2) * (p1 - p2)) ∧
    passiveRcQualityFactorSq p1 p2 ≤ 1 / 4 ∧
    (passiveRcQualityFactorSq p1 p2 = 1 / 4 ↔ p1 = p2) ∧
    (¬ ((1 / 2 : F) ≤ passiveRcQualityFactorSq p1 p2)) := by
  have h2 : (2 : F) = 1 + 1 := rfl
  have h4 : (4 : F) = 2 + 2 := rfl
  have hNegNeg : ∀ u : F, -(-u) = u := fun u => by
    calc -(-u) = -(-u) + 0 := (add_zero _).symm
      _ = -(-u) + (-u + u) := by rw [neg_add_cancel]
      _ = (-(-u) + -u) + u := (add_assoc _ _ _).symm
      _ = 0 + u := by rw [neg_add_cancel]
      _ = u := zero_add u
  have hSumSq : (p1 + p2) * (p1 + p2) = p1 * p1 + (2 * (p1 * p2) + p2 * p2) := by
    rw [NonOrderedField.right_distrib, mul_add, mul_add, mul_comm p2 p1,
        add_assoc (p1 * p1) (p1 * p2), ← add_assoc (p1 * p2) (p1 * p2) (p2 * p2),
        ← mul_one (p1 * p2), mul_comm (p1 * p2) 1, ← NonOrderedField.right_distrib, ← h2, one_mul]
  have hDiffSq : (p1 - p2) * (p1 - p2) = p1 * p1 + (-(2 * (p1 * p2)) + p2 * p2) := by
    rw [sub_eq_add_neg, NonOrderedField.right_distrib, mul_add, mul_add,
        _root_.AxiomaticCircuits.shared_614_mul_neg,
        _root_.AxiomaticCircuits.shared_828_neg_mul,
        _root_.AxiomaticCircuits.shared_828_neg_mul,
        _root_.AxiomaticCircuits.shared_614_mul_neg, hNegNeg,
        mul_comm p2 p1, add_assoc (p1 * p1) (-(p1 * p2)),
        ← add_assoc (-(p1 * p2)) (-(p1 * p2)) (p2 * p2),
        ← _root_.AxiomaticCircuits.shared_631_foc_neg_add,
        ← mul_one (p1 * p2), mul_comm (p1 * p2) 1, ← NonOrderedField.right_distrib, ← h2, one_mul]
  have hAmGm : (p1 + p2) * (p1 + p2) - 4 * (p1 * p2) = (p1 - p2) * (p1 - p2) := by
    rw [hSumSq, hDiffSq, h4, NonOrderedField.right_distrib,
        sub_eq_add_neg, _root_.AxiomaticCircuits.shared_631_foc_neg_add,
        add_assoc (p1 * p1)]
    apply congrArg (fun z => p1 * p1 + z)
    rw [add_comm (2 * (p1 * p2)) (p2 * p2), add_assoc (p2 * p2),
        ← add_assoc (2 * (p1 * p2)) (-(2 * (p1 * p2))) (-(2 * (p1 * p2))),
        add_neg_cancel, zero_add, add_comm]
  have hDenPos : (0 : F) < (p1 + p2) * (p1 + p2) :=
    OrderedField.mul_pos (add_pos hp1 hp2) (add_pos hp1 hp2)
  have h4Pos : (0 : F) < 4 := _root_.AxiomaticCircuits.four_pos
  have h4LeSq : 4 * (p1 * p2) ≤ (p1 + p2) * (p1 + p2) := by
    apply _root_.AxiomaticCircuits.efuse_le_of_sub_nonneg
    rw [hAmGm]; exact _root_.AxiomaticCircuits.sq_nonneg (p1 - p2)
  have hQLe : passiveRcQualityFactorSq p1 p2 ≤ 1 / 4 := by
    unfold passiveRcQualityFactorSq
    have hInvDen : (0 : F) < inv ((p1 + p2) * (p1 + p2)) := inv_pos hDenPos
    have hInv4 : (0 : F) < inv (4 : F) := inv_pos h4Pos
    have h1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right h4LeSq
      (le_of_lt (OrderedField.mul_pos hInv4 hInvDen))
    have hL : (4 * (p1 * p2)) * (inv 4 * inv ((p1 + p2) * (p1 + p2))) =
        (p1 * p2) / ((p1 + p2) * (p1 + p2)) := by
      rw [div_eq_mul_inv, mul_assoc 4 (p1 * p2), ← mul_assoc (p1 * p2) (inv 4),
          mul_comm (p1 * p2) (inv 4), mul_assoc (inv 4) (p1 * p2), ← mul_assoc 4 (inv 4),
          mul_inv_cancel (ne_of_gt h4Pos), one_mul]
    have hR : ((p1 + p2) * (p1 + p2)) * (inv 4 * inv ((p1 + p2) * (p1 + p2))) = 1 / 4 := by
      rw [div_eq_mul_inv, one_mul, mul_comm (inv 4), ← mul_assoc,
          mul_inv_cancel (ne_of_gt hDenPos), one_mul]
    rw [hL, hR] at h1; exact h1
  have hEqIff : passiveRcQualityFactorSq p1 p2 = 1 / 4 ↔ p1 = p2 := by
    refine ⟨fun hEq => ?_, fun hEq => ?_⟩
    · unfold passiveRcQualityFactorSq at hEq
      have hCross : 4 * (p1 * p2) = (p1 + p2) * (p1 + p2) := by
        have h1 := congrArg (fun z => (4 * ((p1 + p2) * (p1 + p2))) * z) hEq
        have hL : (4 * ((p1 + p2) * (p1 + p2))) * ((p1 * p2) / ((p1 + p2) * (p1 + p2))) = 4 * (p1 * p2) := by
          rw [div_eq_mul_inv, mul_assoc 4, mul_comm ((p1 + p2) * (p1 + p2)) ((p1 * p2) * _),
              mul_assoc (p1 * p2), inv_mul_cancel (ne_of_gt hDenPos), mul_one]
        have hR : (4 * ((p1 + p2) * (p1 + p2))) * (1 / 4) = (p1 + p2) * (p1 + p2) := by
          rw [div_eq_mul_inv, one_mul, mul_comm 4, mul_assoc, mul_inv_cancel (ne_of_gt h4Pos), mul_one]
        dsimp only at h1
        rw [hL, hR] at h1; exact h1
      have hSqZ : (p1 - p2) * (p1 - p2) = 0 := by
        rw [← hAmGm, hCross, sub_eq_add_neg, add_neg_cancel]
      have hDiffZ : p1 - p2 = 0 := by
        cases OrderedField.lt_trichotomy 0 (p1 - p2) with
        | inl hPos =>
          exact False.elim (OrderedField.lt_irrefl 0 (hSqZ ▸ OrderedField.mul_pos hPos hPos))
        | inr hRest =>
          cases hRest with
          | inl hZ => exact hZ.symm
          | inr hNeg =>
            have hPos := neg_pos_of_neg hNeg
            have hSqP : (p1 - p2) * (p1 - p2) = (-(p1 - p2)) * (-(p1 - p2)) := by
              rw [_root_.AxiomaticCircuits.shared_828_neg_mul,
                  _root_.AxiomaticCircuits.shared_614_mul_neg, hNegNeg]
            exact False.elim (OrderedField.lt_irrefl 0 ((hSqP.symm.trans hSqZ) ▸ OrderedField.mul_pos hPos hPos))
      calc p1 = p1 + 0 := (add_zero p1).symm
        _ = p1 + (-p2 + p2) := by rw [neg_add_cancel]
        _ = (p1 - p2) + p2 := by rw [← add_assoc, ← sub_eq_add_neg]
        _ = p2 := by rw [hDiffZ, zero_add]
    · rw [hEq]
      unfold passiveRcQualityFactorSq
      have hSq2 : (p2 + p2) * (p2 + p2) = 4 * (p2 * p2) := by
        have hP2 : p2 + p2 = 2 * p2 := by
          rw [h2, NonOrderedField.right_distrib, one_mul]
        have h4m : (4 : F) = 2 * 2 := by
          calc (4 : F) = 2 + 2 := h4
            _ = 2 * 1 + 2 * 1 := by rw [mul_one]
            _ = 2 * (1 + 1) := (mul_add (2 : F) 1 1).symm
            _ = 2 * 2 := rfl
        rw [hP2, h4m, mul_assoc 2 p2 (2 * p2), ← mul_assoc p2 2 p2, mul_comm p2 2,
            mul_assoc 2 p2 p2, ← mul_assoc 2 2]
      rw [hSq2, div_eq_mul_inv, div_eq_mul_inv, one_mul]
      have hNe : p2 * p2 ≠ 0 := ne_of_gt (OrderedField.mul_pos hp2 hp2)
      have hProd : (4 * (p2 * p2)) * (inv 4 * inv (p2 * p2)) = 1 := by
        rw [mul_assoc 4 (p2 * p2), ← mul_assoc (p2 * p2) (inv 4), mul_comm (p2 * p2) (inv 4),
            mul_assoc (inv 4) (p2 * p2), ← mul_assoc 4 (inv 4),
            mul_inv_cancel (ne_of_gt h4Pos), mul_inv_cancel hNe, one_mul]
      have hInvP : inv (4 * (p2 * p2)) = inv 4 * inv (p2 * p2) := by
        calc inv (4 * (p2 * p2)) = inv (4 * (p2 * p2)) * 1 := (mul_one _).symm
          _ = inv (4 * (p2 * p2)) * ((4 * (p2 * p2)) * (inv 4 * inv (p2 * p2))) := by rw [hProd]
          _ = (inv (4 * (p2 * p2)) * (4 * (p2 * p2))) * (inv 4 * inv (p2 * p2)) := (mul_assoc _ _ _).symm
          _ = inv 4 * inv (p2 * p2) := by
              rw [inv_mul_cancel (ne_of_gt (OrderedField.mul_pos h4Pos (OrderedField.mul_pos hp2 hp2))), one_mul]
      rw [hInvP, mul_comm (inv 4), ← mul_assoc, mul_inv_cancel hNe, one_mul]
  have hNotHalf : ¬ ((1 / 2 : F) ≤ passiveRcQualityFactorSq p1 p2) := fun hGe => by
    have hHalfLeQuarter : (1 / 2 : F) ≤ 1 / 4 := _root_.AxiomaticCircuits.hyst_le_trans hGe hQLe
    have hScaled := _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt h4Pos) hHalfLeQuarter
    have hL : (4 : F) * (1 / 2 : F) = 2 := by
      have h4m : (4 : F) = 2 * 2 := by
        calc (4 : F) = 2 + 2 := h4
          _ = 2 * 1 + 2 * 1 := by rw [mul_one]
          _ = 2 * (1 + 1) := (mul_add (2 : F) 1 1).symm
          _ = 2 * 2 := rfl
      rw [h4m, div_eq_mul_inv, one_mul, mul_assoc, mul_inv_cancel (ne_of_gt _root_.AxiomaticCircuits.two_pos), mul_one]
    have hR : (4 : F) * (1 / 4 : F) = 1 := by
      rw [div_eq_mul_inv, one_mul, mul_inv_cancel (ne_of_gt h4Pos)]
    rw [hL, hR] at hScaled
    have h1Lt2 : (1 : F) < 2 := by
      have h := OrderedField.add_lt_add_left OrderedField.zero_lt_one (1 : F)
      change (1 : F) + 0 < 1 + 1 at h
      rw [add_zero] at h; exact h
    have hContra : (1 : F) < 1 :=
      match (OrderedField.le_def _ _).1 hScaled with
      | .inl hlt => OrderedField.lt_trans h1Lt2 hlt
      | .inr heq => heq ▸ h1Lt2
    exact OrderedField.lt_irrefl (1 : F) hContra
  exact ⟨hAmGm, hQLe, hEqIff, hNotHalf⟩

/-! ## Part 4: Geometric Poka-Yoke, Manhattan Packing, DRC/LVS Separation, Homology & Operads -/

/-- `180°` point-inversion in the 2D plane `F × F` about center `t` over any `[OrderedField F]`. -/
def invert180Pt {F : Type u} [OrderedField F] (t p : F × F) : F × F :=
  (t.1 - p.1, t.2 - p.2)

/-- Signed twice-area orientation determinant of 3 points `(p₁, p₂, p₃) ∈ F × F`. -/
def orient2DDetField {F : Type u} [OrderedField F] (p1 p2 p3 : F × F) : F :=
  (p2.1 - p1.1) * (p3.2 - p1.2) - (p2.2 - p1.2) * (p3.1 - p1.1)

/-- Point-set `180°` rotational symmetry predicate on a list of fiducial/pin coordinates over `F × F`. -/
def Is180SymmetricPts {F : Type u} [OrderedField F] (pts : List (F × F)) : Prop :=
  ∃ t : F × F, ∀ p, p ∈ pts → invert180Pt t p ∈ pts

/-- **Theorem TKP-NG5 (`poka_yoke_three_noncollinear_fiducials_minimal`)**:
    Exact geometric poka-yoke classification for SMEMA optical fiducials over ANY `[OrderedField F]`
    (covering exact integer/rational micrometer grids `FieldLeanRat` and continuum `CauchyReal`, `0` axioms):
    1. `n = 1` fiducial `[p₁]` is ALWAYS `180°`-symmetric.
    2. `n = 2` fiducials `[p₁, p₂]` are ALWAYS `180°`-symmetric (can NEVER prevent `180°` board reversal!).
    3. `n = 4` corner rectangle `[(x₁, y₁), (x₂, y₁), (x₁, y₂), (x₂, y₂)]` is ALWAYS `180°`-symmetric!
    4. **Exact 3-Fiducial Minimality:** ANY 3 non-collinear fiducials (`orient2DDetField p₁ p₂ p₃ ≠ 0`)
       admit ZERO `180°` symmetry centers (`¬ Is180SymmetricPts [p₁, p₂, p₃]`)! -/
theorem poka_yoke_three_noncollinear_fiducials_minimal
    {F : Type u} [OrderedField F]
    (p1 p2 p3 : F × F) (x1 x2 y1 y2 : F) :
    Is180SymmetricPts [p1] ∧
    Is180SymmetricPts [p1, p2] ∧
    Is180SymmetricPts [(x1, y1), (x2, y1), (x1, y2), (x2, y2)] ∧
    (orient2DDetField p1 p2 p3 ≠ 0 → ¬ Is180SymmetricPts [p1, p2, p3]) := by
  have hSubAdd : ∀ a b : F, (a + b) - a = b := fun a b => by
    rw [sub_eq_add_neg, add_comm a b, add_assoc, add_neg_cancel, add_zero]
  have hSubAdd2 : ∀ a b : F, (a + b) - b = a := fun a b => by
    rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
  have hNegNeg : ∀ a : F, -(-a) = a := fun a => by
    calc -(-a) = -(-a) + 0 := (add_zero _).symm
      _ = -(-a) + (-a + a) := by rw [neg_add_cancel]
      _ = (-(-a) + -a) + a := (add_assoc _ _ _).symm
      _ = a := by rw [neg_add_cancel, zero_add]
  have hSubSelf : ∀ a : F, a - a = 0 := fun a => by rw [sub_eq_add_neg, add_neg_cancel]
  have hSym1 : Is180SymmetricPts [p1] := by
    refine ⟨(p1.1 + p1.1, p1.2 + p1.2), fun p hp => ?_⟩
    cases hp with
    | head => unfold invert180Pt; rw [hSubAdd, hSubAdd]; exact List.Mem.head _
    | tail _ h => exact nomatch h
  have hSym2 : Is180SymmetricPts [p1, p2] := by
    refine ⟨(p1.1 + p2.1, p1.2 + p2.2), fun p hp => ?_⟩
    cases hp with
    | head => unfold invert180Pt; rw [hSubAdd, hSubAdd]; exact List.Mem.tail _ (List.Mem.head _)
    | tail _ h1 =>
      cases h1 with
      | head => unfold invert180Pt; rw [hSubAdd2, hSubAdd2]; exact List.Mem.head _
      | tail _ h2 => exact nomatch h2
  have hSym4 : Is180SymmetricPts [(x1, y1), (x2, y1), (x1, y2), (x2, y2)] := by
    refine ⟨(x1 + x2, y1 + y2), fun p hp => ?_⟩
    cases hp with
    | head =>
      unfold invert180Pt; rw [hSubAdd, hSubAdd]
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    | tail _ h1 =>
      cases h1 with
      | head =>
        unfold invert180Pt; rw [hSubAdd2, hSubAdd]
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | tail _ h2 =>
        cases h2 with
        | head =>
          unfold invert180Pt; rw [hSubAdd, hSubAdd2]
          exact List.Mem.tail _ (List.Mem.head _)
        | tail _ h3 =>
          cases h3 with
          | head =>
            unfold invert180Pt; rw [hSubAdd2, hSubAdd2]
            exact List.Mem.head _
          | tail _ h4 => exact nomatch h4
  have hDetSelf12 : ∀ a b : F × F, orient2DDetField a a b = 0 := fun a b => by
    unfold orient2DDetField
    rw [hSubSelf a.1, hSubSelf a.2, zero_mul, zero_mul, hSubSelf 0]
  have hDetSelf13 : ∀ a b : F × F, orient2DDetField a b a = 0 := fun a b => by
    unfold orient2DDetField
    rw [hSubSelf a.1, hSubSelf a.2, mul_zero, mul_zero, hSubSelf 0]
  have hDetSelf23 : ∀ a b : F × F, orient2DDetField a b b = 0 := fun a b => by
    unfold orient2DDetField
    rw [mul_comm (b.2 - a.2) (b.1 - a.1), hSubSelf]
  have hAddRightCancel : ∀ a b c : F, a + c = b + c → a = b := fun a b c h => by
    have h1 := congrArg (fun z => z + -c) h
    dsimp only at h1
    rw [add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at h1
    exact h1
  have hSubEq : ∀ u v w : F, u - v = w → u = v + w := fun u v w h => by
    rw [← h, sub_eq_add_neg, add_comm u (-v), ← add_assoc, add_neg_cancel, zero_add]
  have hTwoCancel : ∀ a b : F, a + a = b + b → a = b := fun a b h => by
    have h2 : (2 : F) = 1 + 1 := rfl
    have h2a : 2 * a = 2 * b := by
      rw [h2, NonOrderedField.right_distrib, NonOrderedField.right_distrib, one_mul, one_mul]; exact h
    have hInv := congrArg (fun z => inv (2 : F) * z) h2a
    dsimp only at hInv
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt _root_.AxiomaticCircuits.two_pos),
        one_mul, one_mul] at hInv
    exact hInv
  have hMem3 : ∀ {x : F × F}, x ∈ [p1, p2, p3] → x = p1 ∨ x = p2 ∨ x = p3 := fun {x} hx => by
    cases hx with
    | head => exact Or.inl rfl
    | tail _ h1 =>
      cases h1 with
      | head => exact Or.inr (Or.inl rfl)
      | tail _ h2 =>
        cases h2 with
        | head => exact Or.inr (Or.inr rfl)
        | tail _ h3 => exact nomatch h3
  have hDetCollinNeg : ∀ a b c : F × F,
      c.1 - a.1 = -(b.1 - a.1) → c.2 - a.2 = -(b.2 - a.2) → orient2DDetField a b c = 0 := fun a b c hx hy => by
    unfold orient2DDetField
    rw [hx, hy, _root_.AxiomaticCircuits.shared_614_mul_neg, _root_.AxiomaticCircuits.shared_614_mul_neg,
        mul_comm (b.2 - a.2) (b.1 - a.1), hSubSelf]
  have hDetMid : ∀ a b c : F × F,
      (c.1 - a.1) + (c.1 - a.1) = b.1 - a.1 →
      (c.2 - a.2) + (c.2 - a.2) = b.2 - a.2 →
      orient2DDetField a b c = 0 := fun a b c hx hy => by
    unfold orient2DDetField
    rw [← hx, ← hy, NonOrderedField.right_distrib, NonOrderedField.right_distrib,
        mul_comm (c.2 - a.2) (c.1 - a.1), hSubSelf]
  have hNonCollin : orient2DDetField p1 p2 p3 ≠ 0 → ¬ Is180SymmetricPts [p1, p2, p3] := by
    intro hDet ⟨t, hSym⟩
    have h1 := hMem3 (hSym p1 (List.Mem.head _))
    have h2 := hMem3 (hSym p2 (List.Mem.tail _ (List.Mem.head _)))
    have h3 := hMem3 (hSym p3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have hEqCoord : ∀ {u v : F × F}, u = v → u.1 = v.1 ∧ u.2 = v.2 := fun h =>
      ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    cases h1 with
    | inl h11 =>
      have ⟨ht1, ht2⟩ := hEqCoord h11
      have ht1' : t.1 = p1.1 + p1.1 := hSubEq t.1 p1.1 p1.1 ht1
      have ht2' : t.2 = p1.2 + p1.2 := hSubEq t.2 p1.2 p1.2 ht2
      cases h2 with
      | inl h21 =>
        have ⟨hx, hy⟩ := hEqCoord h21
        have hEq21 : p2 = p1 := Prod.ext
          (by have hA := hSubEq t.1 p2.1 p1.1 hx; rw [ht1'] at hA; exact (hAddRightCancel _ _ _ hA).symm)
          (by have hB := hSubEq t.2 p2.2 p1.2 hy; rw [ht2'] at hB; exact (hAddRightCancel _ _ _ hB).symm)
        rw [hEq21] at hDet; exact hDet (hDetSelf12 p1 p3)
      | inr h2Rest =>
        cases h2Rest with
        | inl h22 =>
          have ⟨hx, hy⟩ := hEqCoord h22
          have hEq21 : p2 = p1 := Prod.ext
            (hTwoCancel p2.1 p1.1 ((hSubEq t.1 p2.1 p2.1 hx).symm.trans ht1'))
            (hTwoCancel p2.2 p1.2 ((hSubEq t.2 p2.2 p2.2 hy).symm.trans ht2'))
          rw [hEq21] at hDet; exact hDet (hDetSelf12 p1 p3)
        | inr h23 =>
          have ⟨hx, hy⟩ := hEqCoord h23
          dsimp only [invert180Pt] at hx hy
          have hSubX : p3.1 - p1.1 = -(p2.1 - p1.1) := by
            have hE : p3.1 = (p1.1 + p1.1) - p2.1 := hx.symm.trans (by rw [ht1'])
            rw [hE, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
                _root_.AxiomaticCircuits.shared_631_foc_neg_add, hNegNeg,
                add_assoc p1.1 p1.1 (-p2.1), add_comm p1.1 (-p2.1),
                ← add_assoc p1.1 (-p2.1) p1.1, add_assoc (p1.1 + -p2.1) p1.1 (-p1.1),
                add_neg_cancel, add_zero, add_comm p1.1 (-p2.1)]
          have hSubY : p3.2 - p1.2 = -(p2.2 - p1.2) := by
            have hE : p3.2 = (p1.2 + p1.2) - p2.2 := hy.symm.trans (by rw [ht2'])
            rw [hE, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
                _root_.AxiomaticCircuits.shared_631_foc_neg_add, hNegNeg,
                add_assoc p1.2 p1.2 (-p2.2), add_comm p1.2 (-p2.2),
                ← add_assoc p1.2 (-p2.2) p1.2, add_assoc (p1.2 + -p2.2) p1.2 (-p1.2),
                add_neg_cancel, add_zero, add_comm p1.2 (-p2.2)]
          exact hDet (hDetCollinNeg p1 p2 p3 hSubX hSubY)
    | inr h1Rest =>
      cases h1Rest with
      | inl h12 =>
        have ⟨ht1, ht2⟩ := hEqCoord h12
        have ht1' : t.1 = p1.1 + p2.1 := hSubEq t.1 p1.1 p2.1 ht1
        have ht2' : t.2 = p1.2 + p2.2 := hSubEq t.2 p1.2 p2.2 ht2
        cases h3 with
        | inl h31 =>
          have ⟨hx, hy⟩ := hEqCoord h31
          have hEq32 : p3 = p2 := Prod.ext
            (by have hA := hSubEq t.1 p3.1 p1.1 hx; rw [ht1', add_comm p1.1 p2.1] at hA; exact (hAddRightCancel _ _ _ hA).symm)
            (by have hB := hSubEq t.2 p3.2 p1.2 hy; rw [ht2', add_comm p1.2 p2.2] at hB; exact (hAddRightCancel _ _ _ hB).symm)
          rw [hEq32] at hDet; exact hDet (hDetSelf23 p1 p2)
        | inr h3Rest =>
          cases h3Rest with
          | inl h32 =>
            have ⟨hx, hy⟩ := hEqCoord h32
            have hEq31 : p3 = p1 := Prod.ext
              (by have hA := hSubEq t.1 p3.1 p2.1 hx; rw [ht1'] at hA; exact (hAddRightCancel _ _ _ hA).symm)
              (by have hB := hSubEq t.2 p3.2 p2.2 hy; rw [ht2'] at hB; exact (hAddRightCancel _ _ _ hB).symm)
            rw [hEq31] at hDet; exact hDet (hDetSelf13 p1 p2)
          | inr h33 =>
            have ⟨hx, hy⟩ := hEqCoord h33
            have hMidX : (p3.1 - p1.1) + (p3.1 - p1.1) = p2.1 - p1.1 := by
              have hS : p3.1 + p3.1 = p1.1 + p2.1 := (hSubEq t.1 p3.1 p3.1 hx).symm.trans ht1'
              rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc p3.1 (-p1.1),
                  add_comm (-p1.1) (p3.1 + -p1.1), ← add_assoc p3.1 (p3.1 + -p1.1),
                  ← add_assoc p3.1 p3.1 (-p1.1), hS,
                  add_comm p1.1 p2.1, add_assoc p2.1 p1.1 (-p1.1), add_neg_cancel, add_zero]
            have hMidY : (p3.2 - p1.2) + (p3.2 - p1.2) = p2.2 - p1.2 := by
              have hS : p3.2 + p3.2 = p1.2 + p2.2 := (hSubEq t.2 p3.2 p3.2 hy).symm.trans ht2'
              rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc p3.2 (-p1.2),
                  add_comm (-p1.2) (p3.2 + -p1.2), ← add_assoc p3.2 (p3.2 + -p1.2),
                  ← add_assoc p3.2 p3.2 (-p1.2), hS,
                  add_comm p1.2 p2.2, add_assoc p2.2 p1.2 (-p1.2), add_neg_cancel, add_zero]
            exact hDet (hDetMid p1 p2 p3 hMidX hMidY)
      | inr h13 =>
        have ⟨ht1, ht2⟩ := hEqCoord h13
        have ht1' : t.1 = p1.1 + p3.1 := hSubEq t.1 p1.1 p3.1 ht1
        have ht2' : t.2 = p1.2 + p3.2 := hSubEq t.2 p1.2 p3.2 ht2
        cases h2 with
        | inl h21 =>
          have ⟨hx, hy⟩ := hEqCoord h21
          have hEq23 : p2 = p3 := Prod.ext
            (by have hA := hSubEq t.1 p2.1 p1.1 hx; rw [ht1', add_comm p1.1 p3.1] at hA; exact (hAddRightCancel _ _ _ hA).symm)
            (by have hB := hSubEq t.2 p2.2 p1.2 hy; rw [ht2', add_comm p1.2 p3.2] at hB; exact (hAddRightCancel _ _ _ hB).symm)
          rw [hEq23] at hDet; exact hDet (hDetSelf23 p1 p3)
        | inr h2Rest =>
          cases h2Rest with
          | inl h22 =>
            have ⟨hx, hy⟩ := hEqCoord h22
            have hMidX : (p2.1 - p1.1) + (p2.1 - p1.1) = p3.1 - p1.1 := by
              have hS : p2.1 + p2.1 = p1.1 + p3.1 := (hSubEq t.1 p2.1 p2.1 hx).symm.trans ht1'
              rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc p2.1 (-p1.1),
                  add_comm (-p1.1) (p2.1 + -p1.1), ← add_assoc p2.1 (p2.1 + -p1.1),
                  ← add_assoc p2.1 p2.1 (-p1.1), hS,
                  add_comm p1.1 p3.1, add_assoc p3.1 p1.1 (-p1.1), add_neg_cancel, add_zero]
            have hMidY : (p2.2 - p1.2) + (p2.2 - p1.2) = p3.2 - p1.2 := by
              have hS : p2.2 + p2.2 = p1.2 + p3.2 := (hSubEq t.2 p2.2 p2.2 hy).symm.trans ht2'
              rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc p2.2 (-p1.2),
                  add_comm (-p1.2) (p2.2 + -p1.2), ← add_assoc p2.2 (p2.2 + -p1.2),
                  ← add_assoc p2.2 p2.2 (-p1.2), hS,
                  add_comm p1.2 p3.2, add_assoc p3.2 p1.2 (-p1.2), add_neg_cancel, add_zero]
            have hDet0 : orient2DDetField p1 p2 p3 = 0 := by
              unfold orient2DDetField
              rw [← hMidX, ← hMidY, mul_add, mul_add,
                  mul_comm (p2.2 - p1.2) (p2.1 - p1.1), hSubSelf]
            exact hDet hDet0
          | inr h23 =>
            have ⟨hx, hy⟩ := hEqCoord h23
            have hEq21 : p2 = p1 := Prod.ext
              (by have hA := hSubEq t.1 p2.1 p3.1 hx; rw [ht1'] at hA; exact (hAddRightCancel _ _ _ hA).symm)
              (by have hB := hSubEq t.2 p2.2 p3.2 hy; rw [ht2'] at hB; exact (hAddRightCancel _ _ _ hB).symm)
            rw [hEq21] at hDet; exact hDet (hDetSelf12 p1 p3)
  exact ⟨hSym1, hSym2, hSym4, hNonCollin⟩

/-- Pairwise `gap`-separated 1D Manhattan cut-line intervals `(lo, hi) : F × F` over `[OrderedField F]`. -/
def PairwiseGapSepIntervals {F : Type u} [OrderedField F] (gap : F) : List (F × F) → Prop
  | [] => True
  | x :: xs =>
    (∀ y, y ∈ xs → x.2 + gap ≤ y.1 ∨ y.2 + gap ≤ x.1) ∧ PairwiseGapSepIntervals gap xs

private def SortedIvLoField {F : Type u} [OrderedField F] : List (F × F) → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → x.1 ≤ y.1) ∧ SortedIvLoField xs

/-- **Theorem TKP-NG6 (`manhattan_cut_congestion_packing_lower_bound`)**:
    Unsorted 1D Manhattan routing-channel congestion impossibility theorem over ANY `[OrderedField F]`
    (`0` axioms):
    For ANY unsorted list `ivs : List (F × F)` of `k + 1` pairwise `gap`-separated trace crossings
    inside `[L, R]` of width `≥ w` (with `0 < w + gap`):
    1. **Exact Channel Packing Lower Bound:** `smc_natCastField (k + 1) * w + smc_natCastField k * gap ≤ R - L`.
    2. **Routing Congestion No-Go:** Whenever `R - L < smc_natCastField (k + 1) * w + smc_natCastField k * gap`,
       NO valid routing of `k + 1` traces of width `≥ w` with clearance `≥ gap` can cross `[L, R]`! -/
theorem manhattan_cut_congestion_packing_lower_bound
    {F : Type u} [OrderedField F]
    (L R w gap : F) (k : Nat)
    (hWGPos : (0 : F) < w + gap) :
    (∀ ivs : List (F × F),
      ivs.length = k + 1 →
      (∀ iv, iv ∈ ivs → L ≤ iv.1 ∧ iv.1 + w ≤ iv.2 ∧ iv.2 ≤ R) →
      PairwiseGapSepIntervals gap ivs →
      _root_.AxiomaticCircuits.smc_natCastField (k + 1) * w +
        _root_.AxiomaticCircuits.smc_natCastField k * gap ≤ R - L) ∧
    (R - L < _root_.AxiomaticCircuits.smc_natCastField (k + 1) * w +
        _root_.AxiomaticCircuits.smc_natCastField k * gap →
      ¬ ∃ ivs : List (F × F),
        ivs.length = k + 1 ∧
        (∀ iv, iv ∈ ivs → L ≤ iv.1 ∧ iv.1 + w ≤ iv.2 ∧ iv.2 ≤ R) ∧
        PairwiseGapSepIntervals gap ivs) := by
  have hInsertExists : ∀ (x : F × F) (xs : List (F × F)),
      SortedIvLoField xs →
      (∀ y, y ∈ xs → x.2 + gap ≤ y.1 ∨ y.2 + gap ≤ x.1) →
      PairwiseGapSepIntervals gap xs →
      ∃ s : List (F × F),
        s.length = xs.length + 1 ∧
        (∀ z, z ∈ s ↔ (z = x ∨ z ∈ xs)) ∧
        SortedIvLoField s ∧
        PairwiseGapSepIntervals gap s := by
    intro x xs; induction xs with
    | nil =>
      intro _ _ _
      refine ⟨[x], rfl, (fun z =>
        ⟨(fun h => by cases h with | head => exact Or.inl rfl | tail _ h0 => exact nomatch h0),
         (fun h => by cases h with | inl he => rw [he]; exact List.Mem.head _ | inr h0 => exact nomatch h0)⟩),
        ⟨(fun _ h => nomatch h), trivial⟩, ⟨(fun _ h => nomatch h), trivial⟩⟩
    | cons y ys ih =>
      intro ⟨hyAll, hYs⟩ hxAll ⟨hySep, hYsSep⟩
      have hCaseLe : x.1 ≤ y.1 →
          ∃ s : List (F × F),
            s.length = (y :: ys).length + 1 ∧
            (∀ z, z ∈ s ↔ (z = x ∨ z ∈ y :: ys)) ∧
            SortedIvLoField s ∧
            PairwiseGapSepIntervals gap s := fun hxy =>
        ⟨x :: y :: ys, rfl,
         (fun z =>
           ⟨(fun h => by cases h with | head => exact Or.inl rfl | tail _ ht => exact Or.inr ht),
            (fun h => by cases h with | inl he => rw [he]; exact List.Mem.head _ | inr ht => exact List.Mem.tail _ ht)⟩),
         ⟨(fun z hz => by
             cases hz with
             | head => exact hxy
             | tail _ hzys => exact _root_.AxiomaticCircuits.hyst_le_trans hxy (hyAll z hzys)),
          ⟨hyAll, hYs⟩⟩,
         ⟨hxAll, ⟨hySep, hYsSep⟩⟩⟩
      cases OrderedField.lt_trichotomy x.1 y.1 with
      | inl hLt => exact hCaseLe (le_of_lt hLt)
      | inr hRest =>
        cases hRest with
        | inl hEq => exact hCaseLe (hEq ▸ le_refl x.1)
        | inr hGt =>
          have hyx : y.1 ≤ x.1 := le_of_lt hGt
          have ⟨s', hSLen, hSMem, hSSort, hSSep⟩ :=
            ih hYs (fun u hu => hxAll u (List.Mem.tail _ hu)) hYsSep
          refine ⟨y :: s', congrArg Nat.succ hSLen, (fun z =>
            ⟨(fun h => by
                cases h with
                | head => exact Or.inr (List.Mem.head _)
                | tail _ ht =>
                  cases (hSMem z).1 ht with
                  | inl hzx => exact Or.inl hzx
                  | inr hzys => exact Or.inr (List.Mem.tail _ hzys)),
             (fun h => by
                cases h with
                | inl hzx => exact List.Mem.tail _ ((hSMem z).2 (Or.inl hzx))
                | inr hy =>
                  cases hy with
                  | head => exact List.Mem.head _
                  | tail _ hzys => exact List.Mem.tail _ ((hSMem z).2 (Or.inr hzys)))⟩),
            ⟨(fun z hz => by
                cases (hSMem z).1 hz with
                | inl hzx => rw [hzx]; exact hyx
                | inr hzys => exact hyAll z hzys), hSSort⟩,
            ⟨(fun z hz => by
                cases (hSMem z).1 hz with
                | inl hzx =>
                  rw [hzx]
                  cases hxAll y (List.Mem.head _) with
                  | inl h1 => exact Or.inr h1
                  | inr h2 => exact Or.inl h2
                | inr hzys => exact hySep z hzys), hSSep⟩⟩
  have hSortExists : ∀ xs : List (F × F),
      PairwiseGapSepIntervals gap xs →
      ∃ s : List (F × F),
        s.length = xs.length ∧
        (∀ z, z ∈ s ↔ z ∈ xs) ∧
        SortedIvLoField s ∧
        PairwiseGapSepIntervals gap s := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨[], rfl, (fun _ => Iff.rfl), trivial, trivial⟩
    | cons x rest ih =>
      intro ⟨hxRest, hRest⟩
      have ⟨s0, hL0, hM0, hS0, hP0⟩ := ih hRest
      have ⟨s1, hL1, hM1, hS1, hP1⟩ := hInsertExists x s0 hS0 (fun y hy => hxRest y ((hM0 y).1 hy)) hP0
      refine ⟨s1, hL1.trans (congrArg Nat.succ hL0), (fun z =>
        ⟨(fun hz => by
            cases (hM1 z).1 hz with
            | inl he => rw [he]; exact List.Mem.head _
            | inr hr => exact List.Mem.tail _ ((hM0 z).1 hr)),
         (fun hz => by
            cases hz with
            | head => exact (hM1 x).2 (Or.inl rfl)
            | tail _ hr => exact (hM1 z).2 (Or.inr ((hM0 z).2 hr)))⟩), hS1, hP1⟩
  have hSortedChain : ∀ (m : Nat) (s : List (F × F)) (a : F),
      s.length = m + 1 →
      SortedIvLoField s →
      PairwiseGapSepIntervals gap s →
      (∀ iv, iv ∈ s → a ≤ iv.1 ∧ iv.1 + w ≤ iv.2 ∧ iv.2 ≤ R) →
      a + _root_.AxiomaticCircuits.smc_natCastField (m + 1) * w +
        _root_.AxiomaticCircuits.smc_natCastField m * gap ≤ R := by
    intro m
    induction m with
    | zero =>
      intro s a hLen _ _ hBnd
      cases s with
      | nil => exact nomatch hLen
      | cons x rest =>
        cases rest with
        | cons _ _ => exact nomatch (Nat.succ.inj hLen)
        | nil =>
          have ⟨hLx, hWx, hRx⟩ := hBnd x (List.Mem.head _)
          have h1 : a + _root_.AxiomaticCircuits.smc_natCastField 1 * w +
              _root_.AxiomaticCircuits.smc_natCastField 0 * gap = a + w := by
            change a + ((0 : F) + 1) * w + (0 : F) * gap = a + w
            rw [zero_add, one_mul, zero_mul, add_zero]
          rw [h1]
          exact _root_.AxiomaticCircuits.hyst_le_trans
            (_root_.AxiomaticCircuits.hyst_add_le_add hLx (le_refl w))
            (_root_.AxiomaticCircuits.hyst_le_trans hWx hRx)
    | succ m0 ih =>
      intro s a hLen hSort hSep hBnd
      cases s with
      | nil => exact nomatch hLen
      | cons x rest =>
        cases rest with
        | nil => exact nomatch (Nat.succ.inj hLen)
        | cons y ys =>
          have ⟨hLx, hWx, _⟩ := hBnd x (List.Mem.head _)
          have hTail : ∀ iv, iv ∈ y :: ys → (x.2 + gap) ≤ iv.1 ∧ iv.1 + w ≤ iv.2 ∧ iv.2 ≤ R := by
            intro iv hiv
            have ⟨_, hWiv, hRiv⟩ := hBnd iv (List.Mem.tail _ hiv)
            have hxLeIv : x.1 ≤ iv.1 := hSort.1 iv hiv
            have hSepIv : x.2 + gap ≤ iv.1 ∨ iv.2 + gap ≤ x.1 := hSep.1 iv hiv
            refine ⟨?_, hWiv, hRiv⟩
            cases hSepIv with
            | inl hOk => exact hOk
            | inr hBad =>
              have hSum : iv.1 + (w + gap) ≤ iv.2 + gap := by
                rw [← add_assoc]; exact _root_.AxiomaticCircuits.hyst_add_le_add hWiv (le_refl gap)
              have hX1 : x.1 + (w + gap) ≤ x.1 :=
                _root_.AxiomaticCircuits.hyst_le_trans
                  (_root_.AxiomaticCircuits.hyst_add_le_add hxLeIv (le_refl (w + gap)))
                  (_root_.AxiomaticCircuits.hyst_le_trans hSum hBad)
              have hLt : x.1 < x.1 + (w + gap) := by
                have h := OrderedField.add_lt_add_left hWGPos x.1
                rw [add_zero] at h; exact h
              have hContra : x.1 < x.1 :=
                match (OrderedField.le_def _ _).1 hX1 with
                | .inl h => OrderedField.lt_trans hLt h
                | .inr heq => by rw [heq] at hLt; exact hLt
              exact False.elim (OrderedField.lt_irrefl x.1 hContra)
          have hRec := ih (y :: ys) (x.2 + gap) (Nat.succ.inj hLen) hSort.2 hSep.2 hTail
          have hA : a + w + gap ≤ x.2 + gap :=
            _root_.AxiomaticCircuits.hyst_add_le_add
              (_root_.AxiomaticCircuits.hyst_le_trans
                (_root_.AxiomaticCircuits.hyst_add_le_add hLx (le_refl w)) hWx)
              (le_refl gap)
          have hAlg : a + _root_.AxiomaticCircuits.smc_natCastField (m0 + 2) * w +
                _root_.AxiomaticCircuits.smc_natCastField (m0 + 1) * gap =
              (a + w + gap) + _root_.AxiomaticCircuits.smc_natCastField (m0 + 1) * w +
                _root_.AxiomaticCircuits.smc_natCastField m0 * gap := by
            have hSuccCast : ∀ (n : Nat) (u : F),
                _root_.AxiomaticCircuits.smc_natCastField (n + 1) * u =
                  u + _root_.AxiomaticCircuits.smc_natCastField n * u := fun n u => by
              change (_root_.AxiomaticCircuits.smc_natCastField n + 1) * u = _
              rw [NonOrderedField.right_distrib, one_mul, add_comm]
            rw [hSuccCast (m0 + 1) w, hSuccCast m0 gap]
            calc a + (w + _root_.AxiomaticCircuits.smc_natCastField (m0 + 1) * w) +
                  (gap + _root_.AxiomaticCircuits.smc_natCastField m0 * gap)
              _ = ((a + w) + _root_.AxiomaticCircuits.smc_natCastField (m0 + 1) * w) +
                    (gap + _root_.AxiomaticCircuits.smc_natCastField m0 * gap) := by
                  rw [add_assoc a w]
              _ = (((a + w) + gap) + _root_.AxiomaticCircuits.smc_natCastField (m0 + 1) * w) +
                    _root_.AxiomaticCircuits.smc_natCastField m0 * gap := by
                  rw [← add_assoc ((a + w) + _root_.AxiomaticCircuits.smc_natCastField (m0 + 1) * w) gap,
                      add_assoc (a + w) (_root_.AxiomaticCircuits.smc_natCastField (m0 + 1) * w) gap,
                      add_comm (_root_.AxiomaticCircuits.smc_natCastField (m0 + 1) * w) gap,
                      ← add_assoc (a + w) gap (_root_.AxiomaticCircuits.smc_natCastField (m0 + 1) * w)]
          rw [hAlg]
          exact _root_.AxiomaticCircuits.hyst_le_trans
            (_root_.AxiomaticCircuits.hyst_add_le_add
              (_root_.AxiomaticCircuits.hyst_add_le_add hA (le_refl _)) (le_refl _))
            hRec
  have hBound : ∀ ivs : List (F × F),
      ivs.length = k + 1 →
      (∀ iv, iv ∈ ivs → L ≤ iv.1 ∧ iv.1 + w ≤ iv.2 ∧ iv.2 ≤ R) →
      PairwiseGapSepIntervals gap ivs →
      _root_.AxiomaticCircuits.smc_natCastField (k + 1) * w +
        _root_.AxiomaticCircuits.smc_natCastField k * gap ≤ R - L := by
    intro ivs hLen hBnd hSep
    have ⟨s, hSLen, hSMem, hSSort, hSSep⟩ := hSortExists ivs hSep
    have hChain := hSortedChain k s L (hSLen.trans hLen) hSSort hSSep
      (fun iv hiv => hBnd iv ((hSMem iv).1 hiv))
    have hSub := _root_.AxiomaticCircuits.hyst_add_le_add hChain (le_refl (-L))
    rw [add_assoc L (_root_.AxiomaticCircuits.smc_natCastField (k + 1) * w),
        add_comm L (_root_.AxiomaticCircuits.smc_natCastField (k + 1) * w +
          _root_.AxiomaticCircuits.smc_natCastField k * gap),
        add_assoc (_root_.AxiomaticCircuits.smc_natCastField (k + 1) * w +
          _root_.AxiomaticCircuits.smc_natCastField k * gap) L (-L),
        add_neg_cancel, add_zero, ← sub_eq_add_neg] at hSub
    exact hSub
  refine ⟨hBound, fun hCap ⟨ivs, hLen, hBnd, hSep⟩ => ?_⟩
  have hLe := hBound ivs hLen hBnd hSep
  have hContra : R - L < R - L :=
    match (OrderedField.le_def _ _).1 hLe with
    | .inl h => OrderedField.lt_trans hCap h
    | .inr heq => by rw [heq] at hCap; exact hCap
  exact OrderedField.lt_irrefl (R - L) hContra

/-- **Theorem TKP-NG7 (`net_tagged_drc_insufficient_for_blind_lvs`)**:
    Formal soundness-separation theorem directly on the production checkers
    `checkPairwiseDiffNetDisjoint` and `checkBlindPinPartitionLvsBool` (`0` axioms):
    1. **Open-Circuit Bypass:** There exists a 3-primitive copper geometry passing
       `checkPairwiseDiffNetDisjoint = true` (and `checkTaggedLayerDisjoint = true`) while failing
       tag-blind LVS (`checkBlindPinPartitionLvsBool = false`) due to a disconnected net.
    2. **Forged-Tag Short Bypass:** There exists a 2-primitive copper geometry where forged identical
       net tags pass `checkPairwiseDiffNetDisjoint = true` while tag-blind LVS immediately catches
       the physical copper short (`checkBlindPinPartitionLvsBool = false`)! -/
theorem net_tagged_drc_insufficient_for_blind_lvs :
    (∃ (tagged : List (Nat × Box2DUm)) (blind : List BlindCuPrim)
       (nets : List Nat) (pins : List (Nat × Nat)),
      checkPairwiseDiffNetDisjoint tagged = true ∧
      checkTaggedLayerDisjoint tagged = true ∧
      checkBlindPinPartitionLvsBool blind nets pins = false) ∧
    (∃ (tagged : List (Nat × Box2DUm)) (blind : List BlindCuPrim)
       (nets : List Nat) (pins : List (Nat × Nat)),
      tagged.length = 2 ∧
      checkPairwiseDiffNetDisjoint tagged = true ∧
      checkBlindPinPartitionLvsBool blind nets pins = false) := by
  let b0 : Box2DUm := { x1 := 0, y1 := 0, x2 := 100, y2 := 100 }
  let b1 : Box2DUm := { x1 := 500, y1 := 0, x2 := 600, y2 := 100 }
  let b2 : Box2DUm := { x1 := 1000, y1 := 0, x2 := 1100, y2 := 100 }
  let bShort : Box2DUm := { x1 := 50, y1 := 0, x2 := 150, y2 := 100 }
  refine ⟨⟨[(1, b0), (1, b1), (2, b2)],
           [.topCuRect b0, .topCuRect b1, .topCuRect b2],
           [1, 2], [(0, 1), (1, 1), (2, 2)],
           rfl, rfl, rfl⟩,
          ⟨[(1, b0), (1, bShort)],
           [.topCuRect b0, .topCuRect bShort],
           [1, 2], [(0, 1), (1, 2)],
           rfl, rfl, rfl⟩⟩

/-- Count vertices in `Fin V` satisfying a Boolean predicate (for Euler–Betti rank counting). -/
def finCountPred : (V : Nat) → (Fin V → Bool) → Nat
  | 0, _ => 0
  | V + 1, p =>
    (if p ⟨V, Nat.lt_succ_self V⟩ then 1 else 0) +
      finCountPred V (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Number of forest roots (`β₀ = connected components`) in a spanning-forest parent map. -/
def forestRootCount (V : Nat) (parent : Fin V → Fin V) : Nat :=
  finCountPred V (fun v => (parent v).val == v.val)

/-- Number of forest tree edges (`E_forest`) in a spanning-forest parent map. -/
def forestEdgeCount (V : Nat) (parent : Fin V → Fin V) : Nat :=
  finCountPred V (fun v => !((parent v).val == v.val))

/-- `k`-step iteration of a spanning-forest parent pointer `parentᵏ(v)`. -/
def iterForestParent {V : Nat} (parent : Fin V → Fin V) : Nat → Fin V → Fin V
  | 0, v => v
  | k + 1, v => parent (iterForestParent parent k v)

/-- **Theorem TKP-OOB2A (`spanning_forest_euler_betti_and_loop_cyclomatic_count`)**:
    Combinatorial Euler–Poincaré / First Betti Homology theorem for depth-certified copper
    spanning forests (`0` axioms):
    Given `V` copper primitives, parent pointers `parent : Fin V → Fin V`, depth certificate
    `depth : Fin V → Nat` (`∀ v, (parent v).val ≠ v.val → depth (parent v) < depth v`), and
    total undirected copper contacts `E_tot ≥ E_forest`:
    1. **Exact Spanning-Forest Euler Identity (`β₁(forest) = 0`):** `E_forest + β₀ = V`.
    2. **Constructive Acyclicity:** Every `k ≥ 1`-step non-root parent walk strictly decreases depth
       by `≥ k` (`depth (parentᵏ(v)) + k ≤ depth v`), hence `parentᵏ(v) ≠ v` (zero forest cycles!).
    3. **Exact First Betti Copper Loop Count:** With `β₁ := E_tot - E_forest`, the subtraction-free
       Euler–Poincaré balance `V + β₁ = E_tot + β₀` holds identically! -/
theorem spanning_forest_euler_betti_and_loop_cyclomatic_count
    (V eTot : Nat) (parent : Fin V → Fin V) (depth : Fin V → Nat)
    (hDesc : ∀ v : Fin V, (parent v).val ≠ v.val → depth (parent v) < depth v)
    (hForestLeTot : forestEdgeCount V parent ≤ eTot) :
    let eForest := forestEdgeCount V parent
    let beta0   := forestRootCount V parent
    let beta1   := eTot - eForest
    (eForest + beta0 = V) ∧
    (∀ (k : Nat) (v : Fin V), 1 ≤ k →
      (∀ j : Nat, j < k → (parent (iterForestParent parent j v)).val ≠ (iterForestParent parent j v).val) →
      depth (iterForestParent parent k v) + k ≤ depth v ∧
      iterForestParent parent k v ≠ v) ∧
    (V + beta1 = eTot + beta0) := by
  have hCountSplit : ∀ (n : Nat) (p : Fin n → Bool),
      finCountPred n (fun i => !(p i)) + finCountPred n p = n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n0 ih =>
      intro p
      unfold finCountPred
      dsimp only
      rw [_root_.AxiomaticCircuits.shared_248_n_swap_inner_b,
          ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      cases p ⟨n0, Nat.lt_succ_self n0⟩ with
      | true =>
        change (0 + 1) + n0 = n0 + 1
        rw [Nat.zero_add, Nat.add_comm]
      | false =>
        change (1 + 0) + n0 = n0 + 1
        rw [Nat.add_zero, Nat.add_comm]
  have hEulerForest : forestEdgeCount V parent + forestRootCount V parent = V :=
    hCountSplit V (fun v => (parent v).val == v.val)
  have hDepthDrop : ∀ (k : Nat) (v : Fin V),
      (∀ j : Nat, j < k → (parent (iterForestParent parent j v)).val ≠ (iterForestParent parent j v).val) →
      depth (iterForestParent parent k v) + k ≤ depth v := by
    intro k; induction k with
    | zero => intro v _; rw [Nat.add_zero]; exact Nat.le_refl _
    | succ k0 ih =>
      intro v hAll
      have hPrev := ih v (fun j hj => hAll j (Nat.lt_succ_of_lt hj))
      have hStep := hDesc (iterForestParent parent k0 v) (hAll k0 (Nat.lt_succ_self k0))
      change depth (parent (iterForestParent parent k0 v)) + (k0 + 1) ≤ depth v
      have hRearr : depth (parent (iterForestParent parent k0 v)) + (k0 + 1) =
          (depth (parent (iterForestParent parent k0 v)) + 1) + k0 := by
        rw [Nat.add_comm k0 1, ← Nat.add_assoc]
      rw [hRearr]
      exact Nat.le_trans (Nat.add_le_add_right hStep k0) hPrev
  have hAcyc : ∀ (k : Nat) (v : Fin V), 1 ≤ k →
      (∀ j : Nat, j < k → (parent (iterForestParent parent j v)).val ≠ (iterForestParent parent j v).val) →
      depth (iterForestParent parent k v) + k ≤ depth v ∧
      iterForestParent parent k v ≠ v := by
    intro k v hk hAll
    have hDrop := hDepthDrop k v hAll
    refine ⟨hDrop, fun hEq => ?_⟩
    rw [hEq] at hDrop
    have hLt : depth v < depth v + k := Nat.lt_of_lt_of_le (Nat.lt_succ_self (depth v))
      (Nat.add_le_add_left hk (depth v))
    exact Nat.not_lt_of_ge hDrop hLt
  have hNatAddSub : ∀ (a b : Nat), a ≤ b → a + (b - a) = b := by
    intro a; induction a with
    | zero => intro b _; rw [Nat.sub_zero, Nat.zero_add]
    | succ a0 ih =>
      intro b hab; cases b with
      | zero => exact nomatch hab
      | succ b0 => rw [Nat.succ_sub_succ, Nat.succ_add]; exact congrArg Nat.succ (ih b0 (Nat.le_of_succ_le_succ hab))
  have hBetti : V + (eTot - forestEdgeCount V parent) = eTot + forestRootCount V parent := by
    calc V + (eTot - forestEdgeCount V parent)
      _ = (forestEdgeCount V parent + forestRootCount V parent) + (eTot - forestEdgeCount V parent) := by
          rw [hEulerForest]
      _ = (forestRootCount V parent + forestEdgeCount V parent) + (eTot - forestEdgeCount V parent) := by
          rw [Nat.add_comm (forestEdgeCount V parent) (forestRootCount V parent)]
      _ = forestRootCount V parent + (forestEdgeCount V parent + (eTot - forestEdgeCount V parent)) :=
          Nat.add_assoc _ _ _
      _ = forestRootCount V parent + eTot := by rw [hNatAddSub _ _ hForestLeTot]
      _ = eTot + forestRootCount V parent := Nat.add_comm _ _
  exact ⟨hEulerForest, hAcyc, hBetti⟩

mutual
  /-- Arbitrary `n`-ary multi-rail PCBA architecture tree (`PcbaStageTree`), generalizing binary
      `SystemGraphSpec` to arbitrary fanout colored-operad trees (`0` dependent casts, `0` axioms). -/
  inductive PcbaStageTree (Color : Type) (Prim : List Color → Color → Type u) : Color → Type u where
    | wire (c : Color) : PcbaStageTree Color Prim c
    | node {ins : List Color} {out : Color}
        (op : Prim ins out) (children : PcbaStageForest Color Prim ins) :
        PcbaStageTree Color Prim out

  /-- Ordered forest of `n` child subtrees feeding an `n`-ary PCBA operad node. -/
  inductive PcbaStageForest (Color : Type) (Prim : List Color → Color → Type u) : List Color → Type u where
    | nil : PcbaStageForest Color Prim []
    | cons {c : Color} {cs : List Color}
        (hd : PcbaStageTree Color Prim c) (tl : PcbaStageForest Color Prim cs) :
        PcbaStageForest Color Prim (c :: cs)
end

/-- Operad-algebra payload for a single multi-rail PCBA stage primitive: carries both its
    submodular BOM/feeder cost (`TurnkeyCostVal`) and its contractive stability factor (`0 ≤ κ ≤ 1`). -/
structure PcbaOperadStageData (F : Type u) [OrderedField F] where
  cost : TurnkeyCostVal
  stab : ContractiveFactorHom F

mutual
  /-- Evaluate total submodular `TurnkeyCostVal` across an arbitrary `n`-ary `PcbaStageTree`. -/
  def evalTreeCost {Color : Type} {F : Type u} [OrderedField F] :
      {c : Color} → PcbaStageTree Color (fun _ _ => PcbaOperadStageData F) c → TurnkeyCostVal
    | _, .wire _ => { unitMicroUsd := 0, activeSkus := [] }
    | _, .node op ch => TurnkeyCostVal.combine op.cost (evalForestCost ch)

  /-- Evaluate total submodular `TurnkeyCostVal` across an `n`-ary child forest. -/
  def evalForestCost {Color : Type} {F : Type u} [OrderedField F] :
      {cs : List Color} → PcbaStageForest Color (fun _ _ => PcbaOperadStageData F) cs → TurnkeyCostVal
    | _, .nil => { unitMicroUsd := 0, activeSkus := [] }
    | _, .cons hd tl => TurnkeyCostVal.combine (evalTreeCost hd) (evalForestCost tl)
end

mutual
  /-- Sum of independent (unshared-feeder) turnkey costs over all primitive nodes in a `PcbaStageTree`. -/
  def sumTreeIndependentCost (fees : List Nat) {Color : Type} {F : Type u} [OrderedField F] :
      {c : Color} → PcbaStageTree Color (fun _ _ => PcbaOperadStageData F) c → Nat
    | _, .wire _ => 0
    | _, .node op ch => turnkeyTotalMicroUsd fees op.cost + sumForestIndependentCost fees ch

  /-- Sum of independent turnkey costs across an `n`-ary child forest. -/
  def sumForestIndependentCost (fees : List Nat) {Color : Type} {F : Type u} [OrderedField F] :
      {cs : List Color} → PcbaStageForest Color (fun _ _ => PcbaOperadStageData F) cs → Nat
    | _, .nil => 0
    | _, .cons hd tl => sumTreeIndependentCost fees hd + sumForestIndependentCost fees tl
end

mutual
  /-- Evaluate composite contractive stability morphism in `ContractiveStabilityUCat F` across
      an arbitrary `n`-ary `PcbaStageTree` (strict colored-operad algebra!). -/
  def evalTreeStability {Color : Type} {F : Type u} [OrderedField F] :
      {c : Color} → PcbaStageTree Color (fun _ _ => PcbaOperadStageData F) c → ContractiveFactorHom F
    | _, .wire _ => (ContractiveStabilityUCat F).id ()
    | _, .node op ch => ContractiveFactorHom.mul op.stab (evalForestStability ch)

  /-- Evaluate composite contractive stability morphism across an `n`-ary child forest. -/
  def evalForestStability {Color : Type} {F : Type u} [OrderedField F] :
      {cs : List Color} → PcbaStageForest Color (fun _ _ => PcbaOperadStageData F) cs → ContractiveFactorHom F
    | _, .nil => (ContractiveStabilityUCat F).id ()
    | _, .cons hd tl => ContractiveFactorHom.mul (evalTreeStability hd) (evalForestStability tl)
end

mutual
  /-- Predicate asserting that some primitive node anywhere inside an `n`-ary `PcbaStageTree`
      has a strictly contractive factor (`op.stab.kappa < 1`). -/
  def TreeHasStrictContractiveNode {Color : Type} {F : Type u} [OrderedField F] :
      {c : Color} → PcbaStageTree Color (fun _ _ => PcbaOperadStageData F) c → Prop
    | _, .wire _ => False
    | _, .node op ch => op.stab.kappa < 1 ∨ ForestHasStrictContractiveNode ch

  /-- Forest counterpart of `TreeHasStrictContractiveNode`. -/
  def ForestHasStrictContractiveNode {Color : Type} {F : Type u} [OrderedField F] :
      {cs : List Color} → PcbaStageForest Color (fun _ _ => PcbaOperadStageData F) cs → Prop
    | _, .nil => False
    | _, .cons hd tl => TreeHasStrictContractiveNode hd ∨ ForestHasStrictContractiveNode tl
end

mutual
  private theorem operad_tree_cost_and_strict {Color : Type} {F : Type u} [OrderedField F]
      (fees : List Nat) :
      {c0 : Color} → (tr : PcbaStageTree Color (fun _ _ => PcbaOperadStageData F) c0) →
        turnkeyTotalMicroUsd fees (evalTreeCost tr) ≤ sumTreeIndependentCost fees tr ∧
        (TreeHasStrictContractiveNode tr → (evalTreeStability tr).kappa < 1)
    | _, .wire _ =>
      ⟨by unfold evalTreeCost sumTreeIndependentCost turnkeyTotalMicroUsd
          dsimp only
          have hZ : skuFeederFee fees [] = 0 := by cases fees <;> rfl
          rw [hZ]; exact Nat.le_refl 0,
       fun h => nomatch h⟩
    | _, .node op ch =>
      let ⟨hChCost, hChStrict⟩ := operad_forest_cost_and_strict fees ch
      let hSub := (turnkeyCost_lax_monoidal_pareto_and_admissible_lb fees op.cost (evalForestCost ch) op.cost).2.1
      ⟨Nat.le_trans hSub (Nat.add_le_add_left hChCost (turnkeyTotalMicroUsd fees op.cost)),
       fun hStr => by
         cases hStr with
         | inl hOp =>
           dsimp only [evalTreeStability, ContractiveFactorHom.mul]
           have h1 : op.stab.kappa * (evalForestStability ch).kappa ≤ op.stab.kappa * 1 :=
             _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left op.stab.hNonneg (evalForestStability ch).hLeOne
           rw [mul_one] at h1
           cases (OrderedField.le_def _ _).1 h1 with
           | inl hlt => exact OrderedField.lt_trans hlt hOp
           | inr heq => rw [heq]; exact hOp
         | inr hCh =>
           have hChLt := hChStrict hCh
           dsimp only [evalTreeStability, ContractiveFactorHom.mul]
           have h1 : op.stab.kappa * (evalForestStability ch).kappa ≤ 1 * (evalForestStability ch).kappa :=
             _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right op.stab.hLeOne (evalForestStability ch).hNonneg
           rw [one_mul] at h1
           cases (OrderedField.le_def _ _).1 h1 with
           | inl hlt => exact OrderedField.lt_trans hlt hChLt
           | inr heq => rw [heq]; exact hChLt⟩

  private theorem operad_forest_cost_and_strict {Color : Type} {F : Type u} [OrderedField F]
      (fees : List Nat) :
      {cs0 : List Color} → (fr : PcbaStageForest Color (fun _ _ => PcbaOperadStageData F) cs0) →
        turnkeyTotalMicroUsd fees (evalForestCost fr) ≤ sumForestIndependentCost fees fr ∧
        (ForestHasStrictContractiveNode fr → (evalForestStability fr).kappa < 1)
    | _, .nil =>
      ⟨by unfold evalForestCost sumForestIndependentCost turnkeyTotalMicroUsd
          dsimp only
          have hZ : skuFeederFee fees [] = 0 := by cases fees <;> rfl
          rw [hZ]; exact Nat.le_refl 0,
       fun h => nomatch h⟩
    | _, .cons hd tl =>
      let ⟨hHdC, hHdS⟩ := operad_tree_cost_and_strict fees hd
      let ⟨hTlC, hTlS⟩ := operad_forest_cost_and_strict fees tl
      let hSub := (turnkeyCost_lax_monoidal_pareto_and_admissible_lb fees (evalTreeCost hd) (evalForestCost tl) (evalTreeCost hd)).2.1
      ⟨Nat.le_trans hSub (Nat.add_le_add hHdC hTlC),
       fun hStr => by
         cases hStr with
         | inl hH =>
           have hHdLt := hHdS hH
           dsimp only [evalForestStability, ContractiveFactorHom.mul]
           have h1 : (evalTreeStability hd).kappa * (evalForestStability tl).kappa ≤ (evalTreeStability hd).kappa * 1 :=
             _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (evalTreeStability hd).hNonneg (evalForestStability tl).hLeOne
           rw [mul_one] at h1
           cases (OrderedField.le_def _ _).1 h1 with
           | inl hlt => exact OrderedField.lt_trans hlt hHdLt
           | inr heq => rw [heq]; exact hHdLt
         | inr hT =>
           have hTlLt := hTlS hT
           dsimp only [evalForestStability, ContractiveFactorHom.mul]
           have h1 : (evalTreeStability hd).kappa * (evalForestStability tl).kappa ≤ 1 * (evalForestStability tl).kappa :=
             _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right (evalTreeStability hd).hLeOne (evalForestStability tl).hNonneg
           rw [one_mul] at h1
           cases (OrderedField.le_def _ _).1 h1 with
           | inl hlt => exact OrderedField.lt_trans hlt hTlLt
           | inr heq => rw [heq]; exact hTlLt⟩
end

/-- **Invented Theorem TKP-OOB2B (`pcba_colored_operad_lax_cost_and_strict_stability_algebras`)**:
    Arbitrary `n`-ary multi-rail PCBA colored-operad theorem (`0` axioms):
    For EVERY finite `n`-ary PCBA architecture tree `t : PcbaStageTree Color _ c` over ANY
    `[OrderedField F]`:
    1. **Lax Submodular Cost Operad Algebra:** Shared-feeder turnkey cost of the entire `n`-ary
       tree NEVER exceeds the sum of independent stage costs:
       `turnkeyTotalMicroUsd fees (evalTreeCost t) ≤ sumTreeIndependentCost fees t`.
    2. **Strict Contractive Stability Operad Algebra:** The composite tree factor inhabits
       `ContractiveStabilityUCat F` (`0 ≤ (evalTreeStability t).kappa ≤ 1`).
    3. **Tree-Wide Two-Sided Contractive Ideal Absorption → Middlebrook Nyquist Non-Encirclement:**
       If ANY primitive stage anywhere in `t` is strictly contractive (`TreeHasStrictContractiveNode t`),
       then `(evalTreeStability t).kappa < 1`, and for ANY complex return ratio `Tm` bounded by
       `(evalTreeStability t).kappa`, `(1 - κ_tree)² ≤ normSq (1 + Tm)` and `1 + Tm ≠ 0`! -/
theorem pcba_colored_operad_lax_cost_and_strict_stability_algebras
    {Color : Type} {F : Type u} [OrderedField F]
    (fees : List Nat) {c : Color}
    (t : PcbaStageTree Color (fun _ _ => PcbaOperadStageData F) c) :
    turnkeyTotalMicroUsd fees (evalTreeCost t) ≤ sumTreeIndependentCost fees t ∧
    ((0 : F) ≤ (evalTreeStability t).kappa ∧ (evalTreeStability t).kappa ≤ 1) ∧
    (TreeHasStrictContractiveNode t →
      (evalTreeStability t).kappa < 1 ∧
      ∀ Tm : ComplexExt F,
        ComplexExt.normSq Tm ≤ (evalTreeStability t).kappa * (evalTreeStability t).kappa →
        (1 - (evalTreeStability t).kappa) * (1 - (evalTreeStability t).kappa) ≤
          ComplexExt.normSq (ComplexExt.one + Tm) ∧
        ComplexExt.one + Tm ≠ ComplexExt.zero) := by
  have ⟨hCost, hStrict⟩ := operad_tree_cost_and_strict fees t
  refine ⟨hCost, ⟨(evalTreeStability t).hNonneg, (evalTreeStability t).hLeOne⟩, fun hNode => ?_⟩
  have hLt1 := hStrict hNode
  refine ⟨hLt1, fun Tm hTm => ?_⟩
  have hMid := middlebrook_returnRatio_nyquist_nonEncirclement_and_peaking_bounds
    Tm (evalTreeStability t).hNonneg hLt1 hTm
  exact ⟨hMid.1, hMid.2.1⟩

end TurnkeyPcba

end AxiomaticCircuits
