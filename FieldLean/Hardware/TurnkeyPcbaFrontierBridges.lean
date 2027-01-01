import FieldLean.Hardware.TurnkeyPcbaObstructionsAndFrontier
import FieldLean.Hardware.TurnkeyPcbaNonThinCategoricalTheory

set_option autoImplicit false

/-!
# Turnkey PCBA Frontier Compiler Bridges (2-Kharitonov, Heterogeneous Cut Packing & Dual Fast-Path)

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`,
`0 warnings`, `0 maxHeartbeats` overrides) bridges connecting the foundational obstruction &
stability theorems of `TurnkeyPcbaObstructionsAndFrontier` directly to the live executable compiler:

1. **Sharp 2-Kharitonov & Classical 4-Kharitonov Quartic Stability + Live Compiler Bridge**:
   - `routhHurwitz_quartic_2corner_kharitonov_iff` (Anderson–Jury–Mansour 1987 sharp `K₂, K₃`
     equivalence + automatic `Δ₂ > 0`).
   - `routhHurwitz_quartic_4kharitonov_iff` (classical 4-Kharitonov equivalence).
   - `checkBoardProofBasedPhysicsBool_certifies_interval_routhHurwitz_kharitonov` (live bridge
     from catalog-driven `LdoOpenLoopPlantSpec` & `skQuarticPolyBounds` inside
     `checkBoardProofBasedPhysicsBool` directly to universal `[OrderedField F]` theorems).
   - `skQuarticPolyBounds_encloses_continuous_sallenKey_poly` (exact `[OrderedField F]` enclosure
     of the continuous 4th-order 2-pole op-amp Sallen–Key closed-loop polynomial across exact
     quadratic tolerance products `(1 ± ε_R)(1 ± ε_C)`, plus direct 2-Kharitonov stability closure).
2. **Live Primal–Dual Fast-Path Synthesis Optimality**:
   - `synthesizeComplexSystemWithDualHint_sound_and_optimal` (bridges live
     `synthesizeComplexSystemWithDualHint` to `submodular_feeder_primal_dual_gap_and_lagrangian_certificate`
     and `synthesizeComplexSystemWithCatalog_sound_and_cost_optimal`).
3. **Heterogeneous-Width Manhattan Packing, Board Cut-Line Bridge & Gerber FS46 Codec Closure**:
   - `manhattan_cut_congestion_heterogeneous_packing_bound` (arbitrary per-trace widths).
   - `routedBoard_cutLine_bcu_tracks_packing_bound` (concrete bridge from `RoutedPcbaBoard` +
     `checkTaggedLayerDisjoint` + `traceSegBox` directly to heterogeneous cut-line packing).
   - `parseGerberFs46Coord_emitGerberFs46Coord_roundtrip` & `emitGerberFs46Coord_injective`
     (inductive base-10 roundtrip & injectivity for ALL `x : Int` on Gerber `%FSLAX46Y46*%` coords).
4. **Order-Theoretic / Thin-Preorder Functorial Certificates (`TKP-CAT18`–`TKP-CAT21`)**:
   - Thin-preorder (`equiv := True`) `UCategory` / `UFunctor` / `UNatTrans` / `UIso` / `UCatEquiv`
     packaging of the compiler bridges (genuinely non-thin Setoid categorical theory `TKP-CAT22`–`25`
     lives in `TurnkeyPcbaNonThinCategoricalTheory.lean`).
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

universe u

private def SortedIvLoHet {F : Type u} [OrderedField F] : List (F × F) → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → x.1 ≤ y.1) ∧ SortedIvLoHet xs

/-- **Sharp 2-Kharitonov Quartic Stability Theorem (`routhHurwitz_quartic_2corner_kharitonov_iff`)**:
    Anderson–Jury–Mansour (1987) sharp 2-polynomial Kharitonov theorem over ANY `[OrderedField F]`
    (`0` axioms):
    For any 5D positive-interval tolerance hypercube `I₀ × I₁ × I₂ × I₃ × I₄`, EVERY quartic
    `a₀ s⁴ + a₁ s³ + a₂ s² + a₃ s + a₄` in the hypercube satisfies BOTH Routh–Hurwitz inequalities
    (`Δ₂ = a₁ a₂ - a₀ a₃ > 0` AND `Δ₃ = a₁ a₂ a₃ - a₀ a₃² - a₁² a₄ > 0`) **if and only if** `Δ₃ > 0`
    holds at JUST TWO classical Kharitonov polynomials:
    - `K₂ = (I₀⁺, I₁⁻, I₂⁻, I₃⁺, I₄⁺)` (upper even + upper odd, ratio `r_min = I₁⁻ / I₃⁺`), and
    - `K₃ = (I₀⁺, I₁⁺, I₂⁻, I₃⁻, I₄⁺)` (upper even + lower odd, ratio `r_max = I₁⁺ / I₃⁻`).
    Proved algebraically via exact homogenization `Δ₃(I₀⁺, a₁, I₂⁻, a₃, I₄⁺) = a₃² · g(a₁ / a₃)`
    and `orderedField_concave_quadratic_vertex_min` on the concave quadratic `g(r) = -I₄⁺ r² + I₂⁻ r - I₀⁺`! -/
theorem routhHurwitz_quartic_2corner_kharitonov_iff
    {F : Type u} [OrderedField F]
    (I0 I1 I2 I3 I4 : PosInterval F) :
    ((∀ a0 a1 a2 a3 a4 : F, I0.mem a0 → I1.mem a1 → I2.mem a2 → I3.mem a3 → I4.mem a4 →
        (0 : F) < routhHurwitzCubicDet a0 a1 a2 a3 ∧
        (0 : F) < routhHurwitzQuarticDet a0 a1 a2 a3 a4) ↔
      ((0 : F) < routhHurwitzQuarticDet I0.hi I1.lo I2.lo I3.hi I4.hi ∧
       (0 : F) < routhHurwitzQuarticDet I0.hi I1.hi I2.lo I3.lo I4.hi)) := by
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
  have hHomog : ∀ (u v : F), v ≠ 0 →
      routhHurwitzQuarticDet I0.hi u I2.lo v I4.hi =
        (v * v) * concaveQuadEval I4.hi I2.lo (-I0.hi) (u / v) := by
    intro u v hv
    unfold routhHurwitzQuarticDet concaveQuadEval
    rw [mul_add, mul_add, _root_.AxiomaticCircuits.shared_614_mul_neg,
        _root_.AxiomaticCircuits.shared_614_mul_neg]
    have hSq : (v * v) * (I4.hi * ((u / v) * (u / v))) = (u * u) * I4.hi := by
      rw [div_eq_mul_inv,
          ← mul_assoc (v * v) I4.hi, mul_comm (v * v) I4.hi, mul_assoc I4.hi (v * v),
          mul_assoc v v ((u * inv v) * (u * inv v)),
          ← mul_assoc v (u * inv v) (u * inv v),
          mul_comm v (u * inv v), mul_assoc u (inv v) v,
          inv_mul_cancel hv, mul_one,
          mul_comm v (u * (u * inv v)), mul_assoc u (u * inv v) v,
          mul_assoc u (inv v) v, inv_mul_cancel hv, mul_one,
          mul_comm I4.hi (u * u)]
    have hLin : (v * v) * (I2.lo * (u / v)) = (u * I2.lo) * v := by
      rw [div_eq_mul_inv, ← mul_assoc (v * v) I2.lo, mul_comm (v * v) I2.lo,
          mul_assoc I2.lo (v * v), mul_assoc v v (u * inv v),
          ← mul_assoc v u (inv v), mul_comm v u, mul_assoc u v (inv v),
          mul_inv_cancel hv, mul_one, ← mul_assoc I2.lo v u,
          mul_comm I2.lo v, mul_assoc v I2.lo u, mul_comm v (I2.lo * u),
          mul_comm I2.lo u]
    have hCst : (v * v) * I0.hi = I0.hi * (v * v) := mul_comm (v * v) I0.hi
    rw [hSq, hLin, hCst, sub_eq_add_neg, sub_eq_add_neg,
        add_comm (-((u * u) * I4.hi)) ((u * I2.lo) * v),
        add_assoc ((u * I2.lo) * v) (-((u * u) * I4.hi)) (-(I0.hi * (v * v))),
        add_comm (-((u * u) * I4.hi)) (-(I0.hi * (v * v))),
        ← add_assoc ((u * I2.lo) * v) (-(I0.hi * (v * v))) (-((u * u) * I4.hi))]
  refine ⟨fun hAll =>
      ⟨(hAll _ _ _ _ _ (hMemHi I0) (hMemLo I1) (hMemLo I2) (hMemHi I3) (hMemHi I4)).2,
       (hAll _ _ _ _ _ (hMemHi I0) (hMemHi I1) (hMemLo I2) (hMemLo I3) (hMemHi I4)).2⟩,
    fun ⟨hK2, hK3⟩ a0 a1 a2 a3 a4 h0 h1 h2 h3 h4 => ?_⟩
  have hQPosOfDet : ∀ {u v : F}, (0 : F) < v →
      (0 : F) < routhHurwitzQuarticDet I0.hi u I2.lo v I4.hi →
      (0 : F) < concaveQuadEval I4.hi I2.lo (-I0.hi) (u / v) := fun {u v} hv hDet => by
    rw [hHomog u v (ne_of_gt hv)] at hDet
    have hV2Pos : (0 : F) < v * v := OrderedField.mul_pos hv hv
    have hMul := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hDet (inv_pos hV2Pos)
    rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt hV2Pos), one_mul] at hMul
    exact hMul
  have hQ2 : (0 : F) < concaveQuadEval I4.hi I2.lo (-I0.hi) (I1.lo / I3.hi) :=
    hQPosOfDet I3.hi_pos hK2
  have hQ3 : (0 : F) < concaveQuadEval I4.hi I2.lo (-I0.hi) (I1.hi / I3.lo) :=
    hQPosOfDet I3.hPos hK3
  have hRLo : I1.lo / I3.hi ≤ a1 / a3 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact hMulLe (le_of_lt (I1.mem_pos h1)) (le_of_lt (inv_pos I3.hi_pos)) h1.1
      (_root_.AxiomaticCircuits.shared_138_inv_le_inv_of_pos (I3.mem_pos h3) h3.2)
  have hRHi : a1 / a3 ≤ I1.hi / I3.lo := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact hMulLe (le_of_lt I1.hi_pos) (le_of_lt (inv_pos (I3.mem_pos h3))) h1.2
      (_root_.AxiomaticCircuits.shared_138_inv_le_inv_of_pos I3.hPos h3.1)
  have hQMid : (0 : F) < concaveQuadEval I4.hi I2.lo (-I0.hi) (a1 / a3) :=
    (orderedField_concave_quadratic_vertex_min
      I4.hi I2.lo (-I0.hi) (I1.lo / I3.hi) (I1.hi / I3.lo) (a1 / a3)).2.2
      (le_of_lt I4.hi_pos) hRLo hRHi 0 hQ2 hQ3
  have ha3Pos : (0 : F) < a3 := I3.mem_pos h3
  have hDetFixed : (0 : F) < routhHurwitzQuarticDet I0.hi a1 I2.lo a3 I4.hi := by
    rw [hHomog a1 a3 (ne_of_gt ha3Pos)]
    exact OrderedField.mul_pos (OrderedField.mul_pos ha3Pos ha3Pos) hQMid
  have hMono024 : routhHurwitzQuarticDet I0.hi a1 I2.lo a3 I4.hi ≤
      routhHurwitzQuarticDet a0 a1 a2 a3 a4 := by
    unfold routhHurwitzQuarticDet
    have hT1 : (a1 * I2.lo) * a3 ≤ (a1 * a2) * a3 :=
      _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right
        (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt (I1.mem_pos h1)) h2.1)
        (le_of_lt ha3Pos)
    have hT2 : a0 * (a3 * a3) ≤ I0.hi * (a3 * a3) :=
      _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right h0.2
        (_root_.AxiomaticCircuits.sq_nonneg a3)
    have hT3 : (a1 * a1) * a4 ≤ (a1 * a1) * I4.hi :=
      _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left
        (_root_.AxiomaticCircuits.sq_nonneg a1) h4.2
    exact _root_.AxiomaticCircuits.shared_45_w1a4_sub_le_sub_of_le_of_le
      (_root_.AxiomaticCircuits.shared_45_w1a4_sub_le_sub_of_le_of_le hT1 hT2) hT3
  have hDet3 : (0 : F) < routhHurwitzQuarticDet a0 a1 a2 a3 a4 := hLtOfLe hDetFixed hMono024
  have hDet2 : (0 : F) < routhHurwitzCubicDet a0 a1 a2 a3 := by
    have hTermPos : (0 : F) < (a1 * a1) * a4 :=
      OrderedField.mul_pos (OrderedField.mul_pos (I1.mem_pos h1) (I1.mem_pos h1)) (I4.mem_pos h4)
    have hAddPos : (0 : F) < routhHurwitzQuarticDet a0 a1 a2 a3 a4 + (a1 * a1) * a4 :=
      add_pos hDet3 hTermPos
    unfold routhHurwitzQuarticDet at hAddPos
    rw [sub_eq_add_neg ((a1 * a2) * a3 - a0 * (a3 * a3)), add_assoc, neg_add_cancel, add_zero] at hAddPos
    have hFac : (a1 * a2) * a3 - a0 * (a3 * a3) = routhHurwitzCubicDet a0 a1 a2 a3 * a3 := by
      unfold routhHurwitzCubicDet
      rw [sub_eq_add_neg (a1 * a2), NonOrderedField.right_distrib,
          _root_.AxiomaticCircuits.shared_828_neg_mul, mul_assoc a0 a3 a3, ← sub_eq_add_neg]
    rw [hFac] at hAddPos
    have hFin := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right hAddPos (inv_pos ha3Pos)
    rw [zero_mul, mul_assoc, mul_inv_cancel (ne_of_gt ha3Pos), mul_one] at hFin
    exact hFin
  exact ⟨hDet2, hDet3⟩

/-- **Classical 4-Kharitonov Quartic Stability Equivalence (`routhHurwitz_quartic_4kharitonov_iff`)**:
    Exact classical 4-polynomial Kharitonov theorem (`K₁, K₂, K₃, K₄`) over ANY `[OrderedField F]`
    as a direct corollary of `routhHurwitz_quartic_2corner_kharitonov_iff` (`0` axioms). -/
theorem routhHurwitz_quartic_4kharitonov_iff
    {F : Type u} [OrderedField F]
    (I0 I1 I2 I3 I4 : PosInterval F) :
    ((∀ a0 a1 a2 a3 a4 : F, I0.mem a0 → I1.mem a1 → I2.mem a2 → I3.mem a3 → I4.mem a4 →
        (0 : F) < routhHurwitzCubicDet a0 a1 a2 a3 ∧
        (0 : F) < routhHurwitzQuarticDet a0 a1 a2 a3 a4) ↔
      ((0 : F) < routhHurwitzQuarticDet I0.lo I1.hi I2.hi I3.lo I4.lo ∧
       (0 : F) < routhHurwitzQuarticDet I0.hi I1.lo I2.lo I3.hi I4.hi ∧
       (0 : F) < routhHurwitzQuarticDet I0.hi I1.hi I2.lo I3.lo I4.hi ∧
       (0 : F) < routhHurwitzQuarticDet I0.lo I1.lo I2.hi I3.hi I4.lo)) := by
  have hMemLo : ∀ I : PosInterval F, I.mem I.lo := fun I => ⟨le_refl I.lo, I.hLe⟩
  have hMemHi : ∀ I : PosInterval F, I.mem I.hi := fun I => ⟨I.hLe, le_refl I.hi⟩
  refine ⟨fun hAll =>
      ⟨(hAll _ _ _ _ _ (hMemLo I0) (hMemHi I1) (hMemHi I2) (hMemLo I3) (hMemLo I4)).2,
       (hAll _ _ _ _ _ (hMemHi I0) (hMemLo I1) (hMemLo I2) (hMemHi I3) (hMemHi I4)).2,
       (hAll _ _ _ _ _ (hMemHi I0) (hMemHi I1) (hMemLo I2) (hMemLo I3) (hMemHi I4)).2,
       (hAll _ _ _ _ _ (hMemLo I0) (hMemLo I1) (hMemHi I2) (hMemHi I3) (hMemLo I4)).2⟩,
    fun ⟨_, hK2, hK3, _⟩ => (routhHurwitz_quartic_2corner_kharitonov_iff I0 I1 I2 I3 I4).2 ⟨hK2, hK3⟩⟩

/-- **Live Compiler Bridge (`checkBoardProofBasedPhysicsBool_certifies_interval_routhHurwitz_kharitonov`)**:
    Bridges the executable `ldoCubicRouthOk && afeQuarticKharitonovOk` gate inside
    `checkBoardProofBasedPhysicsBool` directly to universal continuous-interval 3rd-order Routh–Hurwitz
    and 4th-order Anderson–Jury–Mansour 2-Kharitonov stability over EVERY `[OrderedField F]` (`0` axioms):
    Whenever `checkBoardProofBasedPhysicsBool sys b = true`:
    1. Every `.ldoFixedReg` LDO stage `u` on `b` carries a catalog-calibrated datasheet plant
       `u.part.ldoPlantSpec = some pl` (`LdoOpenLoopPlantSpec`) and admits an RC damping network whose
       tolerance-propagated worst-case zero `tZLo100ns` (`r.part.tolPermille`, `c.part.tolPermille`,
       plus `±10%` silicon process spread on `pl.a0, pl.a1, pl.a2Base + pl.kZero * tZLo100ns, pl.a3`)
       certifies `Δ₂ > 0` across the entire continuous 4D coefficient hypercube.
    2. Every active `.dualRailOpAmp gbwKhz _` stage `u` on `b` yields exact topologically extracted
       Sallen–Key passives `(r1, tolR1, r2, tolR2, c1, tolC1, c2, tolC2)` and exact 4th-order 2-pole
       op-amp characteristic polynomial interval bounds `(a0Lo..a4Hi)` (`skQuarticPolyBounds`,
       propagating exact quadratic passive tolerance products `(1 ± ε_R)(1 ± ε_C)` + `±25%` GBW spread)
       whose ENTIRE continuous 5D hypercube satisfies BOTH `Δ₂ > 0` AND `Δ₃ > 0` via
       `routhHurwitz_quartic_2corner_kharitonov_iff`! -/
theorem checkBoardProofBasedPhysicsBool_certifies_interval_routhHurwitz_kharitonov
    {F : Type u} [OrderedField F]
    (sys : SystemGraphSpec) (b : RoutedPcbaBoard)
    (hPhys : checkBoardProofBasedPhysicsBool sys b = true) :
    (∀ u, u ∈ b.schem.components → ∀ vNomMv iMax rTheta,
      u.part.category = .ldoFixedReg vNomMv iMax rTheta →
      ∃ (pl : LdoOpenLoopPlantSpec) (tZLo100ns : Nat),
        u.part.ldoPlantSpec = some pl ∧
        let a0 := pl.a0; let a1 := pl.a1; let a2Lo := pl.a2Base + pl.kZero * tZLo100ns; let a3 := pl.a3
        let cast := fun n : Nat => _root_.AxiomaticCircuits.smc_natCastField (F := F) n
        ∃ (I0 I1 I2 I3 : PosInterval F),
          I0.lo = cast (90 * a0) ∧ I0.hi = cast (110 * a0) ∧
          I1.lo = cast (90 * a1) ∧ I1.hi = cast (110 * a1) ∧
          I2.lo = cast (90 * a2Lo) ∧ I2.hi = cast (110 * a2Lo) ∧
          I3.lo = cast (90 * a3) ∧ I3.hi = cast (110 * a3) ∧
          ∀ c0 c1 c2 c3 : F, I0.mem c0 → I1.mem c1 → I2.mem c2 → I3.mem c3 →
            (0 : F) < routhHurwitzCubicDet c0 c1 c2 c3) ∧
    (∀ u, u ∈ b.schem.components → ∀ gbwKhz vMax,
      u.part.category = .dualRailOpAmp gbwKhz vMax →
      ∃ r1 tolR1 r2 tolR2 c1 tolC1 c2 tolC2 a0Lo a0Hi a1Lo a1Hi a2Lo a2Hi a3Lo a3Hi a4Lo a4Hi,
        extractSallenKeyPassives b.schem u = some (r1, tolR1, r2, tolR2, c1, tolC1, c2, tolC2) ∧
        skQuarticPolyBounds r1 tolR1 r2 tolR2 c1 tolC1 c2 tolC2 gbwKhz =
          some (a0Lo, a0Hi, a1Lo, a1Hi, a2Lo, a2Hi, a3Lo, a3Hi, a4Lo, a4Hi) ∧
        let cast := fun n : Nat => _root_.AxiomaticCircuits.smc_natCastField (F := F) n
        ∃ (I0 I1 I2 I3 I4 : PosInterval F),
          I0.lo = cast a0Lo ∧ I0.hi = cast a0Hi ∧
          I1.lo = cast a1Lo ∧ I1.hi = cast a1Hi ∧
          I2.lo = cast a2Lo ∧ I2.hi = cast a2Hi ∧
          I3.lo = cast a3Lo ∧ I3.hi = cast a3Hi ∧
          I4.lo = cast a4Lo ∧ I4.hi = cast a4Hi ∧
          ∀ c0 c1 c2 c3 c4 : F,
            I0.mem c0 → I1.mem c1 → I2.mem c2 → I3.mem c3 → I4.mem c4 →
            (0 : F) < routhHurwitzCubicDet c0 c1 c2 c3 ∧
            (0 : F) < routhHurwitzQuarticDet c0 c1 c2 c3 c4) := by
  have hAnd : ∀ {x y : Bool}, (x && y) = true → x = true ∧ y = true := fun {x y} h => by
    cases x with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hOr : ∀ {x y : Bool}, (x || y) = true → x = true ∨ y = true := fun {x y} h => by
    cases x with | true => exact .inl rfl | false => exact .inr h
  have hBleToLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
    intro m; induction m with
    | zero => intro n _; exact Nat.zero_le n
    | succ _ ih => intro n h; cases n with | zero => exact nomatch h | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  have hAllMem : ∀ {α : Type} (p : α → Bool) (ls : List α), ls.all p = true → ∀ x, x ∈ ls → p x = true := by
    intro α p ls; induction ls with
    | nil => intro _ _ hx; exact nomatch hx
    | cons _ _ ih => intro h x hx; have ⟨h1, h2⟩ := hAnd h; cases hx with | head => exact h1 | tail _ ht => exact ih h2 x ht
  have hAnyExists : ∀ {α : Type} (p : α → Bool) (ls : List α), ls.any p = true → ∃ x, x ∈ ls ∧ p x = true := by
    intro α p ls; induction ls with
    | nil => intro h; exact nomatch h
    | cons hd tl ih =>
      intro h; cases hOr h with
      | inl h1 => exact ⟨hd, .head tl, h1⟩
      | inr h2 => have ⟨x, hx, hp⟩ := ih h2; exact ⟨x, .tail hd hx, hp⟩
  have hCastAdd : ∀ (a b : Nat), smc_natCastField (F := F) (a + b) = smc_natCastField a + smc_natCastField b := by
    intro a b; induction b with
    | zero => rw [Nat.add_zero]; change _ = _ + (0 : F); rw [add_zero]
    | succ b0 ih => rw [Nat.add_succ]; change smc_natCastField (a + b0) + 1 = _ + (_ + 1); rw [ih, add_assoc]
  have hCastMul : ∀ (a b : Nat), smc_natCastField (F := F) (a * b) = smc_natCastField a * smc_natCastField b := by
    intro a b; induction b with
    | zero => rw [Nat.mul_zero]; change (0 : F) = _ * 0; rw [mul_zero]
    | succ b0 ih => rw [Nat.mul_succ, hCastAdd, ih]; change _ = _ * (_ + 1); rw [mul_add, mul_one]
  have hCastPos : ∀ (n : Nat), 1 ≤ n → (0 : F) < smc_natCastField n := by
    intro n hn; cases n with
    | zero => exact nomatch hn
    | succ k =>
      clear hn; induction k with
      | zero => change (0 : F) < 0 + 1; rw [zero_add]; exact OrderedField.zero_lt_one
      | succ k0 ih => change (0 : F) < smc_natCastField (k0 + 1) + 1; exact add_pos ih OrderedField.zero_lt_one
  have hCastLe : ∀ {m n : Nat}, m ≤ n → smc_natCastField (F := F) m ≤ smc_natCastField n := by
    intro m n h
    have hSub : ∀ (a d : Nat), smc_natCastField (F := F) a ≤ smc_natCastField (a + d) := by
      intro a d; induction d with
      | zero => rw [Nat.add_zero]; exact le_refl _
      | succ d0 ih =>
        rw [Nat.add_succ]; change _ ≤ smc_natCastField (a + d0) + 1
        have hStep : smc_natCastField (F := F) (a + d0) + 0 ≤ smc_natCastField (a + d0) + 1 :=
          hyst_add_le_add (le_refl _) (le_of_lt OrderedField.zero_lt_one)
        rw [add_zero] at hStep; exact hyst_le_trans ih hStep
    have hEq : m + (n - m) = n := by
      clear hSub; induction m generalizing n with
      | zero => rw [Nat.sub_zero, Nat.zero_add]
      | succ _ ih => cases n with | zero => exact nomatch h | succ _ => rw [Nat.succ_sub_succ, Nat.succ_add]; exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))
    rw [← hEq]; exact hSub m (n - m)
  have hCastLt : ∀ {m n : Nat}, m + 1 ≤ n → smc_natCastField (F := F) m < smc_natCastField n := by
    intro m n h
    have h1 : smc_natCastField (F := F) m < smc_natCastField (m + 1) := by
      change _ < smc_natCastField m + 1
      have h0 := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F)) (smc_natCastField (F := F) m)
      change smc_natCastField m + (0 : F) < smc_natCastField m + 1 at h0; rw [add_zero] at h0; exact h0
    cases (OrderedField.le_def _ _).1 (hCastLe h) with | inl hlt => exact OrderedField.lt_trans h1 hlt | inr heq => exact heq ▸ h1
  have hSkBounds : ∀ r1 tolR1 r2 tolR2 c1 tolC1 c2 tolC2 gbwKhz a0Lo a0Hi a1Lo a1Hi a2Lo a2Hi a3Lo a3Hi a4Lo a4Hi,
      skQuarticPolyBounds r1 tolR1 r2 tolR2 c1 tolC1 c2 tolC2 gbwKhz = some (a0Lo, a0Hi, a1Lo, a1Hi, a2Lo, a2Hi, a3Lo, a3Hi, a4Lo, a4Hi) →
      (1 ≤ a0Lo ∧ a0Lo ≤ a0Hi) ∧ (1 ≤ a1Lo ∧ a1Lo ≤ a1Hi) ∧ (1 ≤ a2Lo ∧ a2Lo ≤ a2Hi) ∧ (1 ≤ a3Lo ∧ a3Lo ≤ a3Hi) ∧ (1 ≤ a4Lo ∧ a4Lo ≤ a4Hi) := by
    have hIfNoneSome : ∀ {α : Type} {c : Bool} {o : Option α} {y : α}, (if c = true then none else o) = some y → o = some y := fun {α c o y} h => by
      cases c with | true => exact nomatch h | false => exact h
    have hIfSome : ∀ {α : Type} {c : Bool} {x y : α}, (if c = true then some x else none) = some y → c = true ∧ x = y := fun {α c x y} h => by
      cases c with | false => exact nomatch h | true => exact ⟨rfl, Option.some.inj h⟩
    intro r1 tolR1 r2 tolR2 c1 tolC1 c2 tolC2 gbwKhz a0Lo a0Hi a1Lo a1Hi a2Lo a2Hi a3Lo a3Hi a4Lo a4Hi hEq
    unfold skQuarticPolyBounds at hEq
    have ⟨hCond, hTup⟩ := hIfSome (hIfNoneSome (hIfNoneSome (hIfNoneSome hEq)))
    have hT0 := congrArg (fun t => t.1) hTup; have hT1 := congrArg (fun t => t.2.1) hTup
    have hT2 := congrArg (fun t => t.2.2.1) hTup; have hT3 := congrArg (fun t => t.2.2.2.1) hTup
    have hT4 := congrArg (fun t => t.2.2.2.2.1) hTup; have hT5 := congrArg (fun t => t.2.2.2.2.2.1) hTup
    have hT6 := congrArg (fun t => t.2.2.2.2.2.2.1) hTup; have hT7 := congrArg (fun t => t.2.2.2.2.2.2.2.1) hTup
    have hT8 := congrArg (fun t => t.2.2.2.2.2.2.2.2.1) hTup; have hT9 := congrArg (fun t => t.2.2.2.2.2.2.2.2.2) hTup
    dsimp only at hT0 hT1 hT2 hT3 hT4 hT5 hT6 hT7 hT8 hT9
    subst hT0 hT1 hT2 hT3 hT4 hT5 hT6 hT7 hT8 hT9
    have ⟨h17, hB8⟩ := hAnd hCond; have ⟨h16, hB7⟩ := hAnd h17; have ⟨h15, hB6⟩ := hAnd h16
    have ⟨h14, hB5⟩ := hAnd h15; have ⟨h13, hB4⟩ := hAnd h14; have ⟨h12, hB3⟩ := hAnd h13
    have ⟨hB1, hB2⟩ := hAnd h12
    exact ⟨⟨by decide, by decide⟩, ⟨hBleToLe _ _ hB1, hBleToLe _ _ hB2⟩, ⟨hBleToLe _ _ hB3, hBleToLe _ _ hB4⟩,
           ⟨hBleToLe _ _ hB5, hBleToLe _ _ hB6⟩, ⟨hBleToLe _ _ hB7, hBleToLe _ _ hB8⟩⟩
  unfold checkBoardProofBasedPhysicsBool at hPhys
  have ⟨hPhys0, _⟩ := hAnd hPhys
  have ⟨hPhys1, _⟩ := hAnd hPhys0
  have ⟨hSchem, _⟩ := hAnd hPhys1
  unfold checkSchemProofBasedPhysicsBool at hSchem
  dsimp only at hSchem
  have ⟨hS1, hQuartOk⟩ := hAnd hSchem
  have ⟨_, hLdoCubicOk⟩ := hAnd hS1
  constructor
  · intro u hu vNomMv iMax rTheta hCat
    have hU := hAllMem _ b.schem.components hLdoCubicOk u hu
    rw [hCat] at hU
    dsimp only at hU
    cases hSpec : u.part.ldoPlantSpec with
    | none => rw [hSpec] at hU; exact nomatch hU
    | some pl =>
      rw [hSpec] at hU; dsimp only at hU
      have hExtract : ∃ tZLo100ns : Nat,
          1 ≤ pl.a0 ∧ 1 ≤ pl.a1 ∧ 1 ≤ pl.a2Base ∧ 1 ≤ pl.a3 ∧
          Nat.ble (110 * pl.a0 * (110 * pl.a3) + 1) (90 * pl.a1 * (90 * (pl.a2Base + pl.kZero * tZLo100ns))) = true := by
        cases hOr hU with
        | inl hDir =>
          have ⟨c, _, hc⟩ := hAnyExists _ b.schem.components hDir
          have ⟨_, hChk⟩ := hAnd hc
          have ⟨hC5, hBle⟩ := hAnd hChk; have ⟨hC4, _⟩ := hAnd hC5; have ⟨hC3, _⟩ := hAnd hC4
          have ⟨hC2, hA3⟩ := hAnd hC3; have ⟨hC1, hA2⟩ := hAnd hC2; have ⟨hA0, hA1⟩ := hAnd hC1
          let vOutMax := (vNomMv * (1000 + u.part.tolPermille) + 999) / 1000
          let rMinMohm := (capacitorEsrMohm c.part * (1000 - 0)) / 1000
          let cMinNf := ((effectiveCapacitancePf c.part vOutMax * (1000 - c.part.tolPermille)) / 1000) / 1000
          exact ⟨(rMinMohm * cMinNf) / 100000,
                 hBleToLe _ _ hA0, hBleToLe _ _ hA1, hBleToLe _ _ hA2, hBleToLe _ _ hA3, hBle⟩
        | inr hDamp =>
          have ⟨r, _, hr⟩ := hAnyExists _ b.schem.components hDamp
          cases hrCat : r.part.category with
          | resistor rMohm =>
            rw [hrCat] at hr; dsimp only at hr
            cases hMid : (if pbPinNetOrZero r 1 == pbPinNetOrZero u 2 && pbPinNetOrZero r 2 != 0 && pbPinNetOrZero r 2 != pbPinNetOrZero u 2 then some (pbPinNetOrZero r 2)
                          else if pbPinNetOrZero r 2 == pbPinNetOrZero u 2 && pbPinNetOrZero r 1 != 0 && pbPinNetOrZero r 1 != pbPinNetOrZero u 2 then some (pbPinNetOrZero r 1)
                          else none) with
            | none => rw [hMid] at hr; exact nomatch hr
            | some midNid =>
              rw [hMid] at hr; dsimp only at hr
              have ⟨c, _, hc⟩ := hAnyExists _ b.schem.components hr
              have ⟨_, hChk⟩ := hAnd hc
              have ⟨hC5, hBle⟩ := hAnd hChk; have ⟨hC4, _⟩ := hAnd hC5; have ⟨hC3, _⟩ := hAnd hC4
              have ⟨hC2, hA3⟩ := hAnd hC3; have ⟨hC1, hA2⟩ := hAnd hC2; have ⟨hA0, hA1⟩ := hAnd hC1
              let vOutMax := (vNomMv * (1000 + u.part.tolPermille) + 999) / 1000
              let rMinMohm := ((rMohm + capacitorEsrMohm c.part) * (1000 - r.part.tolPermille)) / 1000
              let cMinNf := ((effectiveCapacitancePf c.part vOutMax * (1000 - c.part.tolPermille)) / 1000) / 1000
              exact ⟨(rMinMohm * cMinNf) / 100000,
                     hBleToLe _ _ hA0, hBleToLe _ _ hA1, hBleToLe _ _ hA2, hBleToLe _ _ hA3, hBle⟩
          | _ => rw [hrCat] at hr; exact nomatch hr
      rcases hExtract with ⟨tZLo100ns, ha0P, ha1P, ha2P, ha3P, hBle⟩
      refine ⟨pl, tZLo100ns, rfl, ?_⟩
      dsimp only
      let a0 := pl.a0; let a1 := pl.a1; let a2Lo := pl.a2Base + pl.kZero * tZLo100ns; let a3 := pl.a3
      have h90P : ∀ n : Nat, 1 ≤ n → 1 ≤ 90 * n := fun n hn =>
        Nat.le_trans (by decide : 1 ≤ 90 * 1) (Nat.mul_le_mul_left 90 hn)
      let I0 : PosInterval F := ⟨_, _, hCastPos (90 * a0) (h90P a0 ha0P), hCastLe (Nat.mul_le_mul_right a0 (by decide : 90 ≤ 110))⟩
      let I1 : PosInterval F := ⟨_, _, hCastPos (90 * a1) (h90P a1 ha1P), hCastLe (Nat.mul_le_mul_right a1 (by decide : 90 ≤ 110))⟩
      let I2 : PosInterval F := ⟨_, _, hCastPos (90 * a2Lo) (h90P a2Lo (Nat.le_trans ha2P (Nat.le_add_right pl.a2Base _))),
                                  hCastLe (Nat.mul_le_mul_right a2Lo (by decide : 90 ≤ 110))⟩
      let I3 : PosInterval F := ⟨_, _, hCastPos (90 * a3) (h90P a3 ha3P), hCastLe (Nat.mul_le_mul_right a3 (by decide : 90 ≤ 110))⟩
      refine ⟨I0, I1, I2, I3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      have hCornerLt : _root_.AxiomaticCircuits.smc_natCastField (F := F) (110 * a0) *
          _root_.AxiomaticCircuits.smc_natCastField (F := F) (110 * a3) <
          _root_.AxiomaticCircuits.smc_natCastField (F := F) (90 * a1) *
          _root_.AxiomaticCircuits.smc_natCastField (F := F) (90 * a2Lo) := by
        rw [← hCastMul, ← hCastMul]
        exact hCastLt (hBleToLe _ _ hBle)
      have hCornerPos : (0 : F) < routhHurwitzCubicDet I0.hi I1.lo I2.lo I3.hi := by
        unfold routhHurwitzCubicDet
        dsimp only [I0, I1, I2, I3]
        have h := OrderedField.add_lt_add_left hCornerLt
          (-(_root_.AxiomaticCircuits.smc_natCastField (F := F) (110 * a0) *
             _root_.AxiomaticCircuits.smc_natCastField (F := F) (110 * a3)))
        rw [neg_add_cancel, add_comm (-_), ← sub_eq_add_neg] at h
        exact h
      exact (routhHurwitz_cubic_1corner_and_quartic_4corner_interval_stability I0 I1 I2 I3 I3).1.2 hCornerPos
  · intro u hu gbwKhz vMax hCat
    have hU := hAllMem _ b.schem.components hQuartOk u hu
    rw [hCat] at hU
    dsimp only at hU
    cases hExt : extractSallenKeyPassives b.schem u with
    | none => rw [hExt] at hU; exact nomatch hU
    | some pTup =>
      rcases pTup with ⟨r1, tolR1, r2, tolR2, c1, tolC1, c2, tolC2⟩
      rw [hExt] at hU; dsimp only at hU
      cases hBnd : skQuarticPolyBounds r1 tolR1 r2 tolR2 c1 tolC1 c2 tolC2 gbwKhz with
      | none => rw [hBnd] at hU; exact nomatch hU
      | some aTup =>
        rcases aTup with ⟨a0Lo, a0Hi, a1Lo, a1Hi, a2Lo, a2Hi, a3Lo, a3Hi, a4Lo, a4Hi⟩
        rw [hBnd] at hU; dsimp only at hU
        have ⟨hBleK3, hBleK2⟩ := hAnd hU
        have ⟨⟨h0P, h0L⟩, ⟨h1P, h1L⟩, ⟨h2P, h2L⟩, ⟨h3P, h3L⟩, ⟨h4P, h4L⟩⟩ :=
          hSkBounds r1 tolR1 r2 tolR2 c1 tolC1 c2 tolC2 gbwKhz
            a0Lo a0Hi a1Lo a1Hi a2Lo a2Hi a3Lo a3Hi a4Lo a4Hi hBnd
        let I0 : PosInterval F := ⟨_, _, hCastPos a0Lo h0P, hCastLe h0L⟩
        let I1 : PosInterval F := ⟨_, _, hCastPos a1Lo h1P, hCastLe h1L⟩
        let I2 : PosInterval F := ⟨_, _, hCastPos a2Lo h2P, hCastLe h2L⟩
        let I3 : PosInterval F := ⟨_, _, hCastPos a3Lo h3P, hCastLe h3L⟩
        let I4 : PosInterval F := ⟨_, _, hCastPos a4Lo h4P, hCastLe h4L⟩
        have hDetPosOfBle : ∀ (c0 c1 c2 c3 c4 : Nat),
            Nat.ble (c0 * c3 * c3 + c1 * c1 * c4 + 1) (c1 * c2 * c3) = true →
            (0 : F) < routhHurwitzQuarticDet
              (_root_.AxiomaticCircuits.smc_natCastField c0)
              (_root_.AxiomaticCircuits.smc_natCastField c1)
              (_root_.AxiomaticCircuits.smc_natCastField c2)
              (_root_.AxiomaticCircuits.smc_natCastField c3)
              (_root_.AxiomaticCircuits.smc_natCastField c4) := by
          intro c0 c1 c2 c3 c4 hB
          have hLt := hCastLt (hBleToLe _ _ hB)
          rw [hCastAdd, hCastMul, hCastMul, hCastMul, hCastMul, hCastMul, hCastMul,
              mul_assoc (_root_.AxiomaticCircuits.smc_natCastField (F := F) c0)] at hLt
          unfold routhHurwitzQuarticDet
          have hSub := OrderedField.add_lt_add_left hLt
            (-(_root_.AxiomaticCircuits.smc_natCastField (F := F) c0 *
               (_root_.AxiomaticCircuits.smc_natCastField c3 * _root_.AxiomaticCircuits.smc_natCastField c3) +
               (_root_.AxiomaticCircuits.smc_natCastField c1 * _root_.AxiomaticCircuits.smc_natCastField c1) *
               _root_.AxiomaticCircuits.smc_natCastField c4))
          rw [neg_add_cancel, _root_.AxiomaticCircuits.shared_631_foc_neg_add,
              add_comm (-_ + -_), ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg] at hSub
          exact hSub
        have hK2 : (0 : F) < routhHurwitzQuarticDet I0.hi I1.lo I2.lo I3.hi I4.hi :=
          hDetPosOfBle a0Hi a1Lo a2Lo a3Hi a4Hi hBleK2
        have hK3 : (0 : F) < routhHurwitzQuarticDet I0.hi I1.hi I2.lo I3.lo I4.hi :=
          hDetPosOfBle a0Hi a1Hi a2Lo a3Lo a4Hi hBleK3
        exact ⟨r1, tolR1, r2, tolR2, c1, tolC1, c2, tolC2,
               a0Lo, a0Hi, a1Lo, a1Hi, a2Lo, a2Hi, a3Lo, a3Hi, a4Lo, a4Hi,
               rfl, hBnd, I0, I1, I2, I3, I4,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               (routhHurwitz_quartic_2corner_kharitonov_iff I0 I1 I2 I3 I4).2 ⟨hK2, hK3⟩⟩

/-- **Exact Continuous Sallen–Key Quartic Enclosure & 2-Kharitonov Closure (`skQuarticPolyBounds_encloses_continuous_sallenKey_poly`)**:
    Over ANY `[OrderedField F]` (`0` axioms), whenever `skQuarticPolyBounds` returns `some (a0Lo..a4Hi)`:
    For EVERY continuous normalized 5D tolerance realization `(u1F, u2F, u12F, gF, g2F)` satisfying exact
    quadratic passive-product bounds `(1 ± tolR/1000)(1 ± tolC/1000)` and op-amp gain-bandwidth bounds
    `[gLo/1000, gHi/1000] × [g2Lo/1000, g2Hi/1000]`, the ACTUAL continuous 4th-order 2-pole op-amp
    Sallen–Key closed-loop polynomial coefficients `(a0F..a4F)` (scaled by `10⁶`) satisfy:
    1. Exact enclosure `cast a_k^Lo ≤ a_k^F ≤ cast a_k^Hi` for `k = 0..3`, and
       `0 < a4F ∧ (cast a4Lo ≤ a4F ∨ a4Lo = 1) ∧ a4F ≤ cast a4Hi`, AND
    2. **Direct Continuous 2-Kharitonov Stability Corollary:** Whenever the two executable integer
       2-Kharitonov checks (`K₂, K₃`) pass, `Δ₂(a0F..a3F) > 0 ∧ Δ₃(a0F..a4F) > 0` across the ENTIRE
       continuous 5D tolerance space (even if `a4Lo` was floor-clamped to `1`)! -/
theorem skQuarticPolyBounds_encloses_continuous_sallenKey_poly
    {F : Type u} [OrderedField F]
    (r1 tolR1 r2 tolR2 c1 tolC1 c2 tolC2 gbwKhz a0Lo a0Hi a1Lo a1Hi a2Lo a2Hi a3Lo a3Hi a4Lo a4Hi : Nat)
    (hBnd : skQuarticPolyBounds r1 tolR1 r2 tolR2 c1 tolC1 c2 tolC2 gbwKhz =
      some (a0Lo, a0Hi, a1Lo, a1Hi, a2Lo, a2Hi, a3Lo, a3Hi, a4Lo, a4Hi))
    (u1F u2F u12F gF g2F : F)
    (hU1Lo : ((1 : F) - smc_natCastField tolR1 / smc_natCastField 1000) * ((1 : F) - smc_natCastField tolC1 / smc_natCastField 1000) ≤ u1F)
    (hU1Hi : u1F ≤ ((1 : F) + smc_natCastField tolR1 / smc_natCastField 1000) * ((1 : F) + smc_natCastField tolC1 / smc_natCastField 1000))
    (hU2Lo : (smc_natCastField (r2 * c2) / smc_natCastField (r1 * c1)) * (((1 : F) - smc_natCastField tolR2 / smc_natCastField 1000) * ((1 : F) - smc_natCastField tolC2 / smc_natCastField 1000)) ≤ u2F)
    (hU2Hi : u2F ≤ (smc_natCastField (r2 * c2) / smc_natCastField (r1 * c1)) * (((1 : F) + smc_natCastField tolR2 / smc_natCastField 1000) * ((1 : F) + smc_natCastField tolC2 / smc_natCastField 1000)))
    (hU12Lo : (smc_natCastField (r1 * c2) / smc_natCastField (r1 * c1)) * (((1 : F) - smc_natCastField tolR1 / smc_natCastField 1000) * ((1 : F) - smc_natCastField tolC2 / smc_natCastField 1000)) ≤ u12F)
    (hU12Hi : u12F ≤ (smc_natCastField (r1 * c2) / smc_natCastField (r1 * c1)) * (((1 : F) + smc_natCastField tolR1 / smc_natCastField 1000) * ((1 : F) + smc_natCastField tolC2 / smc_natCastField 1000)))
    (hG :
      let r1c1 := r1 * c1; let tauTPsLo := 159154943 / gbwKhz; let tauTPsHi := (159155000 + gbwKhz - 1) / gbwKhz
      let gammaLoRaw := (tauTPsLo * 1000000) / r1c1; let gammaHiRaw := (tauTPsHi * 1000000 + r1c1 - 1) / r1c1
      let gLo := let v := (gammaLoRaw * 75) / 100; if Nat.ble 1 v then v else 1
      let gHi := let v := (gammaHiRaw * 125 + 99) / 100; if Nat.ble gLo v then v else gLo
      let g2Lo := let v := gLo / 2; if Nat.ble 1 v then v else 1
      let g2Hi := let v := (gHi + 1) / 2; if Nat.ble g2Lo v then v else g2Lo
      (smc_natCastField (F := F) gLo / smc_natCastField 1000 ≤ gF ∧ gF ≤ smc_natCastField gHi / smc_natCastField 1000) ∧
      (smc_natCastField (F := F) g2Lo / smc_natCastField 1000 ≤ g2F ∧ g2F ≤ smc_natCastField g2Hi / smc_natCastField 1000)) :
    let k1e6 := smc_natCastField (F := F) 1000000
    let a0F := k1e6; let a1F := k1e6 * (u2F + u12F + gF)
    let a2F := k1e6 * (u1F * u2F + gF * (u1F + u2F + u12F) + gF * g2F)
    let a3F := k1e6 * (gF * u1F * u2F + gF * g2F * (u1F + u2F + u12F))
    let a4F := k1e6 * (gF * g2F * u1F * u2F)
    (smc_natCastField a0Lo ≤ a0F ∧ a0F ≤ smc_natCastField a0Hi) ∧
    (smc_natCastField a1Lo ≤ a1F ∧ a1F ≤ smc_natCastField a1Hi) ∧
    (smc_natCastField a2Lo ≤ a2F ∧ a2F ≤ smc_natCastField a2Hi) ∧
    (smc_natCastField a3Lo ≤ a3F ∧ a3F ≤ smc_natCastField a3Hi) ∧
    ((0 : F) < a4F ∧ (smc_natCastField a4Lo ≤ a4F ∨ a4Lo = 1) ∧ a4F ≤ smc_natCastField a4Hi) ∧
    (Nat.ble (a0Hi * a3Lo * a3Lo + a1Hi * a1Hi * a4Hi + 1) (a1Hi * a2Lo * a3Lo) = true →
     Nat.ble (a0Hi * a3Hi * a3Hi + a1Lo * a1Lo * a4Hi + 1) (a1Lo * a2Lo * a3Hi) = true →
     (0 : F) < routhHurwitzCubicDet a0F a1F a2F a3F ∧ (0 : F) < routhHurwitzQuarticDet a0F a1F a2F a3F a4F) := by
  dsimp only
  have hAnd : ∀ {x y : Bool}, (x && y) = true → x = true ∧ y = true := fun {x y} h => by cases x with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hBleToLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
    intro m; induction m with | zero => intro _ _; exact Nat.zero_le _ | succ _ ih => intro n h; cases n with | zero => exact nomatch h | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  have hBleFalseLt : ∀ (m n : Nat), Nat.ble m n = false → n < m := by
    intro m; induction m with | zero => intro n h; cases n <;> exact nomatch h | succ m0 ih => intro n h; cases n with | zero => exact Nat.zero_lt_succ m0 | succ n0 => exact Nat.succ_lt_succ (ih n0 h)
  have hLeOfAddRight : ∀ {a b c : Nat}, a + c ≤ b + c → a ≤ b := by
    intro a b c; induction c with | zero => exact id | succ _ ih => intro h; exact ih (Nat.le_of_succ_le_succ h)
  have hAddSub : ∀ (m n : Nat), m ≤ n → m + (n - m) = n := by
    intro m; induction m with
    | zero => intro n _; rw [Nat.zero_add, Nat.sub_zero]
    | succ m0 ih => intro n hle; cases n with | zero => exact nomatch hle | succ n0 => rw [Nat.succ_sub_succ_eq_sub n0 m0, Nat.succ_add]; exact congrArg Nat.succ (ih n0 (Nat.le_of_succ_le_succ hle))
  have hDivAddMod : ∀ (d : Nat), 0 < d → ∀ (n : Nat), d * (n / d) + n % d = n := by
    intro d hd n
    have hFuel : ∀ (fuel x : Nat), x ≤ fuel → d * (x / d) + x % d = x := by
      intro fuel; induction fuel with
      | zero => intro x hx; have hLt : x < d := Nat.le_trans (Nat.succ_le_succ hx) hd; rw [Nat.div_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)), Nat.mod_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)), Nat.mul_zero, Nat.zero_add]
      | succ f ih =>
        intro x hx; cases Nat.lt_or_ge x d with
        | inl hLt => rw [Nat.div_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)), Nat.mod_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)), Nat.mul_zero, Nat.zero_add]
        | inr hGe =>
          have hSubLe : x - d ≤ f := by
            cases x with | zero => exact nomatch (Nat.le_trans hd hGe) | succ x0 => cases d with | zero => exact nomatch hd | succ d0 => rw [Nat.succ_sub_succ_eq_sub x0 d0]; exact Nat.le_trans (Nat.sub_le x0 d0) (Nat.le_of_succ_le_succ hx)
          rw [Nat.div_eq, if_pos ⟨hd, hGe⟩, Nat.mod_eq, if_pos ⟨hd, hGe⟩, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm d ((x - d) % d), ← Nat.add_assoc, ih (x - d) hSubLe, Nat.add_comm (x - d) d]; exact hAddSub d x hGe
    exact hFuel n n (Nat.le_refl n)
  have hCastAdd : ∀ (a b : Nat), smc_natCastField (F := F) (a + b) = smc_natCastField a + smc_natCastField b := by
    intro a b; induction b with | zero => rw [Nat.add_zero]; change _ = _ + (0 : F); rw [add_zero] | succ b0 ih => rw [Nat.add_succ]; change smc_natCastField (a + b0) + 1 = _ + (_ + 1); rw [ih, add_assoc]
  have hCastMul : ∀ (a b : Nat), smc_natCastField (F := F) (a * b) = smc_natCastField a * smc_natCastField b := by
    intro a b; induction b with | zero => rw [Nat.mul_zero]; change (0 : F) = _ * 0; rw [mul_zero] | succ b0 ih => rw [Nat.mul_succ, hCastAdd, ih]; change _ = _ * (_ + 1); rw [mul_add, mul_one]
  have hCastPos : ∀ (n : Nat), 1 ≤ n → (0 : F) < smc_natCastField n := by
    intro n hn; cases n with | zero => exact nomatch hn | succ k => clear hn; induction k with | zero => change (0 : F) < 0 + 1; rw [zero_add]; exact OrderedField.zero_lt_one | succ k0 ih => change (0 : F) < smc_natCastField (k0 + 1) + 1; exact add_pos ih OrderedField.zero_lt_one
  have hCastLe : ∀ {m n : Nat}, m ≤ n → smc_natCastField (F := F) m ≤ smc_natCastField n := by
    intro m n h
    have hSub : ∀ (a d : Nat), smc_natCastField (F := F) a ≤ smc_natCastField (a + d) := by
      intro a d; induction d with
      | zero => rw [Nat.add_zero]; exact le_refl _
      | succ d0 ih =>
        rw [Nat.add_succ]; change _ ≤ smc_natCastField (a + d0) + 1
        have hStep : smc_natCastField (F := F) (a + d0) + 0 ≤ smc_natCastField (a + d0) + 1 := hyst_add_le_add (le_refl _) (le_of_lt OrderedField.zero_lt_one)
        rw [add_zero] at hStep; exact hyst_le_trans ih hStep
    rw [← hAddSub m n h]; exact hSub m (n - m)
  have hCastLt : ∀ {m n : Nat}, m + 1 ≤ n → smc_natCastField (F := F) m < smc_natCastField n := by
    intro m n h
    have h1 : smc_natCastField (F := F) m < smc_natCastField (m + 1) := by
      change _ < smc_natCastField m + 1; have h0 := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F)) (smc_natCastField (F := F) m)
      change smc_natCastField m + (0 : F) < smc_natCastField m + 1 at h0; rw [add_zero] at h0; exact h0
    cases (OrderedField.le_def _ _).1 (hCastLe h) with | inl hlt => exact OrderedField.lt_trans h1 hlt | inr heq => exact heq ▸ h1
  have hMulLe : ∀ {p q r s : F}, (0 : F) ≤ q → (0 : F) ≤ r → p ≤ q → r ≤ s → p * r ≤ q * s :=
    fun hq hr hpq hrs => hyst_le_trans (ord_mul_le_mul_of_nonneg_right hpq hr) (radSky_mul_le_mul_of_nonneg_left hq hrs)
  have hFloorLe : ∀ (a b : Nat), 1 ≤ b → smc_natCastField (F := F) (a / b) ≤ smc_natCastField a / smc_natCastField b := fun a b hb => by
    have hF : smc_natCastField (F := F) (a / b) * smc_natCastField b ≤ smc_natCastField a := by rw [← hCastMul, Nat.mul_comm]; exact hCastLe (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (hDivAddMod b hb a)))
    have hbPos := hCastPos b hb; have hInv := ord_mul_le_mul_of_nonneg_right hF (le_of_lt (inv_pos hbPos))
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hbPos), mul_one, ← div_eq_mul_inv] at hInv; exact hInv
  have hCeilGe : ∀ (a b : Nat), 1 ≤ b → smc_natCastField (F := F) a / smc_natCastField b ≤ smc_natCastField ((a + b - 1) / b) := fun a b hb => by
    have hNat : a ≤ b * ((a + b - 1) / b) := by
      cases b with
      | zero => exact nomatch hb
      | succ b0 =>
        have hEq := hDivAddMod (b0 + 1) hb (a + (b0 + 1) - 1); have hRem : (a + (b0 + 1) - 1) % (b0 + 1) + 1 ≤ b0 + 1 := Nat.mod_lt _ hb
        have h1 : (b0 + 1) * ((a + (b0 + 1) - 1) / (b0 + 1)) + ((a + (b0 + 1) - 1) % (b0 + 1) + 1) = a + (b0 + 1) := by rw [← Nat.add_assoc, hEq]; change a + b0 + 1 = a + (b0 + 1); rw [Nat.add_assoc]
        exact hLeOfAddRight (Nat.le_trans (Nat.le_of_eq h1.symm) (Nat.add_le_add_left hRem _))
    have hF : smc_natCastField (F := F) a ≤ smc_natCastField ((a + b - 1) / b) * smc_natCastField b := by rw [← hCastMul, Nat.mul_comm]; exact hCastLe hNat
    have hbPos := hCastPos b hb; have hInv := ord_mul_le_mul_of_nonneg_right hF (le_of_lt (inv_pos hbPos))
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hbPos), mul_one, ← div_eq_mul_inv] at hInv; exact hInv
  have hIfNoneSome : ∀ {α : Type} {c : Bool} {o : Option α} {y : α}, (if c = true then none else o) = some y → c = false ∧ o = some y := fun {α c o y} h => by cases c with | true => exact nomatch h | false => exact ⟨rfl, h⟩
  have hIfSome : ∀ {α : Type} {c : Bool} {x y : α}, (if c = true then some x else none) = some y → c = true ∧ x = y := fun {α c x y} h => by cases c with | false => exact nomatch h | true => exact ⟨rfl, Option.some.inj h⟩
  have hOrFalse : ∀ {x y : Bool}, (x || y) = false → x = false ∧ y = false := fun {x y} h => by cases x with | true => exact nomatch h | false => exact ⟨rfl, h⟩
  have hBeqZeroFalse : ∀ {n : Nat}, (n == 0) = false → 1 ≤ n := fun {n} h => by cases n with | zero => exact nomatch h | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  unfold skQuarticPolyBounds at hBnd
  have ⟨hG1, hBnd1⟩ := hIfNoneSome hBnd; have ⟨hG2, hBnd2⟩ := hIfNoneSome hBnd1; have ⟨hG3, hBnd3⟩ := hIfNoneSome hBnd2; have ⟨hCond, hTup⟩ := hIfSome hBnd3
  have hTauPos : 1 ≤ (r1 * c1) / 1000 := hBeqZeroFalse (hOrFalse hG1).1
  have hR1C1Pos : 1 ≤ r1 * c1 := by cases hZ : r1 * c1 with | zero => rw [hZ] at hTauPos; exact nomatch hTauPos | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have hTolsOk : (Nat.ble tolR1 200 && Nat.ble tolR2 200 && Nat.ble tolC1 200 && Nat.ble tolC2 200) = true := by
    cases hB : (Nat.ble tolR1 200 && Nat.ble tolR2 200 && Nat.ble tolC1 200 && Nat.ble tolC2 200) with | true => rfl | false => rw [hB] at hG2; exact nomatch hG2
  have ⟨hT123, hTolC2B⟩ := hAnd hTolsOk; have ⟨hT12, hTolC1B⟩ := hAnd hT123; have ⟨hTolR1B, hTolR2B⟩ := hAnd hT12
  have hTolR1 : tolR1 ≤ 200 := hBleToLe _ _ hTolR1B; have hTolR2 : tolR2 ≤ 200 := hBleToLe _ _ hTolR2B
  have hTolC1 : tolC1 ≤ 200 := hBleToLe _ _ hTolC1B; have hTolC2 : tolC2 ≤ 200 := hBleToLe _ _ hTolC2B
  have hU2NomPos : 1 ≤ (r2 * c2 * 1000) / (r1 * c1) := hBeqZeroFalse (hOrFalse hG3).1; have hU12NomPos : 1 ≤ (r1 * c2 * 1000) / (r1 * c1) := hBeqZeroFalse (hOrFalse hG3).2
  have hT0 := congrArg (fun t => t.1) hTup; have hT1 := congrArg (fun t => t.2.1) hTup; have hT2 := congrArg (fun t => t.2.2.1) hTup
  have hT3 := congrArg (fun t => t.2.2.2.1) hTup; have hT4 := congrArg (fun t => t.2.2.2.2.1) hTup; have hT5 := congrArg (fun t => t.2.2.2.2.2.1) hTup
  have hT6 := congrArg (fun t => t.2.2.2.2.2.2.1) hTup; have hT7 := congrArg (fun t => t.2.2.2.2.2.2.2.1) hTup
  have hT8 := congrArg (fun t => t.2.2.2.2.2.2.2.2.1) hTup; have hT9 := congrArg (fun t => t.2.2.2.2.2.2.2.2.2) hTup
  dsimp only at hT0 hT1 hT2 hT3 hT4 hT5 hT6 hT7 hT8 hT9; subst hT0 hT1 hT2 hT3 hT4 hT5 hT6 hT7 hT8 hT9
  have ⟨hC17, _⟩ := hAnd hCond; have ⟨hC16, _⟩ := hAnd hC17; have ⟨hC15, hA3Le⟩ := hAnd hC16; have ⟨hC14, hA3Pos⟩ := hAnd hC15
  have ⟨hC13, hA2Le⟩ := hAnd hC14; have ⟨hC12, hA2Pos⟩ := hAnd hC13; have ⟨hA1Pos, hA1Le⟩ := hAnd hC12
  clear hBnd hBnd1 hBnd2 hBnd3 hTup hCond hC17 hC16 hC15 hC14 hC13 hC12
  have hK1000Pos : (0 : F) < smc_natCastField 1000 := hCastPos 1000 (by decide); have hK1000Ne : smc_natCastField (F := F) 1000 ≠ 0 := ne_of_gt hK1000Pos
  have hK1e6Eq : smc_natCastField (F := F) 1000000 = smc_natCastField 1000 * smc_natCastField 1000 := by
    rw [(by decide : (1000000 : Nat) = 1000 * 1000), hCastMul]
  have hK1e6Pos : (0 : F) < smc_natCastField 1000000 := hCastPos 1000000 (by decide); have hK1e6Ne : smc_natCastField (F := F) 1000000 ≠ 0 := ne_of_gt hK1e6Pos
  have hInvK1e6 : inv (smc_natCastField (F := F) 1000000) = inv (smc_natCastField 1000) * inv (smc_natCastField 1000) := by
    have hP : smc_natCastField (F := F) 1000000 * (inv (smc_natCastField 1000) * inv (smc_natCastField 1000)) = 1 := by
      rw [hK1e6Eq, mul_assoc (smc_natCastField 1000), ← mul_assoc (smc_natCastField 1000) (inv _), mul_inv_cancel hK1000Ne, one_mul, mul_inv_cancel hK1000Ne]
    calc inv (smc_natCastField (F := F) 1000000) = inv (smc_natCastField 1000000) * (smc_natCastField 1000000 * (inv (smc_natCastField 1000) * inv (smc_natCastField 1000))) := by rw [hP, mul_one]
      _ = (inv (smc_natCastField 1000000) * smc_natCastField 1000000) * (inv (smc_natCastField 1000) * inv (smc_natCastField 1000)) := (mul_assoc _ _ _).symm
      _ = inv (smc_natCastField 1000) * inv (smc_natCastField 1000) := by rw [inv_mul_cancel hK1e6Ne, one_mul]
  have hSubTol : ∀ t : Nat, t ≤ 200 → (1 : F) - smc_natCastField t / smc_natCastField 1000 = smc_natCastField (1000 - t) / smc_natCastField 1000 := fun t ht => by
    have hSum : smc_natCastField (F := F) (1000 - t) + smc_natCastField t = smc_natCastField 1000 := by rw [← hCastAdd, Nat.add_comm, hAddSub t 1000 (Nat.le_trans ht (by decide))]
    have hDiv : (smc_natCastField (F := F) (1000 - t) + smc_natCastField t) / smc_natCastField 1000 = (1 : F) := by rw [hSum, div_eq_mul_inv, mul_inv_cancel hK1000Ne]
    rw [div_eq_mul_inv, NonOrderedField.right_distrib, ← div_eq_mul_inv, ← div_eq_mul_inv] at hDiv
    rw [← hDiv, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
  have hAddTol : ∀ t : Nat, (1 : F) + smc_natCastField t / smc_natCastField 1000 = smc_natCastField (1000 + t) / smc_natCastField 1000 := fun t => by
    have h1 : smc_natCastField (F := F) (1000 + t) / smc_natCastField 1000 = (smc_natCastField 1000 + smc_natCastField t) * inv (smc_natCastField 1000) := by rw [hCastAdd, div_eq_mul_inv]
    rw [h1, NonOrderedField.right_distrib, mul_inv_cancel hK1000Ne, ← div_eq_mul_inv]
  have hMulDiv1000 : ∀ a b : F, (a / smc_natCastField 1000) * (b / smc_natCastField 1000) = (a * b) / smc_natCastField 1000000 := fun a b => by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hInvK1e6, mul_assoc a, ← mul_assoc (inv (smc_natCastField 1000)), mul_comm (inv (smc_natCastField 1000)) b, mul_assoc b, ← mul_assoc a]
  have hQuadLo : ∀ t1 t2 : Nat, t1 ≤ 200 → t2 ≤ 200 → ((1 : F) - smc_natCastField t1 / smc_natCastField 1000) * ((1 : F) - smc_natCastField t2 / smc_natCastField 1000) = smc_natCastField ((1000 - t1) * (1000 - t2)) / smc_natCastField 1000000 :=
    fun t1 t2 h1 h2 => by rw [hSubTol t1 h1, hSubTol t2 h2, hMulDiv1000, ← hCastMul]
  have hQuadHi : ∀ t1 t2 : Nat, ((1 : F) + smc_natCastField t1 / smc_natCastField 1000) * ((1 : F) + smc_natCastField t2 / smc_natCastField 1000) = smc_natCastField ((1000 + t1) * (1000 + t2)) / smc_natCastField 1000000 :=
    fun t1 t2 => by rw [hAddTol t1, hAddTol t2, hMulDiv1000, ← hCastMul]
  have hScaledBounds : ∀ (uF uNom : F) (nomLo nomHi fLo fHi : Nat), 1 ≤ nomLo → 1 ≤ fLo →
      smc_natCastField nomLo / smc_natCastField 1000 ≤ uNom → uNom ≤ smc_natCastField nomHi / smc_natCastField 1000 →
      uNom * (smc_natCastField fLo / smc_natCastField 1000000) ≤ uF → uF ≤ uNom * (smc_natCastField fHi / smc_natCastField 1000000) →
      (0 : F) < uF * smc_natCastField 1000 ∧ smc_natCastField ((nomLo * fLo) / 1000000) ≤ uF * smc_natCastField 1000 ∧
      uF * smc_natCastField 1000 ≤ smc_natCastField ((nomHi * fHi + 999999) / 1000000) := by
    intro uF uNom nomLo nomHi fLo fHi hNomP hFP hNLo hNHi hFLo hFHi
    have hNomPos : (0 : F) < uNom := by
      have h0 : (0 : F) < smc_natCastField nomLo / smc_natCastField 1000 := by rw [div_eq_mul_inv]; exact OrderedField.mul_pos (hCastPos nomLo hNomP) (inv_pos hK1000Pos)
      cases (OrderedField.le_def _ _).1 hNLo with | inl hlt => exact OrderedField.lt_trans h0 hlt | inr heq => exact heq ▸ h0
    have hFLoPos : (0 : F) < smc_natCastField fLo / smc_natCastField 1000000 := by rw [div_eq_mul_inv]; exact OrderedField.mul_pos (hCastPos fLo hFP) (inv_pos hK1e6Pos)
    have huFPos : (0 : F) < uF := by cases (OrderedField.le_def _ _).1 hFLo with | inl hlt => exact OrderedField.lt_trans (OrderedField.mul_pos hNomPos hFLoPos) hlt | inr heq => exact heq ▸ OrderedField.mul_pos hNomPos hFLoPos
    have hNLoMul : smc_natCastField nomLo ≤ uNom * smc_natCastField 1000 := by have h := ord_mul_le_mul_of_nonneg_right hNLo (le_of_lt hK1000Pos); rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hK1000Ne, mul_one] at h; exact h
    have hNHiMul : uNom * smc_natCastField 1000 ≤ smc_natCastField nomHi := by have h := ord_mul_le_mul_of_nonneg_right hNHi (le_of_lt hK1000Pos); rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hK1000Ne, mul_one] at h; exact h
    have hLo1 : smc_natCastField ((nomLo * fLo) / 1000000) ≤ (uNom * smc_natCastField 1000) * (smc_natCastField fLo / smc_natCastField 1000000) := by
      have h1 := hFloorLe (nomLo * fLo) 1000000 (by decide); rw [hCastMul, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv] at h1
      exact hyst_le_trans h1 (ord_mul_le_mul_of_nonneg_right hNLoMul (le_of_lt hFLoPos))
    have hLo2 : (uNom * smc_natCastField 1000) * (smc_natCastField fLo / smc_natCastField 1000000) ≤ uF * smc_natCastField 1000 := by
      have h := ord_mul_le_mul_of_nonneg_right hFLo (le_of_lt hK1000Pos); rw [mul_assoc uNom, mul_comm (smc_natCastField fLo / smc_natCastField 1000000), ← mul_assoc uNom] at h; exact h
    have hHi1 : uF * smc_natCastField 1000 ≤ (uNom * smc_natCastField 1000) * (smc_natCastField fHi / smc_natCastField 1000000) := by
      have h := ord_mul_le_mul_of_nonneg_right hFHi (le_of_lt hK1000Pos); rw [mul_assoc uNom, mul_comm (smc_natCastField fHi / smc_natCastField 1000000), ← mul_assoc uNom] at h; exact h
    have hHi2 : (uNom * smc_natCastField 1000) * (smc_natCastField fHi / smc_natCastField 1000000) ≤ smc_natCastField ((nomHi * fHi + 999999) / 1000000) := by
      have hFHiNn : (0 : F) ≤ smc_natCastField fHi / smc_natCastField 1000000 := by rw [div_eq_mul_inv]; exact mul_nonneg (hCastLe (Nat.zero_le fHi)) (le_of_lt (inv_pos hK1e6Pos))
      have h2 := hCeilGe (nomHi * fHi) 1000000 (by decide); rw [hCastMul, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv] at h2
      exact hyst_le_trans (ord_mul_le_mul_of_nonneg_right hNHiMul hFHiNn) h2
    exact ⟨OrderedField.mul_pos huFPos hK1000Pos, hyst_le_trans hLo1 hLo2, hyst_le_trans hHi1 hHi2⟩
  have hRatBounds : ∀ (num : Nat),
      smc_natCastField (F := F) ((num * 1000) / (r1 * c1)) / smc_natCastField 1000 ≤ smc_natCastField num / smc_natCastField (r1 * c1) ∧
      smc_natCastField (F := F) num / smc_natCastField (r1 * c1) ≤ smc_natCastField ((num * 1000 + r1 * c1 - 1) / (r1 * c1)) / smc_natCastField 1000 := fun num => by
    have hInvNn := le_of_lt (inv_pos hK1000Pos)
    have hLo := ord_mul_le_mul_of_nonneg_right (hFloorLe (num * 1000) (r1 * c1) hR1C1Pos) hInvNn
    have hHi := ord_mul_le_mul_of_nonneg_right (hCeilGe (num * 1000) (r1 * c1) hR1C1Pos) hInvNn
    have hSimp : (smc_natCastField (F := F) (num * 1000) / smc_natCastField (r1 * c1)) * inv (smc_natCastField 1000) = smc_natCastField num / smc_natCastField (r1 * c1) := by
      let a := smc_natCastField (F := F) num; let d := smc_natCastField (F := F) (r1 * c1); let k := smc_natCastField (F := F) 1000
      calc (smc_natCastField (num * 1000) / d) * inv k = ((a * k) * inv d) * inv k := by rw [hCastMul, div_eq_mul_inv]
        _ = (a * inv d) * (k * inv k) := by rw [mul_assoc a k (inv d), mul_comm k (inv d), ← mul_assoc a (inv d) k, mul_assoc (a * inv d) k (inv k)]
        _ = a / d := by rw [mul_inv_cancel hK1000Ne, mul_one, ← div_eq_mul_inv]
    rw [← div_eq_mul_inv, hSimp] at hLo; rw [hSimp, ← div_eq_mul_inv] at hHi; exact ⟨hLo, hHi⟩
  have hTolProdPos : ∀ t1 t2 : Nat, t1 ≤ 200 → t2 ≤ 200 → 1 ≤ (1000 - t1) * (1000 - t2) := fun t1 t2 h1 h2 => by
    have hSubPos : ∀ t : Nat, t ≤ 200 → 1 ≤ 1000 - t := fun t ht => by
      have hA : 1 + t ≤ (1000 - t) + t := by rw [Nat.add_comm (1000 - t) t, hAddSub t 1000 (Nat.le_trans ht (by decide)), Nat.add_comm]; exact Nat.le_trans (Nat.succ_le_succ ht) (by decide)
      exact hLeOfAddRight hA
    exact Nat.mul_pos (hSubPos t1 h1) (hSubPos t2 h2)
  have hU1Eq : smc_natCastField (F := F) 1000 / smc_natCastField 1000 = (1 : F) := by rw [div_eq_mul_inv, mul_inv_cancel hK1000Ne]
  have ⟨hU1Pos, hU1S_Lo, hU1S_Hi⟩ := hScaledBounds u1F (1 : F) 1000 1000 ((1000 - tolR1) * (1000 - tolC1)) ((1000 + tolR1) * (1000 + tolC1)) (by decide) (hTolProdPos tolR1 tolC1 hTolR1 hTolC1) (by rw [hU1Eq]; exact le_refl (1 : F)) (by rw [hU1Eq]; exact le_refl (1 : F)) (by rw [one_mul, ← hQuadLo tolR1 tolC1 hTolR1 hTolC1]; exact hU1Lo) (by rw [one_mul, ← hQuadHi tolR1 tolC1]; exact hU1Hi)
  have ⟨hU2Pos, hU2S_Lo, hU2S_Hi⟩ := hScaledBounds u2F (smc_natCastField (r2 * c2) / smc_natCastField (r1 * c1)) ((r2 * c2 * 1000) / (r1 * c1)) ((r2 * c2 * 1000 + r1 * c1 - 1) / (r1 * c1)) ((1000 - tolR2) * (1000 - tolC2)) ((1000 + tolR2) * (1000 + tolC2)) hU2NomPos (hTolProdPos tolR2 tolC2 hTolR2 hTolC2) (hRatBounds (r2 * c2)).1 (hRatBounds (r2 * c2)).2 (by rw [← hQuadLo tolR2 tolC2 hTolR2 hTolC2]; exact hU2Lo) (by rw [← hQuadHi tolR2 tolC2]; exact hU2Hi)
  have ⟨hU12Pos, hU12S_Lo, hU12S_Hi⟩ := hScaledBounds u12F (smc_natCastField (r1 * c2) / smc_natCastField (r1 * c1)) ((r1 * c2 * 1000) / (r1 * c1)) ((r1 * c2 * 1000 + r1 * c1 - 1) / (r1 * c1)) ((1000 - tolR1) * (1000 - tolC2)) ((1000 + tolR1) * (1000 + tolC2)) hU12NomPos (hTolProdPos tolR1 tolC2 hTolR1 hTolC2) (hRatBounds (r1 * c2)).1 (hRatBounds (r1 * c2)).2 (by rw [← hQuadLo tolR1 tolC2 hTolR1 hTolC2]; exact hU12Lo) (by rw [← hQuadHi tolR1 tolC2]; exact hU12Hi)
  let r1c1 := r1 * c1; let tauTPsLo := 159154943 / gbwKhz; let tauTPsHi := (159155000 + gbwKhz - 1) / gbwKhz
  let gammaLoRaw := (tauTPsLo * 1000000) / r1c1; let gammaHiRaw := (tauTPsHi * 1000000 + r1c1 - 1) / r1c1
  let gLo := let v := (gammaLoRaw * 75) / 100; if Nat.ble 1 v then v else 1
  let gHi := let v := (gammaHiRaw * 125 + 99) / 100; if Nat.ble gLo v then v else gLo
  let g2Lo := let v := gLo / 2; if Nat.ble 1 v then v else 1; let g2Hi := let v := (gHi + 1) / 2; if Nat.ble g2Lo v then v else g2Lo
  have hGLoPos : 1 ≤ gLo := by dsimp only [gLo]; cases hb : Nat.ble 1 ((gammaLoRaw * 75) / 100) with | true => rw [if_pos rfl]; exact hBleToLe _ _ hb | false => rw [if_neg Bool.noConfusion]; exact Nat.le_refl 1
  have hG2LoPos : 1 ≤ g2Lo := by dsimp only [g2Lo]; cases hb : Nat.ble 1 (gLo / 2) with | true => rw [if_pos rfl]; exact hBleToLe _ _ hb | false => rw [if_neg Bool.noConfusion]; exact Nat.le_refl 1
  have hMulK1000 : ∀ {x : F} {lo hi : Nat}, smc_natCastField lo / smc_natCastField 1000 ≤ x ∧ x ≤ smc_natCastField hi / smc_natCastField 1000 → smc_natCastField lo ≤ x * smc_natCastField 1000 ∧ x * smc_natCastField 1000 ≤ smc_natCastField hi := fun ⟨h1, h2⟩ => by
    have h1' := ord_mul_le_mul_of_nonneg_right h1 (le_of_lt hK1000Pos); have h2' := ord_mul_le_mul_of_nonneg_right h2 (le_of_lt hK1000Pos)
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hK1000Ne, mul_one] at h1' h2'; exact ⟨h1', h2'⟩
  have ⟨hGS_Lo, hGS_Hi⟩ := hMulK1000 hG.1; have ⟨hG2S_Lo, hG2S_Hi⟩ := hMulK1000 hG.2
  have hGPos : (0 : F) < gF * smc_natCastField 1000 := match (OrderedField.le_def _ _).1 hGS_Lo with | .inl hlt => OrderedField.lt_trans (hCastPos gLo hGLoPos) hlt | .inr heq => heq ▸ hCastPos gLo hGLoPos
  have hG2Pos : (0 : F) < g2F * smc_natCastField 1000 := match (OrderedField.le_def _ _).1 hG2S_Lo with | .inl hlt => OrderedField.lt_trans (hCastPos g2Lo hG2LoPos) hlt | .inr heq => heq ▸ hCastPos g2Lo hG2LoPos
  let U1 := u1F * smc_natCastField 1000; let U2 := u2F * smc_natCastField 1000; let U12 := u12F * smc_natCastField 1000; let G := gF * smc_natCastField 1000; let G2 := g2F * smc_natCastField 1000
  let u1Lo := (1000 * ((1000 - tolR1) * (1000 - tolC1))) / 1000000; let u1Hi := (1000 * ((1000 + tolR1) * (1000 + tolC1)) + 999999) / 1000000
  let u2Lo := ((r2 * c2 * 1000) / r1c1 * ((1000 - tolR2) * (1000 - tolC2))) / 1000000; let u2Hi := ((r2 * c2 * 1000 + r1c1 - 1) / r1c1 * ((1000 + tolR2) * (1000 + tolC2)) + 999999) / 1000000
  let u12Lo := ((r1 * c2 * 1000) / r1c1 * ((1000 - tolR1) * (1000 - tolC2))) / 1000000; let u12Hi := ((r1 * c2 * 1000 + r1c1 - 1) / r1c1 * ((1000 + tolR1) * (1000 + tolC2)) + 999999) / 1000000
  have hNn : ∀ n : Nat, (0 : F) ≤ smc_natCastField n := fun n => hCastLe (Nat.zero_le n)
  have hU1U2Lo : smc_natCastField (u1Lo * u2Lo) ≤ U1 * U2 := by rw [hCastMul]; exact hMulLe (le_of_lt hU1Pos) (hNn u2Lo) hU1S_Lo hU2S_Lo
  have hU1U2Hi : U1 * U2 ≤ smc_natCastField (u1Hi * u2Hi) := by rw [hCastMul]; exact hMulLe (hNn u1Hi) (le_of_lt hU2Pos) hU1S_Hi hU2S_Hi
  have hSumLo : smc_natCastField (u1Lo + u2Lo + u12Lo) ≤ U1 + U2 + U12 := by rw [hCastAdd, hCastAdd]; exact hyst_add_le_add (hyst_add_le_add hU1S_Lo hU2S_Lo) hU12S_Lo
  have hSumHi : U1 + U2 + U12 ≤ smc_natCastField (u1Hi + u2Hi + u12Hi) := by rw [hCastAdd, hCastAdd]; exact hyst_add_le_add (hyst_add_le_add hU1S_Hi hU2S_Hi) hU12S_Hi
  have hSumPos : (0 : F) ≤ U1 + U2 + U12 := le_of_lt (add_pos (add_pos hU1Pos hU2Pos) hU12Pos)
  have hGG2Lo : smc_natCastField (gLo * g2Lo) ≤ G * G2 := by rw [hCastMul]; exact hMulLe (le_of_lt hGPos) (hNn g2Lo) hGS_Lo hG2S_Lo
  have hGG2Hi : G * G2 ≤ smc_natCastField (gHi * g2Hi) := by rw [hCastMul]; exact hMulLe (hNn gHi) (le_of_lt hG2Pos) hGS_Hi hG2S_Hi
  have hGG2Pos : (0 : F) < G * G2 := OrderedField.mul_pos hGPos hG2Pos
  have hProd2 : ∀ x y : F, smc_natCastField 1000000 * (x * y) = (x * smc_natCastField 1000) * (y * smc_natCastField 1000) := fun x y => by
    let k := smc_natCastField (F := F) 1000
    calc smc_natCastField 1000000 * (x * y) = (k * k) * (x * y) := by rw [hK1e6Eq]
      _ = k * ((x * y) * k) := by rw [mul_assoc k k (x * y), mul_comm k (x * y)]
      _ = x * (k * (y * k)) := by rw [mul_comm k ((x * y) * k), mul_assoc x y k, mul_assoc x (y * k) k, mul_comm (y * k) k]
      _ = (x * k) * (y * k) := (mul_assoc x k (y * k)).symm
  have hProd3 : ∀ x y z : F, smc_natCastField 1000000 * (x * y * z) = ((x * smc_natCastField 1000) * (y * smc_natCastField 1000) * (z * smc_natCastField 1000)) / smc_natCastField 1000 := fun x y z => by
    let k := smc_natCastField (F := F) 1000
    calc smc_natCastField 1000000 * (x * y * z) = ((x * k) * y) * (z * k) := by rw [hProd2 (x * y) z, mul_assoc x y k, mul_comm y k, ← mul_assoc x k y]
      _ = (((x * k) * (y * k)) * inv k) * (z * k) := by rw [mul_assoc (x * k) (y * k) (inv k), mul_assoc y k (inv k), mul_inv_cancel hK1000Ne, mul_one]
      _ = ((x * k) * (y * k) * (z * k)) / k := by rw [mul_assoc, mul_comm (inv k), ← mul_assoc, ← div_eq_mul_inv]
  have hProd4 : ∀ w x y z : F, smc_natCastField 1000000 * (w * x * y * z) = ((w * smc_natCastField 1000) * (x * smc_natCastField 1000) * (y * smc_natCastField 1000) * (z * smc_natCastField 1000)) / smc_natCastField 1000000 := fun w x y z => by
    let k := smc_natCastField (F := F) 1000; let m := smc_natCastField (F := F) 1000000
    calc m * (w * x * y * z) = (m * (w * x)) * (y * z) := by rw [mul_assoc (w * x) y z, ← mul_assoc]
      _ = ((m * (w * x)) * (m * (y * z))) / m := by rw [div_eq_mul_inv, mul_assoc (m * (w * x)), mul_comm m (y * z), mul_assoc (y * z) m (inv m), mul_inv_cancel hK1e6Ne, mul_one]
      _ = ((w * k) * (x * k) * (y * k) * (z * k)) / m := by rw [hProd2 w x, hProd2 y z, ← mul_assoc ((w * k) * (x * k))]
  have hA0 : smc_natCastField (F := F) 1000000 ≤ smc_natCastField 1000000 ∧ smc_natCastField (F := F) 1000000 ≤ smc_natCastField 1000000 := ⟨le_refl _, le_refl _⟩
  have hA1 : smc_natCastField ((u2Lo + u12Lo + gLo) * 1000) ≤ smc_natCastField 1000000 * (u2F + u12F + gF) ∧ smc_natCastField 1000000 * (u2F + u12F + gF) ≤ smc_natCastField ((u2Hi + u12Hi + gHi) * 1000) := by
    have hA1Eq : smc_natCastField 1000000 * (u2F + u12F + gF) = (U2 + U12 + G) * smc_natCastField 1000 := by
      let k := smc_natCastField (F := F) 1000
      calc smc_natCastField 1000000 * (u2F + u12F + gF) = ((u2F + u12F + gF) * k) * k := by rw [hK1e6Eq, mul_comm, ← mul_assoc]
        _ = (U2 + U12 + G) * k := by rw [NonOrderedField.right_distrib (u2F + u12F) gF k, NonOrderedField.right_distrib u2F u12F k]
    rw [hA1Eq]
    exact ⟨by rw [hCastMul, hCastAdd, hCastAdd]; exact ord_mul_le_mul_of_nonneg_right (hyst_add_le_add (hyst_add_le_add hU2S_Lo hU12S_Lo) hGS_Lo) (le_of_lt hK1000Pos),
           by rw [hCastMul, hCastAdd, hCastAdd]; exact ord_mul_le_mul_of_nonneg_right (hyst_add_le_add (hyst_add_le_add hU2S_Hi hU12S_Hi) hGS_Hi) (le_of_lt hK1000Pos)⟩
  have hA2 : smc_natCastField (u1Lo * u2Lo + gLo * (u1Lo + u2Lo + u12Lo) + gLo * g2Lo) ≤ smc_natCastField 1000000 * (u1F * u2F + gF * (u1F + u2F + u12F) + gF * g2F) ∧
      smc_natCastField 1000000 * (u1F * u2F + gF * (u1F + u2F + u12F) + gF * g2F) ≤ smc_natCastField (u1Hi * u2Hi + gHi * (u1Hi + u2Hi + u12Hi) + gHi * g2Hi) := by
    have hA2Eq : smc_natCastField 1000000 * (u1F * u2F + gF * (u1F + u2F + u12F) + gF * g2F) = U1 * U2 + G * (U1 + U2 + U12) + G * G2 := by
      rw [mul_add, mul_add, hProd2 u1F u2F, hProd2 gF (u1F + u2F + u12F), hProd2 gF g2F, NonOrderedField.right_distrib, NonOrderedField.right_distrib]
    rw [hA2Eq]
    exact ⟨by rw [hCastAdd, hCastAdd, hCastMul gLo (u1Lo + u2Lo + u12Lo)]; exact hyst_add_le_add (hyst_add_le_add hU1U2Lo (hMulLe (le_of_lt hGPos) (hNn _) hGS_Lo hSumLo)) hGG2Lo,
           by rw [hCastAdd, hCastAdd, hCastMul gHi (u1Hi + u2Hi + u12Hi)]; exact hyst_add_le_add (hyst_add_le_add hU1U2Hi (hMulLe (hNn gHi) hSumPos hGS_Hi hSumHi)) hGG2Hi⟩
  have hA3 : smc_natCastField ((gLo * u1Lo * u2Lo + gLo * g2Lo * (u1Lo + u2Lo + u12Lo)) / 1000) ≤ smc_natCastField 1000000 * (gF * u1F * u2F + gF * g2F * (u1F + u2F + u12F)) ∧
      smc_natCastField 1000000 * (gF * u1F * u2F + gF * g2F * (u1F + u2F + u12F)) ≤ smc_natCastField ((gHi * u1Hi * u2Hi + gHi * g2Hi * (u1Hi + u2Hi + u12Hi) + 999) / 1000) := by
    have hA3Eq : smc_natCastField 1000000 * (gF * u1F * u2F + gF * g2F * (u1F + u2F + u12F)) = (G * U1 * U2 + G * G2 * (U1 + U2 + U12)) / smc_natCastField 1000 := by
      rw [mul_add, hProd3 gF u1F u2F, hProd3 gF g2F (u1F + u2F + u12F), NonOrderedField.right_distrib, NonOrderedField.right_distrib, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← NonOrderedField.right_distrib]
    rw [hA3Eq]; have hInvNn := le_of_lt (inv_pos hK1000Pos)
    have hN3Lo : smc_natCastField (gLo * u1Lo * u2Lo + gLo * g2Lo * (u1Lo + u2Lo + u12Lo)) ≤ G * U1 * U2 + G * G2 * (U1 + U2 + U12) := by
      have hL1 : smc_natCastField (F := F) (gLo * u1Lo * u2Lo) = smc_natCastField gLo * smc_natCastField (u1Lo * u2Lo) := by rw [hCastMul, hCastMul, mul_assoc, ← hCastMul u1Lo u2Lo]
      rw [hCastAdd, hL1, hCastMul (gLo * g2Lo) _, mul_assoc G U1 U2]
      exact hyst_add_le_add (hMulLe (le_of_lt hGPos) (hNn _) hGS_Lo hU1U2Lo) (hMulLe (le_of_lt hGG2Pos) (hNn _) hGG2Lo hSumLo)
    have hN3Hi : G * U1 * U2 + G * G2 * (U1 + U2 + U12) ≤ smc_natCastField (gHi * u1Hi * u2Hi + gHi * g2Hi * (u1Hi + u2Hi + u12Hi)) := by
      have hR1 : smc_natCastField (F := F) (gHi * u1Hi * u2Hi) = smc_natCastField gHi * smc_natCastField (u1Hi * u2Hi) := by rw [hCastMul, hCastMul, mul_assoc, ← hCastMul u1Hi u2Hi]
      rw [hCastAdd, hR1, hCastMul (gHi * g2Hi) _, mul_assoc G U1 U2]
      exact hyst_add_le_add (hMulLe (hNn gHi) (le_of_lt (OrderedField.mul_pos hU1Pos hU2Pos)) hGS_Hi hU1U2Hi) (hMulLe (hNn (gHi * g2Hi)) hSumPos hGG2Hi hSumHi)
    exact ⟨hyst_le_trans (hFloorLe _ 1000 (by decide)) (by rw [div_eq_mul_inv, div_eq_mul_inv]; exact ord_mul_le_mul_of_nonneg_right hN3Lo hInvNn),
           hyst_le_trans (by rw [div_eq_mul_inv, div_eq_mul_inv]; exact ord_mul_le_mul_of_nonneg_right hN3Hi hInvNn) (hCeilGe _ 1000 (by decide))⟩
  let a4LoVal := if Nat.ble 1 ((gLo * g2Lo * u1Lo * u2Lo) / 1000000) = true then (gLo * g2Lo * u1Lo * u2Lo) / 1000000 else 1
  let a4HiVal := if Nat.ble a4LoVal ((gHi * g2Hi * u1Hi * u2Hi + 999999) / 1000000) = true then (gHi * g2Hi * u1Hi * u2Hi + 999999) / 1000000 else a4LoVal
  have hA4 : (0 : F) < smc_natCastField 1000000 * (gF * g2F * u1F * u2F) ∧ (smc_natCastField a4LoVal ≤ smc_natCastField 1000000 * (gF * g2F * u1F * u2F) ∨ a4LoVal = 1) ∧
      smc_natCastField 1000000 * (gF * g2F * u1F * u2F) ≤ smc_natCastField a4HiVal := by
    rw [hProd4 gF g2F u1F u2F]; have hInvNn := le_of_lt (inv_pos hK1e6Pos)
    have hN4Pos : (0 : F) < (G * G2 * U1 * U2) / smc_natCastField 1000000 := by rw [div_eq_mul_inv]; exact OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hGG2Pos hU1Pos) hU2Pos) (inv_pos hK1e6Pos)
    have hN4Lo : smc_natCastField (gLo * g2Lo * u1Lo * u2Lo) ≤ G * G2 * U1 * U2 := by
      rw [hCastMul, hCastMul (gLo * g2Lo) u1Lo, mul_assoc (smc_natCastField (gLo * g2Lo)), ← hCastMul u1Lo u2Lo, mul_assoc (G * G2) U1 U2]
      exact hMulLe (le_of_lt hGG2Pos) (hNn _) hGG2Lo hU1U2Lo
    have hN4Hi : G * G2 * U1 * U2 ≤ smc_natCastField (gHi * g2Hi * u1Hi * u2Hi) := by
      rw [hCastMul, hCastMul (gHi * g2Hi) u1Hi, mul_assoc (smc_natCastField (gHi * g2Hi)), ← hCastMul u1Hi u2Hi, mul_assoc (G * G2) U1 U2]
      exact hMulLe (hNn (gHi * g2Hi)) (le_of_lt (OrderedField.mul_pos hU1Pos hU2Pos)) hGG2Hi hU1U2Hi
    have hRawLo : smc_natCastField ((gLo * g2Lo * u1Lo * u2Lo) / 1000000) ≤ (G * G2 * U1 * U2) / smc_natCastField 1000000 :=
      hyst_le_trans (hFloorLe _ 1000000 (by decide)) (by rw [div_eq_mul_inv, div_eq_mul_inv]; exact ord_mul_le_mul_of_nonneg_right hN4Lo hInvNn)
    have hRawHi : (G * G2 * U1 * U2) / smc_natCastField 1000000 ≤ smc_natCastField ((gHi * g2Hi * u1Hi * u2Hi + 999999) / 1000000) :=
      hyst_le_trans (by rw [div_eq_mul_inv, div_eq_mul_inv]; exact ord_mul_le_mul_of_nonneg_right hN4Hi hInvNn) (hCeilGe _ 1000000 (by decide))
    refine ⟨hN4Pos, ?_, ?_⟩
    · dsimp only [a4LoVal]; cases hb : Nat.ble 1 ((gLo * g2Lo * u1Lo * u2Lo) / 1000000) with | true => rw [if_pos rfl]; exact .inl hRawLo | false => rw [if_neg Bool.noConfusion]; exact .inr rfl
    · have hMaxGe : (gHi * g2Hi * u1Hi * u2Hi + 999999) / 1000000 ≤ a4HiVal := by
        dsimp only [a4HiVal]; cases hb : Nat.ble a4LoVal ((gHi * g2Hi * u1Hi * u2Hi + 999999) / 1000000) with | true => rw [if_pos rfl]; exact Nat.le_refl _ | false => rw [if_neg Bool.noConfusion]; exact Nat.le_of_lt (hBleFalseLt _ _ hb)
      exact hyst_le_trans hRawHi (hCastLe hMaxGe)
  refine ⟨hA0, hA1, hA2, hA3, hA4, fun hBleK3 hBleK2 => ?_⟩
  let I0 : PosInterval F := ⟨_, _, hK1e6Pos, le_refl _⟩; let I1 : PosInterval F := ⟨_, _, hCastPos _ (hBleToLe _ _ hA1Pos), hCastLe (hBleToLe _ _ hA1Le)⟩
  let I2 : PosInterval F := ⟨_, _, hCastPos _ (hBleToLe _ _ hA2Pos), hCastLe (hBleToLe _ _ hA2Le)⟩; let I3 : PosInterval F := ⟨_, _, hCastPos _ (hBleToLe _ _ hA3Pos), hCastLe (hBleToLe _ _ hA3Le)⟩
  let I4' : PosInterval F := ⟨_, _, hA4.1, hA4.2.2⟩
  have hDetPosOfBle : ∀ (c0 c1 c2 c3 c4 : Nat), Nat.ble (c0 * c3 * c3 + c1 * c1 * c4 + 1) (c1 * c2 * c3) = true →
      (0 : F) < routhHurwitzQuarticDet (smc_natCastField c0) (smc_natCastField c1) (smc_natCastField c2) (smc_natCastField c3) (smc_natCastField c4) := fun c0 c1 c2 c3 c4 hB => by
    have hLt := hCastLt (hBleToLe _ _ hB)
    rw [hCastAdd, hCastMul, hCastMul, hCastMul, hCastMul, hCastMul, hCastMul, mul_assoc (smc_natCastField (F := F) c0)] at hLt
    unfold routhHurwitzQuarticDet
    have hSub := OrderedField.add_lt_add_left hLt (-(smc_natCastField (F := F) c0 * (smc_natCastField c3 * smc_natCastField c3) + (smc_natCastField c1 * smc_natCastField c1) * smc_natCastField c4))
    rw [neg_add_cancel, shared_631_foc_neg_add, add_comm (-_ + -_), ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg] at hSub; exact hSub
  exact (routhHurwitz_quartic_2corner_kharitonov_iff I0 I1 I2 I3 I4').2 ⟨hDetPosOfBle _ _ _ _ _ hBleK2, hDetPosOfBle _ _ _ _ _ hBleK3⟩ _ _ _ _ _ hA0 hA1 hA2 hA3 ⟨le_refl _, hA4.2.2⟩

/-- **End-to-End Unnormalized Physical `s`-Plane Sallen–Key 2-Kharitonov Bridge (`0` axioms)**:
    Composes `skQuarticPolyBounds_encloses_continuous_sallenKey_poly` with the non-thin
    `PosScalingGroupoidUCat F` action (`hurwitzScalingGroupoid_nonThin_action_and_2kharitonov_invariance`
    from `TurnkeyPcbaNonThinCategoricalTheory`): for ANY positive time/amplitude rescaling
    `g : PosScaleHom F` (specifically undoing `10⁶` fixed-point scaling via `α = 10⁻⁶` and
    restoring physical unnormalized seconds via `β = τ_ref = R₁·C₁`), passing the two integer
    2-Kharitonov inequalities certifies strict Routh–Hurwitz stability (`Δ₂ > 0 ∧ Δ₃ > 0`) of the
    **actual unnormalized physical `s`-plane 4th-order 2-pole op-amp characteristic polynomial**! -/
theorem skQuarticPolyBounds_certifies_unnormalized_sPlane_stability
    {F : Type u} [OrderedField F] (g : PosScaleHom F)
    (r1 tolR1 r2 tolR2 c1 tolC1 c2 tolC2 gbwKhz a0Lo a0Hi a1Lo a1Hi a2Lo a2Hi a3Lo a3Hi a4Lo a4Hi : Nat)
    (hBnd : skQuarticPolyBounds r1 tolR1 r2 tolR2 c1 tolC1 c2 tolC2 gbwKhz =
      some (a0Lo, a0Hi, a1Lo, a1Hi, a2Lo, a2Hi, a3Lo, a3Hi, a4Lo, a4Hi))
    (u1F u2F u12F gF g2F : F)
    (hU1Lo : ((1 : F) - smc_natCastField tolR1 / smc_natCastField 1000) * ((1 : F) - smc_natCastField tolC1 / smc_natCastField 1000) ≤ u1F)
    (hU1Hi : u1F ≤ ((1 : F) + smc_natCastField tolR1 / smc_natCastField 1000) * ((1 : F) + smc_natCastField tolC1 / smc_natCastField 1000))
    (hU2Lo : (smc_natCastField (r2 * c2) / smc_natCastField (r1 * c1)) * (((1 : F) - smc_natCastField tolR2 / smc_natCastField 1000) * ((1 : F) - smc_natCastField tolC2 / smc_natCastField 1000)) ≤ u2F)
    (hU2Hi : u2F ≤ (smc_natCastField (r2 * c2) / smc_natCastField (r1 * c1)) * (((1 : F) + smc_natCastField tolR2 / smc_natCastField 1000) * ((1 : F) + smc_natCastField tolC2 / smc_natCastField 1000)))
    (hU12Lo : (smc_natCastField (r1 * c2) / smc_natCastField (r1 * c1)) * (((1 : F) - smc_natCastField tolR1 / smc_natCastField 1000) * ((1 : F) - smc_natCastField tolC2 / smc_natCastField 1000)) ≤ u12F)
    (hU12Hi : u12F ≤ (smc_natCastField (r1 * c2) / smc_natCastField (r1 * c1)) * (((1 : F) + smc_natCastField tolR1 / smc_natCastField 1000) * ((1 : F) + smc_natCastField tolC2 / smc_natCastField 1000)))
    (hG :
      let r1c1 := r1 * c1; let tauTPsLo := 159154943 / gbwKhz; let tauTPsHi := (159155000 + gbwKhz - 1) / gbwKhz
      let gammaLoRaw := (tauTPsLo * 1000000) / r1c1; let gammaHiRaw := (tauTPsHi * 1000000 + r1c1 - 1) / r1c1
      let gLo := let v := (gammaLoRaw * 75) / 100; if Nat.ble 1 v then v else 1
      let gHi := let v := (gammaHiRaw * 125 + 99) / 100; if Nat.ble gLo v then v else gLo
      let g2Lo := let v := gLo / 2; if Nat.ble 1 v then v else 1; let g2Hi := let v := (gHi + 1) / 2; if Nat.ble g2Lo v then v else g2Lo
      (smc_natCastField (F := F) gLo / smc_natCastField 1000 ≤ gF ∧ gF ≤ smc_natCastField gHi / smc_natCastField 1000) ∧
      (smc_natCastField (F := F) g2Lo / smc_natCastField 1000 ≤ g2F ∧ g2F ≤ smc_natCastField g2Hi / smc_natCastField 1000))
    (hBleK3 : Nat.ble (a0Hi * a3Lo * a3Lo + a1Hi * a1Hi * a4Hi + 1) (a1Hi * a2Lo * a3Lo) = true)
    (hBleK2 : Nat.ble (a0Hi * a3Hi * a3Hi + a1Lo * a1Lo * a4Hi + 1) (a1Lo * a2Lo * a3Hi) = true) :
    let a0F : F := smc_natCastField 1000000; let a1F : F := smc_natCastField 1000000 * (u2F + u12F + gF)
    let a2F : F := smc_natCastField 1000000 * (u1F * u2F + gF * (u1F + u2F + u12F) + gF * g2F)
    let a3F : F := smc_natCastField 1000000 * (gF * u1F * u2F + gF * g2F * (u1F + u2F + u12F))
    let a4F : F := smc_natCastField 1000000 * (gF * g2F * u1F * u2F)
    let act := quarticPolyScaleAct g a0F a1F a2F a3F a4F
    (0 : F) < routhHurwitzCubicDet act.a0 act.a1 act.a2 act.a3 ∧
    (0 : F) < routhHurwitzQuarticDet act.a0 act.a1 act.a2 act.a3 act.a4 := by
  dsimp only
  let a0F : F := smc_natCastField 1000000; let a1F : F := smc_natCastField 1000000 * (u2F + u12F + gF)
  let a2F : F := smc_natCastField 1000000 * (u1F * u2F + gF * (u1F + u2F + u12F) + gF * g2F)
  let a3F : F := smc_natCastField 1000000 * (gF * u1F * u2F + gF * g2F * (u1F + u2F + u12F))
  let a4F : F := smc_natCastField 1000000 * (gF * g2F * u1F * u2F)
  have ⟨_, _, _, _, _, hStab⟩ := skQuarticPolyBounds_encloses_continuous_sallenKey_poly
    r1 tolR1 r2 tolR2 c1 tolC1 c2 tolC2 gbwKhz a0Lo a0Hi a1Lo a1Hi a2Lo a2Hi a3Lo a3Hi a4Lo a4Hi
    hBnd u1F u2F u12F gF g2F hU1Lo hU1Hi hU2Lo hU2Hi hU12Lo hU12Hi hG
  have ⟨hD2, hD3⟩ := hStab hBleK3 hBleK2
  let dI : PosInterval F := ⟨1, 1, OrderedField.zero_lt_one, le_refl 1⟩
  have ⟨_, ⟨hCov2, hCov3⟩, _⟩ := hurwitzScalingGroupoid_nonThin_action_and_2kharitonov_invariance g g a0F a1F a2F a3F a4F dI dI dI dI dI
  have hA2 := OrderedField.mul_pos g.hAlpha g.hAlpha; have hA3 := OrderedField.mul_pos hA2 g.hAlpha
  have hB2 := OrderedField.mul_pos g.hBeta g.hBeta; have hB3 := OrderedField.mul_pos hB2 g.hBeta
  have hB5 := OrderedField.mul_pos (OrderedField.mul_pos hB2 hB2) g.hBeta; have hB6 := OrderedField.mul_pos hB3 hB3
  let act := quarticPolyScaleAct g a0F a1F a2F a3F a4F
  change (0 : F) < routhHurwitzCubicDet act.a0 act.a1 act.a2 act.a3 ∧ (0 : F) < routhHurwitzQuarticDet act.a0 act.a1 act.a2 act.a3 act.a4
  rw [hCov2, hCov3]
  exact ⟨OrderedField.mul_pos (OrderedField.mul_pos hA2 hB5) hD2, OrderedField.mul_pos (OrderedField.mul_pos hA3 hB6) hD3⟩

/-- **Live Split-Ground Immunity Bridge (`checkBoardProofBasedPhysicsBool_certifies_excised_pour_connected`)**:
    Bridges the executable `checkBoardProofBasedPhysicsBool` gate directly to
    `checkExcisedGndPourConnectivityBool_certifies_path_connected` (`0` axioms): every compiled
    board passing `checkBoardProofBasedPhysicsBool` certifies an explicit contiguous unobstructed
    copper corridor strictly inside `pourBox \ ⋃(antipads ∪ M3 holes)` between ANY two bottom-layer
    `GND` contacts (vias or THT barrels), formally eliminating split-ground islands! -/
theorem checkBoardProofBasedPhysicsBool_certifies_excised_pour_connected
    (sys : SystemGraphSpec) (b : RoutedPcbaBoard)
    (hPhys : checkBoardProofBasedPhysicsBool sys b = true) :
    ∀ p1 p2, p1 ∈ gndBotContactPoints b → p2 ∈ gndBotContactPoints b →
      ∃ chain, ExcisedPourCorridorPath b.gndPour.pourBox (excisedPourObstacles b) p1.2.2 p2.2.2 chain := by
  have hAnd : ∀ {x y : Bool}, (x && y) = true → x = true ∧ y = true := fun {x y} h => by
    cases x with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  unfold checkBoardProofBasedPhysicsBool at hPhys
  have ⟨hPhys0, _⟩ := hAnd hPhys
  have ⟨hPhys1, _⟩ := hAnd hPhys0
  have ⟨_, hGndConn⟩ := hAnd hPhys1
  exact checkExcisedGndPourConnectivityBool_certifies_path_connected b hGndConn

/-- **Live Self-Certifying Primal–Dual Fast-Path Synthesis Optimality (`synthesizeComplexSystemWithDualHint_sound_and_optimal`)**:
    Bridges the executable self-certifying `synthesizeComplexSystemWithDualHint` entry point
    (backed by `checkLagrangianDualCertifiedBool`, ZERO untrusted `stageMins`!) directly to
    `submodular_feeder_primal_dual_gap_and_lagrangian_certificate` (zero-search-tree optimality
    when the dual split closes the duality gap) AND to `synthesizeComplexSystemWithCatalog_sound_and_cost_optimal`
    (exact recursive multi-depth sorted subtree-pruned B&B fallback whenever the hint is absent or
    non-tight, `0` axioms). -/
theorem synthesizeComplexSystemWithDualHint_sound_and_optimal
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec)
    (dualHint : Option (SynthesizedSchematic × List Nat × List (List Nat) × List (List TurnkeyCostVal))) :
    (∀ s, synthesizeComplexSystemWithDualHint cat sys dualHint = some s →
      validCatalogInputBool cat = true ∧
      checkComplexSchemValidWithCatalogBool cat sys s = true) ∧
    (∀ (witness : SynthesizedSchematic) (fees : List Nat) (dualAlloc : List (List Nat))
       (stageCands : List (List TurnkeyCostVal)),
      dualHint = some (witness, fees, dualAlloc, stageCands) →
      validCatalogInputBool cat = true →
      checkComplexSchemValidWithCatalogBool cat sys witness = true →
      checkLagrangianDualCertifiedBool fees dualAlloc stageCands
        (schemDynamicTurnkeyCostMicroUsd witness) = true →
      (∀ cand, cand ∈ enumerateSystemGraphWithCatalog cat sys →
        checkComplexSchemValidWithCatalogBool cat sys cand = true →
        ∃ tup : List TurnkeyCostVal,
          TupleInStageCands tup stageCands ∧
          turnkeyTotalMicroUsd fees (combineCostList tup) ≤
            schemDynamicTurnkeyCostMicroUsd cand) →
      synthesizeComplexSystemWithDualHint cat sys dualHint = some witness ∧
      (∀ cand, cand ∈ enumerateSystemGraphWithCatalog cat sys →
        checkComplexSchemValidWithCatalogBool cat sys cand = true →
        schemDynamicTurnkeyCostMicroUsd witness ≤ schemDynamicTurnkeyCostMicroUsd cand)) ∧
    (dualHint = none →
      synthesizeComplexSystemWithDualHint cat sys dualHint =
        synthesizeComplexSystemWithCatalog cat sys) := by
  have hAnd : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := fun {a b} h => by
    cases a with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hBleToLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
    intro m; induction m with
    | zero => intro n _; exact Nat.zero_le n
    | succ m0 ih =>
      intro n h; cases n with
      | zero => exact nomatch h
      | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  have hBleFalseGt : ∀ (m n : Nat), Nat.ble m n = false → n ≤ m := by
    intro m; induction m with
    | zero => intro n h; cases n <;> exact nomatch h
    | succ m0 ih =>
      intro n h; cases n with
      | zero => exact Nat.zero_le _
      | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  have hAllMem : ∀ {α : Type} (p : α → Bool) (ls : List α), ls.all p = true → ∀ x, x ∈ ls → p x = true := by
    intro α p ls; induction ls with
    | nil => intro _ _ hx; exact nomatch hx
    | cons hd tl ih =>
      intro h x hx; have ⟨h1, h2⟩ := hAnd h
      cases hx with | head => exact h1 | tail _ ht => exact ih h2 x ht
  have hFoldAddShift : ∀ (rows : List (List Nat)) (k init : Nat),
      rows.foldl (fun acc row => acc + row.getD k 0) init =
        init + rows.foldl (fun acc row => acc + row.getD k 0) 0 := by
    intro rows k; induction rows with
    | nil => intro init; change init = init + 0; rw [Nat.add_zero]
    | cons r rs ih =>
      intro init
      change rs.foldl (fun acc row => acc + row.getD k 0) (init + r.getD k 0) =
        init + rs.foldl (fun acc row => acc + row.getD k 0) (0 + r.getD k 0)
      rw [Nat.zero_add, ih (init + r.getD k 0), ih (r.getD k 0), Nat.add_assoc]
  have hSumVecGetD : ∀ (rows : List (List Nat)) (k : Nat),
      (sumWeightVecs rows).getD k 0 = rows.foldl (fun acc row => acc + row.getD k 0) 0 := by
    have hAddGetD : ∀ (a b : List Nat) (k : Nat),
        (listNatPointwiseAdd a b).getD k 0 = a.getD k 0 + b.getD k 0 := by
      intro a; induction a with
      | nil =>
        intro b k
        have hAddNil : listNatPointwiseAdd [] b = b := by cases b <;> rfl
        have hGetNil : ([].getD k 0) = 0 := by cases k <;> rfl
        rw [hAddNil, hGetNil, Nat.zero_add]
      | cons x xs ih =>
        intro b k; cases b with
        | nil =>
          have hGetNil : ([].getD k 0) = 0 := by cases k <;> rfl
          change (x :: xs).getD k 0 = (x :: xs).getD k 0 + [].getD k 0
          rw [hGetNil, Nat.add_zero]
        | cons y ys =>
          cases k with
          | zero => rfl
          | succ k0 => exact ih ys k0
    intro rows; induction rows with
    | nil => intro k; cases k <;> rfl
    | cons r rs ih =>
      intro k
      change (listNatPointwiseAdd r (sumWeightVecs rs)).getD k 0 =
        rs.foldl (fun acc row => acc + row.getD k 0) (0 + r.getD k 0)
      rw [hAddGetD r (sumWeightVecs rs) k, ih k, Nat.zero_add, hFoldAddShift rs k (r.getD k 0)]
  have hCheckFeesSpec : ∀ (dualAlloc : List (List Nat)) (k : Nat) (fs : List Nat),
      checkLagrangianDualCertifiedBool.checkFees dualAlloc k fs = true →
      ∀ j, j < fs.length →
        dualAlloc.foldl (fun acc row => acc + row.getD (k + j) 0) 0 ≤ fs.getD j 0 := by
    intro dualAlloc k fs; induction fs generalizing k with
    | nil => intro _ j hj; exact nomatch hj
    | cons f rest ih =>
      intro hChk j hj
      unfold checkLagrangianDualCertifiedBool.checkFees at hChk
      have ⟨hHd, hTl⟩ := hAnd hChk
      cases j with
      | zero => rw [Nat.add_zero]; exact hBleToLe _ _ hHd
      | succ j0 =>
        have hRec := ih (k + 1) hTl j0 (Nat.lt_of_succ_lt_succ hj)
        have hIdx : k + 1 + j0 = k + (j0 + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 j0]
        rw [hIdx] at hRec
        exact hRec
  have hGetDZeroOfGe : ∀ (ls : List Nat) (i : Nat), ls.length ≤ i → ls.getD i 0 = 0 := by
    intro ls; induction ls with
    | nil => intro i _; cases i <;> rfl
    | cons x xs ih =>
      intro i hi; cases i with
      | zero => exact nomatch hi
      | succ i0 => exact ih i0 (Nat.le_of_succ_le_succ hi)
  have hFoldZeroOfGe : ∀ (rows : List (List Nat)) (i : Nat),
      (∀ row, row ∈ rows → row.length ≤ i) →
      rows.foldl (fun acc row => acc + row.getD i 0) 0 = 0 := by
    intro rows; induction rows with
    | nil => intro _ _; rfl
    | cons r rs ih =>
      intro i hAll
      change rs.foldl (fun acc row => acc + row.getD i 0) (0 + r.getD i 0) = 0
      rw [hGetDZeroOfGe r i (hAll r (.head rs)), Nat.add_zero]
      exact ih i (fun row hrow => hAll row (.tail r hrow))
  have hPointwiseLeOfGetD : ∀ (a b : List Nat),
      (∀ i, a.getD i 0 ≤ b.getD i 0) → listNatPointwiseLe a b := by
    intro a; induction a with
    | nil => intro b _; exact trivial
    | cons x xs ih =>
      intro b hAll; cases b with
      | nil =>
        refine ⟨Nat.eq_zero_of_le_zero (hAll 0), ih [] (fun i => hAll (i + 1))⟩
      | cons y ys =>
        refine ⟨hAll 0, ih ys (fun i => hAll (i + 1))⟩
  have hMinAuxLe : ∀ (w : List Nat) (cs : List TurnkeyCostVal) (best : Nat),
      minStageDualCostAux w best cs ≤ best ∧
      ∀ c, c ∈ cs → minStageDualCostAux w best cs ≤ turnkeyTotalMicroUsd w c := by
    intro w cs; induction cs with
    | nil => intro best; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
    | cons c rest ih =>
      intro best
      dsimp only [minStageDualCostAux]
      cases hB : Nat.ble (turnkeyTotalMicroUsd w c) best with
      | true =>
        rw [if_pos rfl]
        have ⟨hRecC, hRecR⟩ := ih (turnkeyTotalMicroUsd w c)
        refine ⟨Nat.le_trans hRecC (hBleToLe _ _ hB), fun z hz => ?_⟩
        cases hz with | head => exact hRecC | tail _ ht => exact hRecR z ht
      | false =>
        rw [if_neg Bool.noConfusion]
        have ⟨hRecB, hRecR⟩ := ih best
        refine ⟨hRecB, fun z hz => ?_⟩
        cases hz with
        | head => exact Nat.le_trans hRecB (hBleFalseGt _ _ hB)
        | tail _ ht => exact hRecR z ht
  have hEvalMinLe : ∀ (w : List Nat) (C : List TurnkeyCostVal) (m : Nat),
      evalStageDualMinOpt w C = some m →
      ∀ c, c ∈ C → m ≤ turnkeyTotalMicroUsd w c := by
    intro w C m hEq c hc
    cases C with
    | nil => exact nomatch hEq
    | cons c0 rest =>
      dsimp only [evalStageDualMinOpt] at hEq
      rw [← Option.some.inj hEq]
      cases hc with
      | head => exact (hMinAuxLe w rest (turnkeyTotalMicroUsd w c)).1
      | tail _ ht => exact (hMinAuxLe w rest (turnkeyTotalMicroUsd w c0)).2 c ht
  have hSumMinsLe : ∀ (ws : List (List Nat)) (Cs : List (List TurnkeyCostVal)) (dualLb : Nat)
      (tup : List TurnkeyCostVal),
      sumDecoupledStageDualMinsOpt ws Cs = some dualLb →
      TupleInStageCands tup Cs →
      ws.length = tup.length ∧ dualLb ≤ dualStageCostSum ws tup := by
    intro ws; induction ws with
    | nil =>
      intro Cs dualLb tup hSum hIn
      cases Cs with
      | cons _ _ => exact nomatch hSum
      | nil =>
        cases tup with
        | cons _ _ => exact nomatch hIn
        | nil =>
          dsimp only [sumDecoupledStageDualMinsOpt] at hSum
          rw [← Option.some.inj hSum]
          exact ⟨rfl, Nat.le_refl 0⟩
    | cons w ws ih =>
      intro Cs dualLb tup hSum hIn
      cases Cs with
      | nil => exact nomatch hSum
      | cons C Cs' =>
        cases tup with
        | nil => exact nomatch hIn
        | cons c cs =>
          dsimp only [sumDecoupledStageDualMinsOpt] at hSum
          cases hM : evalStageDualMinOpt w C with
          | none => rw [hM] at hSum; exact nomatch hSum
          | some m =>
            rw [hM] at hSum
            cases hR : sumDecoupledStageDualMinsOpt ws Cs' with
            | none => rw [hR] at hSum; exact nomatch hSum
            | some restLb =>
              rw [hR] at hSum
              rw [← Option.some.inj hSum]
              have ⟨hLenC, hTailLe⟩ := ih Cs' restLb cs hR hIn.2
              exact ⟨congrArg Nat.succ hLenC, Nat.add_le_add (hEvalMinLe w C m hM c hIn.1) hTailLe⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    unfold synthesizeComplexSystemWithDualHint at hs
    cases hCat : validCatalogInputBool cat with
    | false => rw [hCat, if_neg Bool.noConfusion] at hs; exact nomatch hs
    | true =>
      rw [hCat, if_pos rfl] at hs
      cases dualHint with
      | none =>
        exact ⟨rfl, (synthesizeComplexSystemWithCatalog_sound_and_cost_optimal cat sys s hs).2.1⟩
      | some hTuple =>
        rcases hTuple with ⟨witness, fees, dualAlloc, stageCands⟩
        dsimp only at hs
        cases hCond : (checkComplexSchemValidWithCatalogBool cat sys witness &&
            checkLagrangianDualCertifiedBool fees dualAlloc stageCands
              (schemDynamicTurnkeyCostMicroUsd witness)) with
        | true =>
          rw [hCond, if_pos rfl] at hs
          injection hs with hEq; subst hEq
          exact ⟨rfl, (hAnd hCond).1⟩
        | false =>
          rw [hCond, if_neg Bool.noConfusion] at hs
          exact ⟨rfl, (synthesizeComplexSystemWithCatalog_sound_and_cost_optimal cat sys s hs).2.1⟩
  · intro witness fees dualAlloc stageCands hHint hCat hVal hCert hLift
    have hRes : synthesizeComplexSystemWithDualHint cat sys dualHint = some witness := by
      unfold synthesizeComplexSystemWithDualHint
      rw [hCat, if_pos rfl, hHint]
      dsimp only
      rw [hVal, hCert]
      rfl
    refine ⟨hRes, fun cand hCandMem hCandVal => ?_⟩
    unfold checkLagrangianDualCertifiedBool at hCert
    have ⟨hRowsAndFees, hGapChk⟩ := hAnd hCert
    have ⟨hRowsOk, hFeesChk⟩ := hAnd hRowsAndFees
    have hRowLen : ∀ row, row ∈ dualAlloc → row.length ≤ fees.length :=
      fun row hrow => hBleToLe _ _ (hAllMem _ dualAlloc hRowsOk row hrow)
    have hDualFeas : listNatPointwiseLe (sumWeightVecs dualAlloc) fees := by
      refine hPointwiseLeOfGetD (sumWeightVecs dualAlloc) fees fun i => ?_
      rw [hSumVecGetD dualAlloc i]
      cases Nat.lt_or_ge i fees.length with
      | inl hLt =>
        have hStep := hCheckFeesSpec dualAlloc 0 fees hFeesChk i hLt
        rw [Nat.zero_add] at hStep
        exact hStep
      | inr hGe =>
        rw [hFoldZeroOfGe dualAlloc i (fun row hrow => Nat.le_trans (hRowLen row hrow) hGe)]
        exact Nat.zero_le _
    cases hDualOpt : sumDecoupledStageDualMinsOpt dualAlloc stageCands with
    | none => rw [hDualOpt] at hGapChk; exact nomatch hGapChk
    | some dualLb =>
      rw [hDualOpt] at hGapChk
      have hWitLeLb : schemDynamicTurnkeyCostMicroUsd witness ≤ dualLb := hBleToLe _ _ hGapChk
      have ⟨tup, hTupIn, hTupLe⟩ := hLift cand hCandMem hCandVal
      have ⟨hLenC, hLbLeDual⟩ := hSumMinsLe dualAlloc stageCands dualLb tup hDualOpt hTupIn
      have hWeak := ((submodular_feeder_primal_dual_gap_and_lagrangian_certificate
        fees dualAlloc hDualFeas).1 tup hLenC).2
      exact Nat.le_trans (Nat.le_trans (Nat.le_trans hWitLeLb hLbLeDual) hWeak) hTupLe
  · intro hNone
    unfold synthesizeComplexSystemWithDualHint
    cases hCat : validCatalogInputBool cat with
    | false =>
      rw [if_neg Bool.noConfusion]
      unfold synthesizeComplexSystemWithCatalog
      rw [hCat, if_neg Bool.noConfusion]
    | true =>
      rw [if_pos rfl, hNone]

/-- Sum of per-interval widths `∑ (iv.2 - iv.1)` over a list of 1D crossings in `[OrderedField F]`. -/
def sumIntervalWidths {F : Type u} [OrderedField F] : List (F × F) → F
  | [] => 0
  | iv :: rest => (iv.2 - iv.1) + sumIntervalWidths rest

/-- **Heterogeneous-Width Manhattan Cut-Line Packing Theorem (`manhattan_cut_congestion_heterogeneous_packing_bound`)**:
    Generalizes `manhattan_cut_congestion_packing_lower_bound` to arbitrary per-trace heterogeneous widths
    `w_i = iv_i.2 - iv_i.1` (e.g., mixing `800 µm` power rails and `250 µm` signal tracks crossing the
    same channel) over ANY `[OrderedField F]` (`0` axioms):
    For ANY unsorted list `ivs` of `k + 1` pairwise `gap`-separated crossings inside `[L, R]` with
    `0 < (iv.2 - iv.1) + gap` for every `iv ∈ ivs`:
    1. **Exact Heterogeneous Channel Bound:** `sumIntervalWidths ivs + k · gap ≤ R - L`.
    2. **Congestion No-Go:** Whenever `R - L < sumIntervalWidths ivs + k · gap`, NO valid placement
       of those heterogeneous traces can cross `[L, R]`! -/
theorem manhattan_cut_congestion_heterogeneous_packing_bound
    {F : Type u} [OrderedField F]
    (L R gap : F) (k : Nat) :
    (∀ ivs : List (F × F),
      ivs.length = k + 1 →
      (∀ iv, iv ∈ ivs → L ≤ iv.1 ∧ (0 : F) < (iv.2 - iv.1) + gap ∧ iv.2 ≤ R) →
      PairwiseGapSepIntervals gap ivs →
      sumIntervalWidths ivs + _root_.AxiomaticCircuits.smc_natCastField k * gap ≤ R - L) ∧
    (∀ ivs : List (F × F),
      ivs.length = k + 1 →
      R - L < sumIntervalWidths ivs + _root_.AxiomaticCircuits.smc_natCastField k * gap →
      ¬ ((∀ iv, iv ∈ ivs → L ≤ iv.1 ∧ (0 : F) < (iv.2 - iv.1) + gap ∧ iv.2 ≤ R) ∧
         PairwiseGapSepIntervals gap ivs)) := by
  have hInsertExists : ∀ (x : F × F) (xs : List (F × F)),
      SortedIvLoHet xs →
      (∀ y, y ∈ xs → x.2 + gap ≤ y.1 ∨ y.2 + gap ≤ x.1) →
      PairwiseGapSepIntervals gap xs →
      ∃ s : List (F × F),
        s.length = xs.length + 1 ∧
        sumIntervalWidths s = (x.2 - x.1) + sumIntervalWidths xs ∧
        (∀ z, z ∈ s ↔ (z = x ∨ z ∈ xs)) ∧
        SortedIvLoHet s ∧
        PairwiseGapSepIntervals gap s := by
    intro x xs; induction xs with
    | nil =>
      intro _ _ _
      refine ⟨[x], rfl, rfl, (fun z =>
        ⟨(fun h => by cases h with | head => exact Or.inl rfl | tail _ h0 => exact nomatch h0),
         (fun h => by cases h with | inl he => rw [he]; exact List.Mem.head _ | inr h0 => exact nomatch h0)⟩),
        ⟨(fun _ h => nomatch h), trivial⟩, ⟨(fun _ h => nomatch h), trivial⟩⟩
    | cons y ys ih =>
      intro ⟨hyAll, hYs⟩ hxAll ⟨hySep, hYsSep⟩
      have hCaseLe : x.1 ≤ y.1 →
          ∃ s : List (F × F),
            s.length = (y :: ys).length + 1 ∧
            sumIntervalWidths s = (x.2 - x.1) + sumIntervalWidths (y :: ys) ∧
            (∀ z, z ∈ s ↔ (z = x ∨ z ∈ y :: ys)) ∧
            SortedIvLoHet s ∧
            PairwiseGapSepIntervals gap s := fun hxy =>
        ⟨x :: y :: ys, rfl, rfl,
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
          have ⟨s', hSLen, hSSum, hSMem, hSSort, hSSep⟩ :=
            ih hYs (fun u hu => hxAll u (List.Mem.tail _ hu)) hYsSep
          refine ⟨y :: s', congrArg Nat.succ hSLen, ?_, (fun z =>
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
          change (y.2 - y.1) + sumIntervalWidths s' = (x.2 - x.1) + ((y.2 - y.1) + sumIntervalWidths ys)
          rw [hSSum, ← add_assoc, add_comm (y.2 - y.1) (x.2 - x.1), add_assoc]
  have hSortExists : ∀ xs : List (F × F),
      PairwiseGapSepIntervals gap xs →
      ∃ s : List (F × F),
        s.length = xs.length ∧
        sumIntervalWidths s = sumIntervalWidths xs ∧
        (∀ z, z ∈ s ↔ z ∈ xs) ∧
        SortedIvLoHet s ∧
        PairwiseGapSepIntervals gap s := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨[], rfl, rfl, (fun _ => Iff.rfl), trivial, trivial⟩
    | cons x rest ih =>
      intro ⟨hxRest, hRest⟩
      have ⟨s0, hL0, hW0, hM0, hS0, hP0⟩ := ih hRest
      have ⟨s1, hL1, hW1, hM1, hS1, hP1⟩ := hInsertExists x s0 hS0 (fun y hy => hxRest y ((hM0 y).1 hy)) hP0
      refine ⟨s1, hL1.trans (congrArg Nat.succ hL0), hW1.trans (congrArg (fun z => (x.2 - x.1) + z) hW0), (fun z =>
        ⟨(fun hz => by
            cases (hM1 z).1 hz with
            | inl he => rw [he]; exact List.Mem.head _
            | inr hr => exact List.Mem.tail _ ((hM0 z).1 hr)),
         (fun hz => by
            cases hz with
            | head => exact (hM1 x).2 (Or.inl rfl)
            | tail _ hr => exact (hM1 z).2 (Or.inr ((hM0 z).2 hr)))⟩), hS1, hP1⟩
  have hAddSubCancel : ∀ u v : F, u + (v - u) = v := fun u v => by
    rw [sub_eq_add_neg, add_comm v (-u), ← add_assoc, add_neg_cancel, zero_add]
  have hSortedChain : ∀ (m : Nat) (s : List (F × F)) (a : F),
      s.length = m + 1 →
      SortedIvLoHet s →
      PairwiseGapSepIntervals gap s →
      (∀ iv, iv ∈ s → a ≤ iv.1 ∧ (0 : F) < (iv.2 - iv.1) + gap ∧ iv.2 ≤ R) →
      a + sumIntervalWidths s + _root_.AxiomaticCircuits.smc_natCastField m * gap ≤ R := by
    intro m; induction m with
    | zero =>
      intro s a hLen _ _ hBnd
      cases s with
      | nil => exact nomatch hLen
      | cons x rest =>
        cases rest with
        | cons _ _ => exact nomatch (Nat.succ.inj hLen)
        | nil =>
          have ⟨hLx, _, hRx⟩ := hBnd x (List.Mem.head _)
          change a + ((x.2 - x.1) + 0) + (0 : F) * gap ≤ R
          rw [add_zero, zero_mul, add_zero]
          have h1 := _root_.AxiomaticCircuits.hyst_add_le_add hLx (le_refl (x.2 - x.1))
          rw [hAddSubCancel x.1 x.2] at h1
          exact _root_.AxiomaticCircuits.hyst_le_trans h1 hRx
    | succ m0 ih =>
      intro s a hLen hSort hSep hBnd
      cases s with
      | nil => exact nomatch hLen
      | cons x rest =>
        cases rest with
        | nil => exact nomatch (Nat.succ.inj hLen)
        | cons y ys =>
          have ⟨hLx, _, _⟩ := hBnd x (List.Mem.head _)
          have hTail : ∀ iv, iv ∈ y :: ys → (x.2 + gap) ≤ iv.1 ∧ (0 : F) < (iv.2 - iv.1) + gap ∧ iv.2 ≤ R := by
            intro iv hiv
            have ⟨_, hWivPos, hRiv⟩ := hBnd iv (List.Mem.tail _ hiv)
            have hxLeIv : x.1 ≤ iv.1 := hSort.1 iv hiv
            have hSepIv : x.2 + gap ≤ iv.1 ∨ iv.2 + gap ≤ x.1 := hSep.1 iv hiv
            refine ⟨?_, hWivPos, hRiv⟩
            cases hSepIv with
            | inl hOk => exact hOk
            | inr hBad =>
              have hEqIv : iv.1 + ((iv.2 - iv.1) + gap) = iv.2 + gap := by
                rw [← add_assoc, hAddSubCancel iv.1 iv.2]
              have hX1 : x.1 + ((iv.2 - iv.1) + gap) ≤ x.1 := by
                have hA := _root_.AxiomaticCircuits.hyst_add_le_add hxLeIv (le_refl ((iv.2 - iv.1) + gap))
                rw [hEqIv] at hA
                exact _root_.AxiomaticCircuits.hyst_le_trans hA hBad
              have hLt : x.1 < x.1 + ((iv.2 - iv.1) + gap) := by
                have h := OrderedField.add_lt_add_left hWivPos x.1
                rw [add_zero] at h; exact h
              have hContra : x.1 < x.1 :=
                match (OrderedField.le_def _ _).1 hX1 with
                | .inl h => OrderedField.lt_trans hLt h
                | .inr heq => by rw [heq] at hLt; exact hLt
              exact False.elim (OrderedField.lt_irrefl x.1 hContra)
          have hRec := ih (y :: ys) (x.2 + gap) (Nat.succ.inj hLen) hSort.2 hSep.2 hTail
          have hA : a + (x.2 - x.1) + gap ≤ x.2 + gap := by
            have h1 := _root_.AxiomaticCircuits.hyst_add_le_add hLx (le_refl (x.2 - x.1))
            rw [hAddSubCancel x.1 x.2] at h1
            exact _root_.AxiomaticCircuits.hyst_add_le_add h1 (le_refl gap)
          have hAlg : a + sumIntervalWidths (x :: y :: ys) +
                _root_.AxiomaticCircuits.smc_natCastField (m0 + 1) * gap =
              (a + (x.2 - x.1) + gap) + sumIntervalWidths (y :: ys) +
                _root_.AxiomaticCircuits.smc_natCastField m0 * gap := by
            have hSuccCast : _root_.AxiomaticCircuits.smc_natCastField (m0 + 1) * gap =
                gap + _root_.AxiomaticCircuits.smc_natCastField m0 * gap := by
              change (_root_.AxiomaticCircuits.smc_natCastField m0 + 1) * gap = _
              rw [NonOrderedField.right_distrib, one_mul, add_comm]
            change a + ((x.2 - x.1) + sumIntervalWidths (y :: ys)) + _ = _
            rw [hSuccCast]
            calc a + ((x.2 - x.1) + sumIntervalWidths (y :: ys)) +
                  (gap + _root_.AxiomaticCircuits.smc_natCastField m0 * gap)
              _ = ((a + (x.2 - x.1)) + sumIntervalWidths (y :: ys)) +
                    (gap + _root_.AxiomaticCircuits.smc_natCastField m0 * gap) := by
                  rw [add_assoc a (x.2 - x.1)]
              _ = (((a + (x.2 - x.1)) + gap) + sumIntervalWidths (y :: ys)) +
                    _root_.AxiomaticCircuits.smc_natCastField m0 * gap := by
                  rw [← add_assoc ((a + (x.2 - x.1)) + sumIntervalWidths (y :: ys)) gap,
                      add_assoc (a + (x.2 - x.1)) (sumIntervalWidths (y :: ys)) gap,
                      add_comm (sumIntervalWidths (y :: ys)) gap,
                      ← add_assoc (a + (x.2 - x.1)) gap (sumIntervalWidths (y :: ys))]
          rw [hAlg]
          exact _root_.AxiomaticCircuits.hyst_le_trans
            (_root_.AxiomaticCircuits.hyst_add_le_add
              (_root_.AxiomaticCircuits.hyst_add_le_add hA (le_refl _)) (le_refl _))
            hRec
  have hBound : ∀ ivs : List (F × F),
      ivs.length = k + 1 →
      (∀ iv, iv ∈ ivs → L ≤ iv.1 ∧ (0 : F) < (iv.2 - iv.1) + gap ∧ iv.2 ≤ R) →
      PairwiseGapSepIntervals gap ivs →
      sumIntervalWidths ivs + _root_.AxiomaticCircuits.smc_natCastField k * gap ≤ R - L := by
    intro ivs hLen hBnd hSep
    have ⟨s, hSLen, hSW, hSMem, hSSort, hSSep⟩ := hSortExists ivs hSep
    have hChain := hSortedChain k s L (hSLen.trans hLen) hSSort hSSep
      (fun iv hiv => hBnd iv ((hSMem iv).1 hiv))
    rw [hSW] at hChain
    have hSub := _root_.AxiomaticCircuits.hyst_add_le_add hChain (le_refl (-L))
    rw [add_assoc L (sumIntervalWidths ivs),
        add_comm L (sumIntervalWidths ivs + _root_.AxiomaticCircuits.smc_natCastField k * gap),
        add_assoc (sumIntervalWidths ivs + _root_.AxiomaticCircuits.smc_natCastField k * gap) L (-L),
        add_neg_cancel, add_zero, ← sub_eq_add_neg] at hSub
    exact hSub
  refine ⟨hBound, fun ivs hLen hCap ⟨hBnd, hSep⟩ => ?_⟩
  have hLe := hBound ivs hLen hBnd hSep
  have hContra : R - L < R - L :=
    match (OrderedField.le_def _ _).1 hLe with
    | .inl h => OrderedField.lt_trans hCap h
    | .inr heq => by rw [heq] at hCap; exact hCap
  exact OrderedField.lt_irrefl (R - L) hContra

/-- Order-preserving embedding of `Int` coordinates into any `[OrderedField F]` (`0` axioms). -/
def intToOrderedField {F : Type u} [OrderedField F] : Int → F
  | .ofNat n => _root_.AxiomaticCircuits.smc_natCastField n
  | .negSucc n => -(_root_.AxiomaticCircuits.smc_natCastField (n + 1))

/-- **Concrete Board-Level Cut-Line Packing Theorem (`routedBoard_cutLine_bcu_tracks_packing_bound`)**:
    Bridges `manhattan_cut_congestion_heterogeneous_packing_bound` directly to actual DRC-checked
    `RoutedTraceSeg` copper tracks on a `RoutedPcbaBoard` (`0` axioms):
    Given ANY `RoutedPcbaBoard` `b` whose layer `lay` (`F_Cu` or `B_Cu`) passes the production
    sweep-line DRC checker `checkTaggedLayerDisjoint` at clearance half-margin `halfClearUm`
    (e.g., `75 µm` → `150 µm` JLCPCB clearance), ANY list `ts` of `k + 1` distinct-net traces on
    layer `lay` of `b` crossing vertical cut line `x = xCut` inside vertical channel `[yLo, yHi]`
    (with `1 ≤ 2 * (t.widthUm / 2) + 2 * halfClearUm`) MUST obey the exact heterogeneous copper
    packing inequality over EVERY `[OrderedField F]`:
    `∑_{t ∈ ts} (y₂(t) - y₁(t)) + k · (2 · halfClearUm) ≤ yHi - yLo`! -/
theorem routedBoard_cutLine_bcu_tracks_packing_bound
    {F : Type u} [OrderedField F]
    (b : RoutedPcbaBoard) (lay : CuLayer) (halfClearUm : Nat)
    (xCut yLo yHi : Int) (ts : List RoutedTraceSeg) (k : Nat)
    (hDrc : checkTaggedLayerDisjoint
      ((b.traces.filter (fun t => t.layer == lay)).map fun t => (t.netId, traceSegBox t halfClearUm)) = true)
    (hSub : ∀ t, t ∈ ts → t ∈ b.traces ∧ t.layer = lay)
    (hDistinct : allDistinctNat (ts.map (·.netId)) = true)
    (hLen : ts.length = k + 1)
    (hCross : ∀ t, t ∈ ts →
      intLeBool (traceSegBox t 0).x1 xCut = true ∧
      intLeBool xCut (traceSegBox t 0).x2 = true ∧
      intLeBool yLo (traceSegBox t 0).y1 = true ∧
      intLeBool (traceSegBox t 0).y2 yHi = true ∧
      1 ≤ 2 * (t.widthUm / 2) + 2 * halfClearUm) :
    sumIntervalWidths (ts.map fun t =>
        (intToOrderedField (F := F) (traceSegBox t 0).y1,
         intToOrderedField (F := F) (traceSegBox t 0).y2)) +
      _root_.AxiomaticCircuits.smc_natCastField k *
        _root_.AxiomaticCircuits.smc_natCastField (2 * halfClearUm) ≤
      intToOrderedField (F := F) yHi - intToOrderedField (F := F) yLo := by
  have hAnd : ∀ {a c : Bool}, (a && c) = true → a = true ∧ c = true := fun {a c} h => by cases a with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hOr : ∀ {a c : Bool}, (a || c) = true → a = true ∨ c = true := fun {a c} h => by cases a with | true => exact .inl rfl | false => exact .inr h
  have hBleToLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
    intro m; induction m with | zero => intro _ _; exact Nat.zero_le _ | succ _ ih => intro n h; cases n with | zero => exact nomatch h | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  have hNatCastAdd : ∀ (m n : Nat), smc_natCastField (F := F) (m + n) = smc_natCastField m + smc_natCastField n := by
    intro m n; induction n with | zero => rw [Nat.add_zero]; change _ = _ + (0 : F); rw [add_zero] | succ n0 ih => rw [Nat.add_succ]; change smc_natCastField (m + n0) + 1 = _ + (_ + 1); rw [ih, add_assoc]
  have hNatCastPos : ∀ (n : Nat), 1 ≤ n → (0 : F) < smc_natCastField n := by
    intro n hn; cases n with | zero => exact nomatch hn | succ m => clear hn; induction m with | zero => change (0 : F) < 0 + 1; rw [zero_add]; exact OrderedField.zero_lt_one | succ m0 ih => change (0 : F) < smc_natCastField (m0 + 1) + 1; exact add_pos ih OrderedField.zero_lt_one
  have hNatCastLe : ∀ {m n : Nat}, m ≤ n → smc_natCastField (F := F) m ≤ smc_natCastField n := by
    intro m n h
    have hSub : ∀ (a d : Nat), smc_natCastField (F := F) a ≤ smc_natCastField (a + d) := by
      intro a d; induction d with
      | zero => rw [Nat.add_zero]; exact le_refl _
      | succ d0 ih =>
        rw [Nat.add_succ]; change _ ≤ smc_natCastField (a + d0) + 1
        have hStep : smc_natCastField (F := F) (a + d0) + 0 ≤ smc_natCastField (a + d0) + 1 := hyst_add_le_add (le_refl _) (le_of_lt OrderedField.zero_lt_one)
        rw [add_zero] at hStep; exact hyst_le_trans ih hStep
    have hEq : m + (n - m) = n := by
      clear hSub; induction m generalizing n with | zero => rw [Nat.sub_zero, Nat.zero_add] | succ _ ih => cases n with | zero => exact nomatch h | succ _ => rw [Nat.succ_sub_succ, Nat.succ_add]; exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))
    rw [← hEq]; exact hSub m (n - m)
  have hNatCastLt : ∀ {m n : Nat}, m + 1 ≤ n → smc_natCastField (F := F) m < smc_natCastField n := by
    intro m n h
    have h1 : smc_natCastField (F := F) m < smc_natCastField (m + 1) := by
      change _ < smc_natCastField m + 1; have h0 := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F)) (smc_natCastField (F := F) m)
      change smc_natCastField m + (0 : F) < smc_natCastField m + 1 at h0; rw [add_zero] at h0; exact h0
    cases (OrderedField.le_def _ _).1 (hNatCastLe h) with | inl hlt => exact OrderedField.lt_trans h1 hlt | inr heq => exact heq ▸ h1
  have hNegLeNeg : ∀ {u v : F}, u ≤ v → -v ≤ -u := fun {u v} h => by
    have h1 := hyst_add_le_add h (le_refl (-u + -v))
    rw [add_comm (-u) (-v), ← add_assoc u (-v) (-u), add_comm u (-v), add_assoc (-v) u (-u), add_neg_cancel, add_zero, ← add_assoc v (-v) (-u), add_neg_cancel, zero_add] at h1; exact h1
  have hNegLtNeg : ∀ {u v : F}, u < v → -v < -u := fun {u v} h => by
    have h1 := OrderedField.add_lt_add_left h (-u + -v)
    rw [add_comm (-u + -v) u, add_comm (-u + -v) v, add_comm (-u) (-v), ← add_assoc u (-v) (-u), add_comm u (-v), add_assoc (-v) u (-u), add_neg_cancel, add_zero, ← add_assoc v (-v) (-u), add_neg_cancel, zero_add] at h1; exact h1
  have hNegZ : -(0 : F) = 0 := (add_zero (-(0 : F))).symm.trans (neg_add_cancel 0)
  have hIntLe : ∀ (x y : Int), intLeBool x y = true → intToOrderedField (F := F) x ≤ intToOrderedField (F := F) y := by
    intro x y h; cases x with
    | ofNat m => cases y with | ofNat n => exact hNatCastLe (hBleToLe m n h) | negSucc _ => exact nomatch h
    | negSucc m =>
      cases y with
      | ofNat n => have h0 := hNegLtNeg (hNatCastPos (m + 1) (Nat.succ_le_succ (Nat.zero_le m))); rw [hNegZ] at h0; exact hyst_le_trans (le_of_lt h0) (hNatCastLe (Nat.zero_le n))
      | negSucc n => exact hNegLeNeg (hNatCastLe (Nat.succ_le_succ (hBleToLe n m h)))
  have hIntLt : ∀ (x y : Int), intLtBool x y = true → intToOrderedField (F := F) x < intToOrderedField (F := F) y := by
    intro x y h; cases x with
    | ofNat m => cases y with | ofNat n => exact hNatCastLt (hBleToLe (m + 1) n h) | negSucc _ => exact nomatch h
    | negSucc m =>
      cases y with
      | ofNat n =>
        have hNeg := hNegLtNeg (hNatCastPos (m + 1) (Nat.succ_le_succ (Nat.zero_le m))); rw [hNegZ] at hNeg
        cases (OrderedField.le_def (0 : F) (smc_natCastField n)).1 (hNatCastLe (Nat.zero_le n)) with
        | inl hPos => exact OrderedField.lt_trans hNeg hPos | inr hZ => change -(smc_natCastField (F := F) (m + 1)) < smc_natCastField n; rw [← hZ]; exact hNeg
      | negSucc n => exact hNegLtNeg (hNatCastLt (Nat.succ_le_succ (hBleToLe (n + 1) m h)))
  have hSubNatNat : ∀ (a b : Nat), intToOrderedField (F := F) (Int.subNatNat a b) = smc_natCastField a - smc_natCastField b := by
    have hNatSubZero : ∀ (x y : Nat), y - x = 0 → (x - y) + y = x := by
      intro x; induction x with
      | zero => intro y h; cases y with | zero => rfl | succ _ => exact nomatch h
      | succ _ ih => intro y h; cases y with | zero => rw [Nat.sub_zero, Nat.add_zero] | succ y0 => rw [Nat.succ_sub_succ] at h; rw [Nat.succ_sub_succ, Nat.add_succ]; exact congrArg Nat.succ (ih y0 h)
    have hNatSubSucc : ∀ (x y k : Nat), y - x = k + 1 → x + (k + 1) = y := by
      intro x; induction x with
      | zero => intro y k h; rw [Nat.sub_zero] at h; rw [Nat.zero_add, h]
      | succ _ ih => intro y k h; cases y with | zero => rw [Nat.zero_sub] at h; exact nomatch h | succ y0 => rw [Nat.succ_sub_succ] at h; rw [Nat.succ_add]; exact congrArg Nat.succ (ih y0 k h)
    intro a b; unfold Int.subNatNat; cases hD : b - a with
    | zero =>
      dsimp only; change smc_natCastField (a - b) = smc_natCastField a - smc_natCastField b
      have hCastA : smc_natCastField (F := F) a = smc_natCastField (a - b) + smc_natCastField b := by rw [← hNatCastAdd, hNatSubZero a b hD]
      rw [hCastA, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    | succ k =>
      dsimp only; change -(smc_natCastField (k + 1)) = smc_natCastField a - smc_natCastField b
      have hCastB : smc_natCastField (F := F) b = smc_natCastField a + smc_natCastField (k + 1) := by rw [← hNatCastAdd, hNatSubSucc a b k hD]
      rw [hCastB, sub_eq_add_neg, shared_631_foc_neg_add, ← add_assoc, add_neg_cancel, zero_add]
  have hIntAddNat : ∀ (z : Int) (n : Nat), intToOrderedField (F := F) (z + Int.ofNat n) = intToOrderedField (F := F) z + smc_natCastField n := by
    intro z n; cases z with | ofNat m => exact hNatCastAdd m n | negSucc m => change intToOrderedField (F := F) (Int.subNatNat n (m + 1)) = -(smc_natCastField (m + 1)) + smc_natCastField n; rw [hSubNatNat n (m + 1), sub_eq_add_neg, add_comm]
  have hIntSubNat : ∀ (z : Int) (n : Nat), intToOrderedField (F := F) (z - Int.ofNat n) = intToOrderedField (F := F) z - smc_natCastField n := by
    intro z n; cases z with
    | ofNat m =>
      cases n with
      | zero => change smc_natCastField (m + 0) = smc_natCastField m - (0 : F); rw [Nat.add_zero, sub_eq_add_neg, hNegZ, add_zero]
      | succ n0 => exact hSubNatNat m (n0 + 1)
    | negSucc m =>
      cases n with
      | zero => change intToOrderedField (F := F) (Int.subNatNat 0 (m + 1)) = -(smc_natCastField (m + 1)) - (0 : F); rw [hSubNatNat 0 (m + 1)]; change (0 : F) - _ = _ - (0 : F); rw [sub_eq_add_neg, sub_eq_add_neg, zero_add, hNegZ, add_zero]
      | succ n0 =>
        change -(smc_natCastField (m + n0 + 1 + 1)) = -(smc_natCastField (m + 1)) - smc_natCastField (n0 + 1)
        have hNatRearr : m + n0 + 1 + 1 = (m + 1) + (n0 + 1) := by rw [Nat.add_assoc m n0 1, Nat.add_comm n0 1, ← Nat.add_assoc m 1 n0, Nat.add_assoc (m + 1) n0 1, Nat.add_comm n0 1]
        rw [hNatRearr, hNatCastAdd, shared_631_foc_neg_add, ← sub_eq_add_neg]
  have hSegExpand : ∀ (t : RoutedTraceSeg),
      intToOrderedField (F := F) (traceSegBox t halfClearUm).x1 =
        intToOrderedField (F := F) (traceSegBox t 0).x1 - _root_.AxiomaticCircuits.smc_natCastField halfClearUm ∧
      intToOrderedField (F := F) (traceSegBox t halfClearUm).x2 =
        intToOrderedField (F := F) (traceSegBox t 0).x2 + _root_.AxiomaticCircuits.smc_natCastField halfClearUm ∧
      intToOrderedField (F := F) (traceSegBox t halfClearUm).y1 =
        intToOrderedField (F := F) (traceSegBox t 0).y1 - _root_.AxiomaticCircuits.smc_natCastField halfClearUm ∧
      intToOrderedField (F := F) (traceSegBox t halfClearUm).y2 =
        intToOrderedField (F := F) (traceSegBox t 0).y2 + _root_.AxiomaticCircuits.smc_natCastField halfClearUm := by
    intro t
    unfold traceSegBox
    dsimp only
    rw [Nat.add_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hIntSubNat, hIntSubNat, hNatCastAdd, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
             _root_.AxiomaticCircuits.shared_631_foc_neg_add, add_assoc])
      | (rw [hIntAddNat, hIntAddNat, hNatCastAdd, add_assoc])
  have hNatBleOfLe : ∀ (a b : Nat), a ≤ b → Nat.ble a b = true := by
    intro a; induction a with
    | zero => intro b _; cases b <;> rfl
    | succ a0 ih =>
      intro b h; cases b with
      | zero => exact nomatch h
      | succ b0 => exact ih b0 (Nat.le_of_succ_le_succ h)
  have hIntLeBoolRefl : ∀ x y : Int,
      intLeBool (if intLeBool x y then x else y) (if intLeBool x y then y else x) = true := by
    intro x y
    cases hxy : intLeBool x y with
    | true => rw [if_pos rfl, if_pos rfl]; exact hxy
    | false =>
      rw [if_neg Bool.noConfusion, if_neg Bool.noConfusion]
      cases x with
      | ofNat m =>
        cases y with
        | ofNat n =>
          have hNotLe : ¬(m ≤ n) := fun h => Bool.noConfusion ((hNatBleOfLe m n h).symm.trans hxy)
          exact hNatBleOfLe n m (Nat.le_of_lt (Nat.lt_of_not_le hNotLe))
        | negSucc _ => rfl
      | negSucc m =>
        cases y with
        | ofNat _ => exact nomatch hxy
        | negSucc n =>
          have hNotLe : ¬(n ≤ m) := fun h => Bool.noConfusion ((hNatBleOfLe n m h).symm.trans hxy)
          exact hNatBleOfLe m n (Nat.le_of_lt (Nat.lt_of_not_le hNotLe))
  have hYWidthGe : ∀ t : RoutedTraceSeg,
      _root_.AxiomaticCircuits.smc_natCastField (F := F) (2 * (t.widthUm / 2)) ≤
        intToOrderedField (F := F) (traceSegBox t 0).y2 -
          intToOrderedField (F := F) (traceSegBox t 0).y1 := by
    intro t
    unfold traceSegBox; dsimp only; rw [Nat.add_zero]
    rw [hIntAddNat, hIntSubNat]
    have hLoHi : intToOrderedField (F := F) (if intLeBool t.y1Um t.y2Um then t.y1Um else t.y2Um) ≤
        intToOrderedField (F := F) (if intLeBool t.y1Um t.y2Um then t.y2Um else t.y1Um) :=
      hIntLe _ _ (hIntLeBoolRefl t.y1Um t.y2Um)
    have h2 : 2 * (t.widthUm / 2) = t.widthUm / 2 + t.widthUm / 2 := by
      rw [Nat.two_mul]
    rw [h2, hNatCastAdd]
    have hDiffNonneg : (0 : F) ≤
        intToOrderedField (F := F) (if intLeBool t.y1Um t.y2Um then t.y2Um else t.y1Um) -
          intToOrderedField (F := F) (if intLeBool t.y1Um t.y2Um then t.y1Um else t.y2Um) :=
      _root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hLoHi
    let a := intToOrderedField (F := F) (if intLeBool t.y1Um t.y2Um then t.y1Um else t.y2Um)
    let c := intToOrderedField (F := F) (if intLeBool t.y1Um t.y2Um then t.y2Um else t.y1Um)
    let r := _root_.AxiomaticCircuits.smc_natCastField (F := F) (t.widthUm / 2)
    have hEq : (c + r) - (a - r) = (c - a) + (r + r) := by
      have hNN : -(-r) = r := by
        calc -(-r) = -(-r) + 0 := (add_zero _).symm
          _ = -(-r) + (-r + r) := by rw [neg_add_cancel]
          _ = (-(-r) + -r) + r := (add_assoc _ _ _).symm
          _ = r := by rw [neg_add_cancel, zero_add]
      rw [sub_eq_add_neg (c + r), sub_eq_add_neg a r,
          _root_.AxiomaticCircuits.shared_631_foc_neg_add, hNN,
          add_assoc c r (-a + r), add_comm r (-a + r),
          ← add_assoc c (-a + r) r, ← add_assoc c (-a) r,
          ← sub_eq_add_neg c a, add_assoc (c - a) r r]
    change r + r ≤ (c + r) - (a - r)
    rw [hEq]
    have h0 := _root_.AxiomaticCircuits.hyst_add_le_add hDiffNonneg (le_refl (r + r))
    rw [zero_add] at h0; exact h0
  have hPairDisj := (productionSweepLine_certifies_pairwise_diffNet_drc _ hDrc).1
  have hMemInItems : ∀ t, t ∈ ts →
      (t.netId, traceSegBox t halfClearUm) ∈
        ((b.traces.filter (fun t => t.layer == lay)).map fun t => (t.netId, traceSegBox t halfClearUm)) := by
    intro t ht
    have ⟨htB, htLay⟩ := hSub t ht
    have hLayBeq : (t.layer == lay) = true := by rw [htLay]; cases lay <;> rfl
    have hInFilt : t ∈ b.traces.filter (fun x => x.layer == lay) :=
      filter_mem_of_mem_pred (fun x => x.layer == lay) b.traces htB hLayBeq
    have hMapMem : ∀ {α β : Type} (f : α → β) (ls : List α) (x : α), x ∈ ls → f x ∈ ls.map f := by
      intro α β f ls x hx; induction ls with
      | nil => exact nomatch hx
      | cons a tl ih => cases hx with | head => exact .head _ | tail _ htl => exact .tail _ (ih htl)
    exact hMapMem _ _ t hInFilt
  have hTwoTracesSep : ∀ t1 t2, t1 ∈ ts → t2 ∈ ts → (t1.netId == t2.netId) = false →
      intToOrderedField (F := F) (traceSegBox t1 0).y2 +
          _root_.AxiomaticCircuits.smc_natCastField (2 * halfClearUm) ≤
        intToOrderedField (F := F) (traceSegBox t2 0).y1 ∨
      intToOrderedField (F := F) (traceSegBox t2 0).y2 +
          _root_.AxiomaticCircuits.smc_natCastField (2 * halfClearUm) ≤
        intToOrderedField (F := F) (traceSegBox t1 0).y1 := by
    intro t1 t2 ht1 ht2 hNe
    have hD := hPairDisj _ _ (hMemInItems t1 ht1) (hMemInItems t2 ht2)
    dsimp only at hD
    rw [hNe] at hD
    unfold boxDisjointBool at hD
    have hNoX : ∀ u v, u ∈ ts → v ∈ ts →
        intLtBool (traceSegBox u halfClearUm).x2 (traceSegBox v halfClearUm).x1 = false := by
      intro u v hu hv
      cases hBad : intLtBool (traceSegBox u halfClearUm).x2 (traceSegBox v halfClearUm).x1 with
      | false => rfl
      | true =>
        have hLt := hIntLt _ _ hBad
        have ⟨_, hU2, _, _, _⟩ := hCross u hu
        have ⟨hV1, _, _, _, _⟩ := hCross v hv
        have ⟨hVx1, _, _, _⟩ := hSegExpand v
        have ⟨_, hUx2, _, _⟩ := hSegExpand u
        rw [hUx2, hVx1] at hLt
        have hMNonneg : (0 : F) ≤ _root_.AxiomaticCircuits.smc_natCastField halfClearUm :=
          hNatCastLe (Nat.zero_le halfClearUm)
        have hGeCut : intToOrderedField (F := F) xCut ≤
            intToOrderedField (F := F) (traceSegBox u 0).x2 +
              _root_.AxiomaticCircuits.smc_natCastField halfClearUm := by
          have h0 := _root_.AxiomaticCircuits.hyst_add_le_add (hIntLe _ _ hU2) hMNonneg
          rw [add_zero] at h0; exact h0
        have hLeCut : intToOrderedField (F := F) (traceSegBox v 0).x1 -
              _root_.AxiomaticCircuits.smc_natCastField halfClearUm ≤
            intToOrderedField (F := F) xCut := by
          have hNegM : -(_root_.AxiomaticCircuits.smc_natCastField (F := F) halfClearUm) ≤ 0 := by
            have h0 := hNegLeNeg hMNonneg
            have hNegZ : -(0 : F) = 0 := by
              calc -(0 : F) = -(0 : F) + 0 := (add_zero _).symm
                _ = 0 := neg_add_cancel 0
            rw [hNegZ] at h0; exact h0
          have h0 := _root_.AxiomaticCircuits.hyst_add_le_add (hIntLe _ _ hV1) hNegM
          rw [add_zero, ← sub_eq_add_neg] at h0; exact h0
        have hStep1 : intToOrderedField (F := F) xCut <
            intToOrderedField (F := F) (traceSegBox v 0).x1 -
              _root_.AxiomaticCircuits.smc_natCastField halfClearUm :=
          match (OrderedField.le_def _ _).1 hGeCut with
          | .inl h => OrderedField.lt_trans h hLt
          | .inr heq => heq ▸ hLt
        have hContra : intToOrderedField (F := F) xCut < intToOrderedField (F := F) xCut :=
          match (OrderedField.le_def _ _).1 hLeCut with
          | .inl h => OrderedField.lt_trans hStep1 h
          | .inr heq => heq ▸ hStep1
        exact False.elim (OrderedField.lt_irrefl _ hContra)
    rw [hNoX t1 t2 ht1 ht2, hNoX t2 t1 ht2 ht1] at hD
    rw [Bool.false_or, Bool.false_or, Bool.false_or] at hD
    have hLiftY : ∀ u v,
        intLtBool (traceSegBox u halfClearUm).y2 (traceSegBox v halfClearUm).y1 = true →
        intToOrderedField (F := F) (traceSegBox u 0).y2 +
            _root_.AxiomaticCircuits.smc_natCastField (2 * halfClearUm) ≤
          intToOrderedField (F := F) (traceSegBox v 0).y1 := by
      intro u v hY
      have hLt := hIntLt _ _ hY
      have ⟨_, _, hVy1, _⟩ := hSegExpand v
      have ⟨_, _, _, hUy2⟩ := hSegExpand u
      rw [hUy2, hVy1] at hLt
      have hAddM := OrderedField.add_lt_add_left hLt (_root_.AxiomaticCircuits.smc_natCastField (F := F) halfClearUm)
      rw [add_comm (_root_.AxiomaticCircuits.smc_natCastField halfClearUm),
          add_comm (_root_.AxiomaticCircuits.smc_natCastField halfClearUm),
          sub_eq_add_neg, add_assoc (intToOrderedField (F := F) (traceSegBox v 0).y1),
          neg_add_cancel, add_zero, add_assoc, ← hNatCastAdd, ← Nat.two_mul] at hAddM
      exact le_of_lt hAddM
    cases hOr hD with
    | inl h1 => exact .inl (hLiftY t1 t2 h1)
    | inr h2 => exact .inr (hLiftY t2 t1 h2)
  have hMapLen : ∀ {α : Type} {β : Type u} (f : α → β) (ls : List α), (ls.map f).length = ls.length := by
    intro α β f ls; induction ls with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
  have hMapMem : ∀ {α : Type} {β : Type u} (f : α → β) (ls : List α) (y : β), y ∈ ls.map f → ∃ x, x ∈ ls ∧ f x = y := by
    intro α β f ls y; induction ls with
    | nil => intro h; exact nomatch h
    | cons a tl ih =>
      intro h; cases h with
      | head => exact ⟨a, .head tl, rfl⟩
      | tail _ ht => have ⟨x, hx, hfx⟩ := ih ht; exact ⟨x, .tail a hx, hfx⟩
  have hNotContainsNe : ∀ (k0 : Nat) (ls : List RoutedTraceSeg),
      (!(ls.map (·.netId)).contains k0) = true → ∀ t, t ∈ ls → (k0 == t.netId) = false := by
    intro k0 ls; induction ls with
    | nil => intro _ _ ht; exact nomatch ht
    | cons hd tl ih =>
      intro hC t ht
      dsimp only [List.map, List.contains, List.elem] at hC
      cases hEq : (k0 == hd.netId) with
      | true => rw [hEq] at hC; exact nomatch hC
      | false =>
        rw [hEq] at hC
        cases ht with
        | head => exact hEq
        | tail _ htl => exact ih hC t htl
  have hPairSep : ∀ (ls : List RoutedTraceSeg),
      (∀ t, t ∈ ls → t ∈ ts) →
      allDistinctNat (ls.map (·.netId)) = true →
      PairwiseGapSepIntervals (_root_.AxiomaticCircuits.smc_natCastField (F := F) (2 * halfClearUm))
        (ls.map fun t => (intToOrderedField (F := F) (traceSegBox t 0).y1,
                          intToOrderedField (F := F) (traceSegBox t 0).y2)) := by
    intro ls; induction ls with
    | nil => intro _ _; exact trivial
    | cons hd tl ih =>
      intro hSubL hDistL
      unfold allDistinctNat at hDistL
      have ⟨hNotIn, hDistTl⟩ := hAnd hDistL
      refine ⟨fun iv hiv => ?_, ih (fun t ht => hSubL t (.tail hd ht)) hDistTl⟩
      have ⟨t2, ht2, hEqIv⟩ := hMapMem _ tl iv hiv
      subst hEqIv
      exact hTwoTracesSep hd t2 (hSubL hd (.head tl)) (hSubL t2 (.tail hd ht2))
        (hNotContainsNe hd.netId tl hNotIn t2 ht2)
  let gIv : RoutedTraceSeg → F × F := fun t =>
    (intToOrderedField (F := F) (traceSegBox t 0).y1,
     intToOrderedField (F := F) (traceSegBox t 0).y2)
  change sumIntervalWidths (ts.map gIv) +
      _root_.AxiomaticCircuits.smc_natCastField k *
        _root_.AxiomaticCircuits.smc_natCastField (2 * halfClearUm) ≤
      intToOrderedField (F := F) yHi - intToOrderedField (F := F) yLo
  refine (manhattan_cut_congestion_heterogeneous_packing_bound
    (intToOrderedField (F := F) yLo)
    (intToOrderedField (F := F) yHi)
    (_root_.AxiomaticCircuits.smc_natCastField (2 * halfClearUm)) k).1
    (ts.map gIv)
    ((hMapLen gIv ts).trans hLen)
    (fun iv hiv => ?_)
    (hPairSep ts (fun _ ht => ht) hDistinct)
  have ⟨t, ht, hEq⟩ := hMapMem gIv ts iv hiv
  subst hEq
  have ⟨_, _, hY1, hY2, hWPos⟩ := hCross t ht
  refine ⟨hIntLe _ _ hY1, ?_, hIntLe _ _ hY2⟩
  have hPosF : (0 : F) < _root_.AxiomaticCircuits.smc_natCastField (2 * (t.widthUm / 2) + 2 * halfClearUm) :=
    hNatCastPos _ hWPos
  rw [hNatCastAdd] at hPosF
  have hLeSum := _root_.AxiomaticCircuits.hyst_add_le_add (hYWidthGe t)
    (le_refl (_root_.AxiomaticCircuits.smc_natCastField (F := F) (2 * halfClearUm)))
  cases (OrderedField.le_def _ _).1 hLeSum with
  | inl hlt => exact OrderedField.lt_trans hPosF hlt
  | inr heq => exact heq ▸ hPosF

/-- **Zero-Axiom Gerber `%FSLAX46Y46*%` Coordinate Serialization Roundtrip (`parseGerberFs46Coord_emitGerberFs46Coord_roundtrip`)**:
    Inductive base-10 decoding proof over `Nat.toDigitsCore 10` (`0` axioms) certifying that for
    **EVERY** signed micrometer coordinate `x : Int`, `parseGerberFs46Coord (emitGerberFs46Coord x) = some x`
    (closing the Gerber RS-274X `%FSLAX46Y46*%` coordinate serialization gap across all of `Int`). -/
theorem parseGerberFs46Coord_emitGerberFs46Coord_roundtrip (x : Int) :
    parseGerberFs46Coord (emitGerberFs46Coord x) = some x := by
  have hAddLeftCancel : ∀ {a b c : Nat}, a + b = a + c → b = c := by
    intro a; induction a with | zero => intro b c h; rw [Nat.zero_add, Nat.zero_add] at h; exact h | succ _ ih => intro b c h; rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)
  have hAddSub : ∀ (m n : Nat), m ≤ n → m + (n - m) = n := by
    intro m; induction m with | zero => intro n _; rw [Nat.zero_add, Nat.sub_zero] | succ m0 ih => intro n hle; cases n with | zero => exact nomatch hle | succ n0 => rw [Nat.succ_sub_succ_eq_sub n0 m0, Nat.succ_add]; exact congrArg Nat.succ (ih n0 (Nat.le_of_succ_le_succ hle))
  have hDivAddMod : ∀ (d : Nat), 0 < d → ∀ (n : Nat), d * (n / d) + n % d = n := by
    intro d hd n
    have hFuel : ∀ (fuel x : Nat), x ≤ fuel → d * (x / d) + x % d = x := by
      intro fuel; induction fuel with
      | zero => intro x hx; have hLt : x < d := Nat.le_trans (Nat.succ_le_succ hx) hd; rw [Nat.div_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)), Nat.mod_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)), Nat.mul_zero, Nat.zero_add]
      | succ f ih =>
        intro x hx; cases Nat.lt_or_ge x d with
        | inl hLt => rw [Nat.div_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)), Nat.mod_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)), Nat.mul_zero, Nat.zero_add]
        | inr hGe =>
          have hSubLe : x - d ≤ f := by cases x with | zero => exact nomatch (Nat.le_trans hd hGe) | succ x0 => cases d with | zero => exact nomatch hd | succ d0 => rw [Nat.succ_sub_succ_eq_sub x0 d0]; exact Nat.le_trans (Nat.sub_le x0 d0) (Nat.le_of_succ_le_succ hx)
          rw [Nat.div_eq, if_pos ⟨hd, hGe⟩, Nat.mod_eq, if_pos ⟨hd, hGe⟩, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm d ((x - d) % d), ← Nat.add_assoc, ih (x - d) hSubLe, Nat.add_comm (x - d) d]; exact hAddSub d x hGe
    exact hFuel n n (Nat.le_refl n)
  have hEuclidUniq : ∀ (d q1 r1 q2 r2 : Nat), d * q1 + r1 = d * q2 + r2 → r1 < d → r2 < d → q1 = q2 ∧ r1 = r2 := fun d q1 r1 q2 r2 hEq hr1 hr2 => by
    have hq : q1 = q2 := by
      cases Nat.lt_trichotomy q1 q2 with
      | inl hlt =>
        have h2 : d * q1 + r1 < d * (q1 + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left hr1 _
        exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_of_eq hEq.symm) (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left d hlt))))
      | inr hge =>
        cases hge with
        | inl heq => exact heq
        | inr hgt =>
          have h2 : d * q2 + r2 < d * (q2 + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left hr2 _
          exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_of_eq hEq) (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left d hgt))))
    exact ⟨hq, hAddLeftCancel (hq ▸ hEq)⟩
  have hDigitDecode : ∀ d : Nat, d < 10 → decodeDecDigitChar (Nat.digitChar d) = some d := fun d hd => by
    cases d with | zero => rfl | succ d => cases d with | zero => rfl | succ d => cases d with | zero => rfl | succ d =>
    cases d with | zero => rfl | succ d => cases d with | zero => rfl | succ d => cases d with | zero => rfl | succ d =>
    cases d with | zero => rfl | succ d => cases d with | zero => rfl | succ d => cases d with | zero => rfl | succ d =>
    cases d with | zero => rfl | succ d => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 10 d) hd)
  have hDiv10AddMod : ∀ n : Nat, (n / 10) * 10 + n % 10 = n := fun n => by have h := hDivAddMod 10 (by decide) n; rw [Nat.mul_comm] at h; exact h
  have hDiv10Lt : ∀ n q : Nat, n / 10 = q + 1 → n / 10 < n := fun n q hq => by
    have hPos : 0 < n / 10 := by rw [hq]; exact Nat.zero_lt_succ q
    have h1 : n / 10 + 1 ≤ (n / 10) * 2 := by rw [Nat.mul_two]; exact Nat.add_le_add_left hPos _
    exact Nat.lt_of_lt_of_le (Nat.le_trans h1 (Nat.mul_le_mul_left (n / 10) (by decide : 2 ≤ 10))) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (hDiv10AddMod n)))
  have hCore : ∀ (fuel n : Nat) (ds : List Char), n < fuel →
      parseNatDecBigEndianGo 0 (Nat.toDigitsCore 10 fuel n ds) = parseNatDecBigEndianGo n ds ∧
      ∃ d rest, d < 10 ∧ Nat.toDigitsCore 10 fuel n ds = Nat.digitChar d :: rest := by
    intro fuel; induction fuel with
    | zero => intro _ _ h; exact nomatch h
    | succ fuel' ih =>
      intro n ds hLt
      change parseNatDecBigEndianGo 0 (if n / 10 = 0 then (n % 10).digitChar :: ds else Nat.toDigitsCore 10 fuel' (n / 10) ((n % 10).digitChar :: ds)) = parseNatDecBigEndianGo n ds ∧
        ∃ d rest, d < 10 ∧ (if n / 10 = 0 then (n % 10).digitChar :: ds else Nat.toDigitsCore 10 fuel' (n / 10) ((n % 10).digitChar :: ds)) = Nat.digitChar d :: rest
      have hModLt : n % 10 < 10 := Nat.mod_lt n (by decide); have hDec := hDigitDecode (n % 10) hModLt
      cases hQ : n / 10 with
      | zero =>
        rw [if_pos rfl]; have hEqMod : n % 10 = n := by have h := hDiv10AddMod n; rw [hQ, Nat.zero_mul, Nat.zero_add] at h; exact h
        refine ⟨?_, n % 10, ds, hModLt, rfl⟩; dsimp only [parseNatDecBigEndianGo]; rw [hDec]; dsimp only; rw [Nat.zero_add, hEqMod]
      | succ q =>
        rw [if_neg Nat.noConfusion]; have hQLtFuel : n / 10 < fuel' := Nat.lt_of_lt_of_le (hDiv10Lt n q hQ) (Nat.le_of_lt_succ hLt)
        rw [← hQ]; have ⟨hRecParse, hRecHead⟩ := ih (n / 10) ((n % 10).digitChar :: ds) hQLtFuel
        refine ⟨?_, hRecHead⟩; rw [hRecParse]; dsimp only [parseNatDecBigEndianGo]; rw [hDec]; dsimp only; rw [hDiv10AddMod n]
  have hMulDivMod : ∀ k : Nat, ((k + 1) * 1000) / 1000 = k + 1 ∧ ((k + 1) * 1000) % 1000 = 0 := fun k => by
    have hEq : 1000 * (((k + 1) * 1000) / 1000) + ((k + 1) * 1000) % 1000 = 1000 * (k + 1) + 0 := by rw [hDivAddMod 1000 (by decide), Nat.mul_comm]; rfl
    exact hEuclidUniq 1000 _ _ _ _ hEq (Nat.mod_lt _ (by decide)) (by decide)
  have hParseDigitHead : ∀ (d : Nat) (rest : List Char), d < 10 →
      parseGerberFs46Coord (String.mk (Nat.digitChar d :: rest)) =
        match parseNatDecBigEndianGo 0 (Nat.digitChar d :: rest) with | some n => if n % 1000 == 0 then some (Int.ofNat (n / 1000)) else none | none => none := fun d rest hd => by
    cases d with | zero => rfl | succ d => cases d with | zero => rfl | succ d => cases d with | zero => rfl | succ d =>
    cases d with | zero => rfl | succ d => cases d with | zero => rfl | succ d => cases d with | zero => rfl | succ d =>
    cases d with | zero => rfl | succ d => cases d with | zero => rfl | succ d => cases d with | zero => rfl | succ d =>
    cases d with | zero => rfl | succ d => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 10 d) hd)
  cases x with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ k =>
      have ⟨hParse, d, rest, hd, hCons⟩ := hCore ((k + 1) * 1000 + 1) ((k + 1) * 1000) [] (Nat.lt_succ_self _)
      change parseGerberFs46Coord (String.mk (Nat.toDigitsCore 10 ((k + 1) * 1000 + 1) ((k + 1) * 1000) [])) = some (Int.ofNat (k + 1))
      rw [hCons] at hParse ⊢; rw [hParseDigitHead d rest hd, hParse]; dsimp only [parseNatDecBigEndianGo]; rw [(hMulDivMod k).2, (hMulDivMod k).1]; rfl
  | negSucc k =>
    have ⟨hParse, _⟩ := hCore ((k + 1) * 1000 + 1) ((k + 1) * 1000) [] (Nat.lt_succ_self _)
    have hNegHead : ∀ (rest : List Char), parseGerberFs46Coord (String.mk ('-' :: rest)) =
        match parseNatDecBigEndianGo 0 rest with | some n => if n % 1000 == 0 && n > 0 then some (Int.negOfNat (n / 1000)) else none | none => none := fun _ => rfl
    change parseGerberFs46Coord (String.mk ('-' :: Nat.toDigitsCore 10 ((k + 1) * 1000 + 1) ((k + 1) * 1000) [])) = some (Int.negSucc k)
    rw [hNegHead, hParse]; dsimp only [parseNatDecBigEndianGo]; rw [(hMulDivMod k).2, (hMulDivMod k).1]
    have hDecPos : ∀ n : Nat, 0 < n → decide (n > 0) = true := fun n hn => by
      change (Decidable.casesOn (Nat.decLt 0 n) (fun _ => false) (fun _ => true)) = true
      cases Nat.decLt 0 n with | isTrue _ => rfl | isFalse h => exact False.elim (h hn)
    rw [hDecPos ((k + 1) * 1000) (Nat.mul_pos (Nat.zero_lt_succ k) (by decide))]; rfl

/-- Direct injectivity of Gerber `%FSLAX46Y46*%` coordinate serialization on all of `Int` (`0` axioms). -/
theorem emitGerberFs46Coord_injective {x y : Int}
    (hEq : emitGerberFs46Coord x = emitGerberFs46Coord y) : x = y := by
  have h := congrArg parseGerberFs46Coord hEq
  rw [parseGerberFs46Coord_emitGerberFs46Coord_roundtrip x, parseGerberFs46Coord_emitGerberFs46Coord_roundtrip y] at h
  exact Option.some.inj h

/-!
## Order-Theoretic / Thin-Preorder Functorial Certificates (TKP-CAT18 – TKP-CAT21)

Four zero-axiom **order-theoretic / thin-preorder functorial certificates** (where `equiv := fun _ _ => True`,
i.e., `Prop`-valued / thin hom-sets) over `FieldLean.Core.UCategory` / `OppositeUCat` / `UFunctor` /
`UNatTrans` / `UIso` / `UCatEquiv` cleanly organizing our four compiler bridges (note: the genuinely
non-thin Setoid categorical theory with non-trivial morphism equivalence relations, `TKP-CAT22`–`25`,
lives in `TurnkeyPcbaNonThinCategoricalTheory.lean`):
1. **TKP-CAT18 (`excisedPour_corridor_groupoid_uCatEquiv_terminal`):** Order-theoretic / thin-groupoid
   functorial certificate expressing split-ground connectivity as a thin equivalence
   `ExcisedPourCorridorUCat b hConn ≃ TerminalUnitUCat` to the terminal star-ground category `1`.
2. **TKP-CAT19 (`kharitonov_2corner_margin_contravariant_uFunctor_and_stability_iff`):**
   Order-theoretic / thin-poset contravariant functorial certificate
   `(QuarticIntervalBoxUCat F)ᵒᵖ ⥤ PairMinOrderUCat F` packaging constructive Yoneda tolerance-tightening
   stability transfer (`B₁ ⊆ B₂ ⇒ μ(B₂) ≤ μ(B₁)`) with ZERO `DecidableLE` and ZERO `Classical.choice`.
3. **TKP-CAT20 (`checkLagrangianDualCertifiedBool_induces_uIso_and_global_opt`):**
   Order-theoretic / thin-preorder functorial certificate (`DualSplitUCat fees d ⥤ NatLeUCat`, weak-duality
   natural transformation `weakDualityUNatTrans : D_C ⟹ P_C`, and zero-gap `UIso NatLeUCat`) packaging
   linear-time `O(∑_i |C_i|)` Lagrangian global optimality.
4. **TKP-CAT21 (`stageExtension_coslice_cone_pruning_sound`):**
   Order-theoretic / thin-preorder functorial certificate over the reachability preorder
   `StageExtensionUCat cat` (`permanentCoreCostUFunctor : StageExtensionUCat cat ⥤ NatLeUCat`) packaging
   multi-stage coslice-cone Branch-and-Bound pruning soundness at every depth `0 ≤ t < d`.
-/

/-- Shared preorder `UCategory` `(Nat, ≤)` (`0` axioms). -/
def NatLeUCat : _root_.FieldLean.Core.UCategory.{0, 0} Nat where
  Hom         := fun m n => PLift (m ≤ n)
  equiv       := fun _ _ => True
  id          := fun _ => ⟨Nat.le_refl _⟩
  comp        := fun f g => ⟨Nat.le_trans f.down g.down⟩
  equiv_refl  := fun _ => trivial
  equiv_symm  := fun _ => trivial
  equiv_trans := fun _ _ => trivial
  comp_congr  := fun _ _ => trivial
  id_comp     := fun _ => trivial
  comp_id     := fun _ => trivial
  assoc       := fun _ _ _ => trivial

/-- Terminal ideal star-ground category `1` (`0` axioms). -/
def TerminalUnitUCat : _root_.FieldLean.Core.UCategory.{0, 0} Unit where
  Hom         := fun _ _ => Unit
  equiv       := fun _ _ => True
  id          := fun _ => ()
  comp        := fun _ _ => ()
  equiv_refl  := fun _ => trivial
  equiv_symm  := fun _ => trivial
  equiv_trans := fun _ _ => trivial
  comp_congr  := fun _ _ => trivial
  id_comp     := fun _ => trivial
  comp_id     := fun _ => trivial
  assoc       := fun _ _ _ => trivial

/-- Bottom-layer `GND` contact object on a routed PCBA board `b`. -/
abbrev GndContactObj (b : RoutedPcbaBoard) : Type :=
  { p : Int × Int × Box2DUm // p ∈ gndBotContactPoints b }

/-- **Excised-Pour Copper-Corridor Thin Groupoid (`ExcisedPourCorridorUCat`)**:
    Objects are bottom-layer `GND` vias and THT barrels on `b`; morphisms `g₁ ⟶ g₂` witness an
    unobstructed contiguous copper rectangle chain strictly inside `pourBox \ ⋃(antipads ∪ M3 holes)`
    connecting `g₁` to `g₂`, identified up to equipotential DC-return equivalence (`0` axioms). -/
def ExcisedPourCorridorUCat (b : RoutedPcbaBoard)
    (hConn : checkExcisedGndPourConnectivityBool b = true) :
    _root_.FieldLean.Core.UCategory.{0, 0} (GndContactObj b) where
  Hom := fun g1 g2 =>
    PLift (∃ chain, ExcisedPourCorridorPath b.gndPour.pourBox (excisedPourObstacles b) g1.1.2.2 g2.1.2.2 chain)
  equiv := fun _ _ => True
  id := fun g => ⟨checkExcisedGndPourConnectivityBool_certifies_path_connected b hConn g.1 g.1 g.2 g.2⟩
  comp := fun {g1 _ g3} _ _ =>
    ⟨checkExcisedGndPourConnectivityBool_certifies_path_connected b hConn g1.1 g3.1 g1.2 g3.2⟩
  equiv_refl  := fun _ => trivial
  equiv_symm  := fun _ => trivial
  equiv_trans := fun _ _ => trivial
  comp_congr  := fun _ _ => trivial
  id_comp     := fun _ => trivial
  comp_id     := fun _ => trivial
  assoc       := fun _ _ _ => trivial

/-- **Order-Theoretic / Thin-Preorder Functorial Certificate TKP-CAT18 (`excisedPour_corridor_groupoid_uCatEquiv_terminal`)**:
    Thin-groupoid (`equiv := True`) categorical packaging of split-ground connectivity (`0` axioms;
    genuinely non-thin Setoid categorical theory `TKP-CAT22`–`25` lives in
    `TurnkeyPcbaNonThinCategoricalTheory.lean`):
    Whenever `checkExcisedGndPourConnectivityBool b = true`,
    1. Every pair of bottom-layer `GND` contacts `(g₁, g₂)` is isomorphic (`UIso`) in the thin groupoid
       `ExcisedPourCorridorUCat b hConn`, AND
    2. Given any anchor `GND` contact `g₀ : GndContactObj b`, the grounding collapse functor induces
       a constructive thin-category equivalence
       `UCatEquiv (ExcisedPourCorridorUCat b hConn) TerminalUnitUCat`! -/
def excisedPour_corridor_groupoid_uCatEquiv_terminal
    (b : RoutedPcbaBoard) (hConn : checkExcisedGndPourConnectivityBool b = true)
    (g0 : GndContactObj b) :
    (∀ g1 g2 : GndContactObj b,
      _root_.FieldLean.Core.UIso (ExcisedPourCorridorUCat b hConn) g1 g2) ×
    _root_.FieldLean.Core.UCatEquiv (ExcisedPourCorridorUCat b hConn) TerminalUnitUCat :=
  let C := ExcisedPourCorridorUCat b hConn
  let mkHom : ∀ g1 g2 : GndContactObj b, C.Hom g1 g2 := fun g1 g2 =>
    ⟨checkExcisedGndPourConnectivityBool_certifies_path_connected b hConn g1.1 g2.1 g1.2 g2.2⟩
  let allIso : ∀ g1 g2 : GndContactObj b, _root_.FieldLean.Core.UIso C g1 g2 := fun g1 g2 =>
    { hom := mkHom g1 g2
      inv := mkHom g2 g1
      hom_inv_id := trivial
      inv_hom_id := trivial }
  let F : _root_.FieldLean.Core.UFunctor C TerminalUnitUCat :=
    { obj := fun _ => ()
      map := fun _ => ()
      map_congr := fun _ => trivial
      map_id := fun _ => trivial
      map_comp := fun _ _ => trivial }
  let G : _root_.FieldLean.Core.UFunctor TerminalUnitUCat C :=
    { obj := fun _ => g0
      map := fun _ => C.id g0
      map_congr := fun _ => trivial
      map_id := fun _ => trivial
      map_comp := fun _ _ => trivial }
  let eqv : _root_.FieldLean.Core.UCatEquiv C TerminalUnitUCat :=
    { functor := F
      inverse := G
      unitIso :=
        { fwd := { app := fun g => mkHom g g0, naturality := fun _ => trivial }
          bwd := { app := fun g => mkHom g0 g, naturality := fun _ => trivial }
          fwd_bwd := fun _ => trivial
          bwd_fwd := fun _ => trivial }
      counitIso :=
        { fwd := { app := fun _ => (), naturality := fun _ => trivial }
          bwd := { app := fun _ => (), naturality := fun _ => trivial }
          fwd_bwd := fun _ => trivial
          bwd_fwd := fun _ => trivial } }
  (allIso, eqv)

/-- Live compiler bridge from `checkBoardProofBasedPhysicsBool` directly to the star-ground
    categorical equivalence `ExcisedPourCorridorUCat b ≃ TerminalUnitUCat` (`0` axioms). -/
def checkBoardProofBasedPhysicsBool_induces_starGround_uCatEquiv
    (sys : SystemGraphSpec) (b : RoutedPcbaBoard)
    (hPhys : checkBoardProofBasedPhysicsBool sys b = true)
    (g0 : GndContactObj b) :
    let hConn : checkExcisedGndPourConnectivityBool b = true := by
      have hAnd : ∀ {x y : Bool}, (x && y) = true → x = true ∧ y = true := fun {x y} h => by
        cases x with | false => exact nomatch h | true => exact ⟨rfl, h⟩
      unfold checkBoardProofBasedPhysicsBool at hPhys
      exact (hAnd (hAnd (hAnd hPhys).1).1).2
    _root_.FieldLean.Core.UCatEquiv (ExcisedPourCorridorUCat b hConn) TerminalUnitUCat :=
  (excisedPour_corridor_groupoid_uCatEquiv_terminal b _ g0).2

/-- 5D positive-interval quartic coefficient tolerance hypercube over `[OrderedField F]`. -/
structure QuarticIntervalBox (F : Type u) [OrderedField F] where
  I0 : PosInterval F
  I1 : PosInterval F
  I2 : PosInterval F
  I3 : PosInterval F
  I4 : PosInterval F

/-- Tolerance-tightening inclusion `B₁ ⊆ B₂` of 5D quartic coefficient hypercubes. -/
def QuarticBoxSubset {F : Type u} [OrderedField F] (B1 B2 : QuarticIntervalBox F) : Prop :=
  (B2.I0.lo ≤ B1.I0.lo ∧ B1.I0.hi ≤ B2.I0.hi) ∧
  (B2.I1.lo ≤ B1.I1.lo ∧ B1.I1.hi ≤ B2.I1.hi) ∧
  (B2.I2.lo ≤ B1.I2.lo ∧ B1.I2.hi ≤ B2.I2.hi) ∧
  (B2.I3.lo ≤ B1.I3.lo ∧ B1.I3.hi ≤ B2.I3.hi) ∧
  (B2.I4.lo ≤ B1.I4.lo ∧ B1.I4.hi ≤ B2.I4.hi)

/-- Poset `UCategory` of 5D quartic tolerance hypercubes ordered by inclusion `B₁ ⊆ B₂` (`0` axioms). -/
def QuarticIntervalBoxUCat (F : Type u) [OrderedField F] :
    _root_.FieldLean.Core.UCategory.{u, 0} (QuarticIntervalBox F) where
  Hom := fun B1 B2 => PLift (QuarticBoxSubset B1 B2)
  equiv := fun _ _ => True
  id := fun _ =>
    ⟨⟨⟨le_refl _, le_refl _⟩, ⟨le_refl _, le_refl _⟩, ⟨le_refl _, le_refl _⟩,
      ⟨le_refl _, le_refl _⟩, ⟨le_refl _, le_refl _⟩⟩⟩
  comp := fun f g =>
    ⟨⟨⟨_root_.AxiomaticCircuits.hyst_le_trans g.down.1.1 f.down.1.1,
       _root_.AxiomaticCircuits.hyst_le_trans f.down.1.2 g.down.1.2⟩,
      ⟨_root_.AxiomaticCircuits.hyst_le_trans g.down.2.1.1 f.down.2.1.1,
       _root_.AxiomaticCircuits.hyst_le_trans f.down.2.1.2 g.down.2.1.2⟩,
      ⟨_root_.AxiomaticCircuits.hyst_le_trans g.down.2.2.1.1 f.down.2.2.1.1,
       _root_.AxiomaticCircuits.hyst_le_trans f.down.2.2.1.2 g.down.2.2.1.2⟩,
      ⟨_root_.AxiomaticCircuits.hyst_le_trans g.down.2.2.2.1.1 f.down.2.2.2.1.1,
       _root_.AxiomaticCircuits.hyst_le_trans f.down.2.2.2.1.2 g.down.2.2.2.1.2⟩,
      ⟨_root_.AxiomaticCircuits.hyst_le_trans g.down.2.2.2.2.1 f.down.2.2.2.2.1,
       _root_.AxiomaticCircuits.hyst_le_trans f.down.2.2.2.2.2 g.down.2.2.2.2.2⟩⟩⟩
  equiv_refl  := fun _ => trivial
  equiv_symm  := fun _ => trivial
  equiv_trans := fun _ _ => trivial
  comp_congr  := fun _ _ => trivial
  id_comp     := fun _ => trivial
  comp_id     := fun _ => trivial
  assoc       := fun _ _ _ => trivial

/-- Constructive Yoneda lower-bound cone `UCategory` on `F × F` (`min(x₁, y₁) ≤ min(x₂, y₂)` with
    ZERO `DecidableLE` and ZERO `Classical.choice`, `0` axioms). -/
def PairMinOrderUCat (F : Type u) [OrderedField F] :
    _root_.FieldLean.Core.UCategory.{u, 0} (F × F) where
  Hom := fun p q => PLift (∀ m : F, m ≤ p.1 → m ≤ p.2 → m ≤ q.1 ∧ m ≤ q.2)
  equiv := fun _ _ => True
  id := fun _ => ⟨fun _ h1 h2 => ⟨h1, h2⟩⟩
  comp := fun f g => ⟨fun m h1 h2 => let ⟨a, b⟩ := f.down m h1 h2; g.down m a b⟩
  equiv_refl  := fun _ => trivial
  equiv_symm  := fun _ => trivial
  equiv_trans := fun _ _ => trivial
  comp_congr  := fun _ _ => trivial
  id_comp     := fun _ => trivial
  comp_id     := fun _ => trivial
  assoc       := fun _ _ _ => trivial

/-- **Contravariant 2-Kharitonov Normalized-Margin Functor (`kharitonov2CornerMarginUFunctor`)**:
    Maps every 5D quartic tolerance box `B` to its normalized 2-corner concave-quadratic margins
    `(g_B(I₁⁻/I₃⁺), g_B(I₁⁺/I₃⁻))` where `g_B(r) = -I₄⁺ r² + I₂⁻ r - I₀⁺`, and maps every
    tolerance-tightening morphism `B₁ ⊆ B₂` (in `(QuarticIntervalBoxUCat F)ᵒᵖ`) to a constructive
    Yoneda lower-bound proof that tightening tolerances can ONLY INCREASE the stability margin
    (`∀ m, m ≤ g_{B₂}(K₂, K₃) → m ≤ g_{B₁}(K₂, K₃)`, `0` axioms)! -/
def kharitonov2CornerMarginUFunctor (F : Type u) [OrderedField F] :
    _root_.FieldLean.Core.UFunctor
      (_root_.FieldLean.Core.OppositeUCat (QuarticIntervalBoxUCat F))
      (PairMinOrderUCat F) where
  obj := fun B =>
    (concaveQuadEval B.I4.hi B.I2.lo (-B.I0.hi) (B.I1.lo / B.I3.hi),
     concaveQuadEval B.I4.hi B.I2.lo (-B.I0.hi) (B.I1.hi / B.I3.lo))
  map := fun {B2 B1} f => ⟨by
    have hSub : QuarticBoxSubset B1 B2 := f.down
    have hMulLe : ∀ {p q r s : F}, (0 : F) ≤ q → (0 : F) ≤ r → p ≤ q → r ≤ s → p * r ≤ q * s :=
      fun hq hr hpq hrs =>
        _root_.AxiomaticCircuits.hyst_le_trans
          (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hpq hr)
          (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left hq hrs)
    have hNegLe : ∀ {u v : F}, u ≤ v → -v ≤ -u := fun {u v} h => by
      have h1 := _root_.AxiomaticCircuits.hyst_add_le_add h (le_refl (-u + -v))
      rw [add_comm (-u) (-v), ← add_assoc u (-v) (-u), add_comm u (-v),
          add_assoc (-v) u (-u), add_neg_cancel, add_zero,
          ← add_assoc v (-v) (-u), add_neg_cancel, zero_add] at h1
      exact h1
    have hRLo2Le1 : B2.I1.lo / B2.I3.hi ≤ B1.I1.lo / B1.I3.hi := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact hMulLe (le_of_lt B1.I1.hPos) (le_of_lt (inv_pos B2.I3.hi_pos)) hSub.2.1.1
        (_root_.AxiomaticCircuits.shared_138_inv_le_inv_of_pos B1.I3.hi_pos hSub.2.2.2.1.2)
    have hR1LoLeHi : B1.I1.lo / B1.I3.hi ≤ B1.I1.hi / B1.I3.lo := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact hMulLe (le_of_lt B1.I1.hi_pos) (le_of_lt (inv_pos B1.I3.hi_pos)) B1.I1.hLe
        (_root_.AxiomaticCircuits.shared_138_inv_le_inv_of_pos B1.I3.hPos B1.I3.hLe)
    have hRHi1Le2 : B1.I1.hi / B1.I3.lo ≤ B2.I1.hi / B2.I3.lo := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact hMulLe (le_of_lt B2.I1.hi_pos) (le_of_lt (inv_pos B1.I3.hPos)) hSub.2.1.2
        (_root_.AxiomaticCircuits.shared_138_inv_le_inv_of_pos B2.I3.hPos hSub.2.2.2.1.1)
    have hQuadMono : ∀ r : F, (0 : F) ≤ r →
        concaveQuadEval B2.I4.hi B2.I2.lo (-B2.I0.hi) r ≤
        concaveQuadEval B1.I4.hi B1.I2.lo (-B1.I0.hi) r := by
      intro r hr
      unfold concaveQuadEval
      have h1 : -(B2.I4.hi * (r * r)) ≤ -(B1.I4.hi * (r * r)) :=
        hNegLe (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hSub.2.2.2.2.2 (_root_.AxiomaticCircuits.sq_nonneg r))
      have h2 : B2.I2.lo * r ≤ B1.I2.lo * r :=
        _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hSub.2.2.1.1 hr
      have h3 : -B2.I0.hi ≤ -B1.I0.hi := hNegLe hSub.1.2
      exact _root_.AxiomaticCircuits.hyst_add_le_add (_root_.AxiomaticCircuits.hyst_add_le_add h1 h2) h3
    intro m hmLo hmHi
    have hAt1Lo : m ≤ concaveQuadEval B2.I4.hi B2.I2.lo (-B2.I0.hi) (B1.I1.lo / B1.I3.hi) :=
      (orderedField_concave_quadratic_vertex_min B2.I4.hi B2.I2.lo (-B2.I0.hi)
        (B2.I1.lo / B2.I3.hi) (B2.I1.hi / B2.I3.lo) (B1.I1.lo / B1.I3.hi)).2.1
        (le_of_lt B2.I4.hi_pos) hRLo2Le1 (_root_.AxiomaticCircuits.hyst_le_trans hR1LoLeHi hRHi1Le2)
        m hmLo hmHi
    have hAt1Hi : m ≤ concaveQuadEval B2.I4.hi B2.I2.lo (-B2.I0.hi) (B1.I1.hi / B1.I3.lo) :=
      (orderedField_concave_quadratic_vertex_min B2.I4.hi B2.I2.lo (-B2.I0.hi)
        (B2.I1.lo / B2.I3.hi) (B2.I1.hi / B2.I3.lo) (B1.I1.hi / B1.I3.lo)).2.1
        (le_of_lt B2.I4.hi_pos) (_root_.AxiomaticCircuits.hyst_le_trans hRLo2Le1 hR1LoLeHi) hRHi1Le2
        m hmLo hmHi
    have hR1LoNonneg : (0 : F) ≤ B1.I1.lo / B1.I3.hi := by
      rw [div_eq_mul_inv]; exact mul_nonneg (le_of_lt B1.I1.hPos) (le_of_lt (inv_pos B1.I3.hi_pos))
    have hR1HiNonneg : (0 : F) ≤ B1.I1.hi / B1.I3.lo := by
      rw [div_eq_mul_inv]; exact mul_nonneg (le_of_lt B1.I1.hi_pos) (le_of_lt (inv_pos B1.I3.hPos))
    exact ⟨_root_.AxiomaticCircuits.hyst_le_trans hAt1Lo (hQuadMono _ hR1LoNonneg),
           _root_.AxiomaticCircuits.hyst_le_trans hAt1Hi (hQuadMono _ hR1HiNonneg)⟩⟩
  map_congr := fun _ => trivial
  map_id := fun _ => trivial
  map_comp := fun _ _ => trivial

/-- **Order-Theoretic / Thin-Preorder Functorial Certificate TKP-CAT19 (`kharitonov_2corner_margin_contravariant_uFunctor_and_stability_iff`)**:
    Thin-poset contravariant functorial packaging (`(QuarticIntervalBoxUCat F)ᵒᵖ ⥤ PairMinOrderUCat F`,
    `equiv := True`, `0` axioms; genuinely non-thin Setoid categorical theory `TKP-CAT22`–`25` lives in
    `TurnkeyPcbaNonThinCategoricalTheory.lean`) over ANY `[OrderedField F]`:
    1. **Exact Positive-Fiber Stability Characterization:** A 5D tolerance hypercube `B` is globally
       4th-order Routh–Hurwitz stable (`Δ₂ > 0 ∧ Δ₃ > 0` for all `a_k ∈ I_k`) **if and only if** both
       components of `(kharitonov2CornerMarginUFunctor F).obj B` are strictly positive.
    2. **Order-Theoretic Tolerance-Tightening Stability Transfer:** For ANY inclusion `B₁ ⊆ B₂` (e.g.
       upgrading 5% passives to 1% passives or tighter op-amp GBW), stability of `B₂` transfers
       functorially via `(kharitonov2CornerMarginUFunctor F).map` to stability of `B₁` with
       non-decreasing worst-case stability margin! -/
theorem kharitonov_2corner_margin_contravariant_uFunctor_and_stability_iff
    {F : Type u} [OrderedField F] (B : QuarticIntervalBox F) :
    ((0 : F) < ((kharitonov2CornerMarginUFunctor F).obj B).1 ∧
     (0 : F) < ((kharitonov2CornerMarginUFunctor F).obj B).2 ↔
     ∀ a0 a1 a2 a3 a4 : F, B.I0.mem a0 → B.I1.mem a1 → B.I2.mem a2 → B.I3.mem a3 → B.I4.mem a4 →
       (0 : F) < routhHurwitzCubicDet a0 a1 a2 a3 ∧
       (0 : F) < routhHurwitzQuarticDet a0 a1 a2 a3 a4) ∧
    (∀ (B1 : QuarticIntervalBox F), QuarticBoxSubset B1 B →
      ∀ m : F, (0 : F) < m →
        m ≤ ((kharitonov2CornerMarginUFunctor F).obj B).1 →
        m ≤ ((kharitonov2CornerMarginUFunctor F).obj B).2 →
        m ≤ ((kharitonov2CornerMarginUFunctor F).obj B1).1 ∧
        m ≤ ((kharitonov2CornerMarginUFunctor F).obj B1).2 ∧
        ∀ a0 a1 a2 a3 a4 : F, B1.I0.mem a0 → B1.I1.mem a1 → B1.I2.mem a2 → B1.I3.mem a3 → B1.I4.mem a4 →
          (0 : F) < routhHurwitzCubicDet a0 a1 a2 a3 ∧
          (0 : F) < routhHurwitzQuarticDet a0 a1 a2 a3 a4) := by
  have hHomogPos : ∀ (B0 : QuarticIntervalBox F) (u v : F), (0 : F) < v →
      ((0 : F) < concaveQuadEval B0.I4.hi B0.I2.lo (-B0.I0.hi) (u / v) ↔
       (0 : F) < routhHurwitzQuarticDet B0.I0.hi u B0.I2.lo v B0.I4.hi) := by
    intro B0 u v hv
    have hVNe : v ≠ 0 := ne_of_gt hv
    have hV2Pos : (0 : F) < v * v := OrderedField.mul_pos hv hv
    have hHomog : routhHurwitzQuarticDet B0.I0.hi u B0.I2.lo v B0.I4.hi =
        (v * v) * concaveQuadEval B0.I4.hi B0.I2.lo (-B0.I0.hi) (u / v) := by
      unfold routhHurwitzQuarticDet concaveQuadEval
      rw [mul_add, mul_add, _root_.AxiomaticCircuits.shared_614_mul_neg,
          _root_.AxiomaticCircuits.shared_614_mul_neg]
      have hSq : (v * v) * (B0.I4.hi * ((u / v) * (u / v))) = (u * u) * B0.I4.hi := by
        rw [div_eq_mul_inv,
            ← mul_assoc (v * v) B0.I4.hi, mul_comm (v * v) B0.I4.hi, mul_assoc B0.I4.hi (v * v),
            mul_assoc v v ((u * inv v) * (u * inv v)),
            ← mul_assoc v (u * inv v) (u * inv v),
            mul_comm v (u * inv v), mul_assoc u (inv v) v,
            inv_mul_cancel hVNe, mul_one,
            mul_comm v (u * (u * inv v)), mul_assoc u (u * inv v) v,
            mul_assoc u (inv v) v, inv_mul_cancel hVNe, mul_one,
            mul_comm B0.I4.hi (u * u)]
      have hLin : (v * v) * (B0.I2.lo * (u / v)) = (u * B0.I2.lo) * v := by
        rw [div_eq_mul_inv, ← mul_assoc (v * v) B0.I2.lo, mul_comm (v * v) B0.I2.lo,
            mul_assoc B0.I2.lo (v * v), mul_assoc v v (u * inv v),
            ← mul_assoc v u (inv v), mul_comm v u, mul_assoc u v (inv v),
            mul_inv_cancel hVNe, mul_one, ← mul_assoc B0.I2.lo v u,
            mul_comm B0.I2.lo v, mul_assoc v B0.I2.lo u, mul_comm v (B0.I2.lo * u),
            mul_comm B0.I2.lo u]
      have hCst : (v * v) * B0.I0.hi = B0.I0.hi * (v * v) := mul_comm (v * v) B0.I0.hi
      rw [hSq, hLin, hCst, sub_eq_add_neg, sub_eq_add_neg,
          add_comm (-((u * u) * B0.I4.hi)) ((u * B0.I2.lo) * v),
          add_assoc ((u * B0.I2.lo) * v) (-((u * u) * B0.I4.hi)) (-(B0.I0.hi * (v * v))),
          add_comm (-((u * u) * B0.I4.hi)) (-(B0.I0.hi * (v * v))),
          ← add_assoc ((u * B0.I2.lo) * v) (-(B0.I0.hi * (v * v))) (-((u * u) * B0.I4.hi))]
    constructor
    · intro hQ; rw [hHomog]; exact OrderedField.mul_pos hV2Pos hQ
    · intro hD
      rw [hHomog] at hD
      have hM := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hD (inv_pos hV2Pos)
      rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt hV2Pos), one_mul] at hM
      exact hM
  have hIff : ∀ (B0 : QuarticIntervalBox F),
      ((0 : F) < ((kharitonov2CornerMarginUFunctor F).obj B0).1 ∧
       (0 : F) < ((kharitonov2CornerMarginUFunctor F).obj B0).2 ↔
       ∀ a0 a1 a2 a3 a4 : F, B0.I0.mem a0 → B0.I1.mem a1 → B0.I2.mem a2 → B0.I3.mem a3 → B0.I4.mem a4 →
         (0 : F) < routhHurwitzCubicDet a0 a1 a2 a3 ∧
         (0 : F) < routhHurwitzQuarticDet a0 a1 a2 a3 a4) := by
    intro B0
    refine Iff.trans ?_ (routhHurwitz_quartic_2corner_kharitonov_iff B0.I0 B0.I1 B0.I2 B0.I3 B0.I4).symm
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hHomogPos B0 B0.I1.lo B0.I3.hi B0.I3.hi_pos).1 h1,
                           (hHomogPos B0 B0.I1.hi B0.I3.lo B0.I3.hPos).1 h2⟩,
           fun ⟨h1, h2⟩ => ⟨(hHomogPos B0 B0.I1.lo B0.I3.hi B0.I3.hi_pos).2 h1,
                           (hHomogPos B0 B0.I1.hi B0.I3.lo B0.I3.hPos).2 h2⟩⟩
  refine ⟨hIff B, fun B1 hSub m hmPos hm1 hm2 => ?_⟩
  have ⟨hB1Lo, hB1Hi⟩ := ((kharitonov2CornerMarginUFunctor F).map (⟨hSub⟩ :
    (_root_.FieldLean.Core.OppositeUCat (QuarticIntervalBoxUCat F)).Hom B B1)).down m hm1 hm2
  have hLtOfLe : ∀ {x y z : F}, x < y → y ≤ z → x < z := fun hxy hyz =>
    match (OrderedField.le_def _ _).1 hyz with
    | .inl hlt => OrderedField.lt_trans hxy hlt
    | .inr heq => heq ▸ hxy
  exact ⟨hB1Lo, hB1Hi, (hIff B1).1 ⟨hLtOfLe hmPos hB1Lo, hLtOfLe hmPos hB1Hi⟩⟩

/-- Dual-feasible per-stage feeder-fee allocation object for `DualSplitUCat fees d`. -/
abbrev DualSplitObj (fees : List Nat) (d : Nat) : Type :=
  { w : List (List Nat) // w.length = d ∧ listNatPointwiseLe (sumWeightVecs w) fees }

/-- Category `DualSplitUCat fees d` of dual-feasible feeder allocations ordered by pointwise weight
    tightening (`∀ i, listNatPointwiseLe (Λ₁[i]) (Λ₂[i])`, `0` axioms). -/
def DualSplitUCat (fees : List Nat) (d : Nat) :
    _root_.FieldLean.Core.UCategory.{0, 0} (DualSplitObj fees d) where
  Hom := fun a b => PLift (∀ i, listNatPointwiseLe (a.1.getD i []) (b.1.getD i []))
  equiv := fun _ _ => True
  id := fun a => ⟨fun i => by
    have hRefl : ∀ l : List Nat, listNatPointwiseLe l l := by
      intro l; induction l with | nil => exact trivial | cons x xs ih => exact ⟨Nat.le_refl x, ih⟩
    exact hRefl (a.1.getD i [])⟩
  comp := fun f g => ⟨fun i => by
    have hTrans : ∀ (x y z : List Nat), listNatPointwiseLe x y → listNatPointwiseLe y z → listNatPointwiseLe x z := by
      intro x; induction x with
      | nil => intro _ _ _ _; exact trivial
      | cons a xs ih =>
        intro y z h1 h2; cases y with
        | nil =>
          cases z with
          | nil => exact ⟨h1.1, ih [] [] h1.2 h2⟩
          | cons c zs => exact ⟨h1.1.symm ▸ Nat.zero_le c, ih [] zs h1.2 trivial⟩
        | cons b ys =>
          cases z with
          | nil => exact ⟨Nat.eq_zero_of_le_zero (h2.1 ▸ h1.1), ih ys [] h1.2 h2.2⟩
          | cons c zs => exact ⟨Nat.le_trans h1.1 h2.1, ih ys zs h1.2 h2.2⟩
    exact hTrans _ _ _ (f.down i) (g.down i)⟩
  equiv_refl  := fun _ => trivial
  equiv_symm  := fun _ => trivial
  equiv_trans := fun _ _ => trivial
  comp_congr  := fun _ _ => trivial
  id_comp     := fun _ => trivial
  comp_id     := fun _ => trivial
  assoc       := fun _ _ _ => trivial

/-- **Self-Certified Dual-Envelope Functor (`dualEnvelopeUFunctor`)**:
    Maps every dual-feasible split `Λ ∈ DualSplitUCat fees Cs.length` to the exact executable
    decoupled Lagrangian lower bound `(sumDecoupledStageDualMinsOpt Λ.1 Cs).getD 0`, and maps
    every dual-budget increase `Λ₁ ≤ Λ₂` monotonically in `NatLeUCat` (`0` axioms)! -/
def dualEnvelopeUFunctor (fees : List Nat) (Cs : List (List TurnkeyCostVal))
    (hNonEmpty : ∀ C, C ∈ Cs → C ≠ []) :
    _root_.FieldLean.Core.UFunctor (DualSplitUCat fees Cs.length) NatLeUCat where
  obj := fun Λ => (sumDecoupledStageDualMinsOpt Λ.1 Cs).getD 0
  map := fun {Λ1 Λ2} hLe => ⟨by
    have hBleToLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
      intro m; induction m with
      | zero => intro n _; exact Nat.zero_le n
      | succ m0 ih => intro n h; cases n with | zero => exact nomatch h | succ n0 => exact Nat.succ_le_succ (ih n0 h)
    have hBleFalseGt : ∀ (m n : Nat), Nat.ble m n = false → n ≤ m := by
      intro m; induction m with
      | zero => intro n h; cases n <;> exact nomatch h
      | succ m0 ih => intro n h; cases n with | zero => exact Nat.zero_le _ | succ n0 => exact Nat.succ_le_succ (ih n0 h)
    have hFeeMono : ∀ (w1 w2 : List Nat) (m : SkuMask),
        listNatPointwiseLe w1 w2 → skuFeederFee w1 m ≤ skuFeederFee w2 m := by
      intro w1; induction w1 with
      | nil => intro w2 m _; cases m <;> exact Nat.zero_le _
      | cons x xs ih =>
        intro w2 m hW; cases w2 with
        | nil =>
          cases m with
          | nil => exact Nat.le_refl 0
          | cons b bs =>
            change (if b then x else 0) + skuFeederFee xs bs ≤ 0
            rw [hW.1]
            have hB0 : (if b then 0 else 0) = 0 := by cases b <;> rfl
            have hNilZ : skuFeederFee [] bs = 0 := by cases bs <;> rfl
            rw [hB0, Nat.zero_add, ← hNilZ]; exact ih [] bs hW.2
        | cons y ys =>
          cases m with
          | nil => exact Nat.le_refl 0
          | cons b bs =>
            change (if b then x else 0) + skuFeederFee xs bs ≤ (if b then y else 0) + skuFeederFee ys bs
            exact Nat.add_le_add (by cases b with | false => exact Nat.le_refl 0 | true => exact hW.1) (ih ys bs hW.2)
    have hMinAuxMono : ∀ (w1 w2 : List Nat) (cs : List TurnkeyCostVal) (b1 b2 : Nat),
        listNatPointwiseLe w1 w2 → b1 ≤ b2 →
        minStageDualCostAux w1 b1 cs ≤ minStageDualCostAux w2 b2 cs := by
      intro w1 w2 cs; induction cs with
      | nil => intro _ _ _ hb; exact hb
      | cons c rest ih =>
        intro b1 b2 hW hb
        have hVLe : turnkeyTotalMicroUsd w1 c ≤ turnkeyTotalMicroUsd w2 c :=
          Nat.add_le_add_left (hFeeMono w1 w2 c.activeSkus hW) c.unitMicroUsd
        dsimp only [minStageDualCostAux]
        cases h1 : Nat.ble (turnkeyTotalMicroUsd w1 c) b1 <;>
        cases h2 : Nat.ble (turnkeyTotalMicroUsd w2 c) b2
        · rw [if_neg Bool.noConfusion, if_neg Bool.noConfusion]; exact ih b1 b2 hW hb
        · rw [if_neg Bool.noConfusion, if_pos rfl]; exact ih b1 _ hW (Nat.le_trans (hBleFalseGt _ _ h1) hVLe)
        · rw [if_pos rfl, if_neg Bool.noConfusion]; exact ih _ b2 hW (Nat.le_trans (hBleToLe _ _ h1) hb)
        · rw [if_pos rfl, if_pos rfl]; exact ih _ _ hW hVLe
    have hSumMono : ∀ (ws1 ws2 : List (List Nat)) (cs : List (List TurnkeyCostVal)),
        ws1.length = cs.length → ws2.length = cs.length →
        (∀ C, C ∈ cs → C ≠ []) →
        (∀ i, listNatPointwiseLe (ws1.getD i []) (ws2.getD i [])) →
        ∃ m1 m2, sumDecoupledStageDualMinsOpt ws1 cs = some m1 ∧
                 sumDecoupledStageDualMinsOpt ws2 cs = some m2 ∧ m1 ≤ m2 := by
      intro ws1; induction ws1 with
      | nil =>
        intro ws2 cs hL1 hL2 _ _
        cases cs with
        | cons _ _ => exact nomatch hL1
        | nil =>
          cases ws2 with
          | cons _ _ => exact nomatch hL2
          | nil => exact ⟨0, 0, rfl, rfl, Nat.le_refl 0⟩
      | cons w1 r1 ih =>
        intro ws2 cs hL1 hL2 hNE hAllW
        cases cs with
        | nil => exact nomatch hL1
        | cons C Cs' =>
          cases ws2 with
          | nil => exact nomatch hL2
          | cons w2 r2 =>
            cases C with
            | nil => exact False.elim (hNE [] (.head Cs') rfl)
            | cons c0 cRest =>
              have ⟨m1, m2, hS1, hS2, hMLe⟩ := ih r2 Cs' (Nat.succ.inj hL1) (Nat.succ.inj hL2)
                (fun Z hZ => hNE Z (.tail _ hZ)) (fun i => hAllW (i + 1))
              have hW0 : listNatPointwiseLe w1 w2 := hAllW 0
              have hC0Le : turnkeyTotalMicroUsd w1 c0 ≤ turnkeyTotalMicroUsd w2 c0 :=
                Nat.add_le_add_left (hFeeMono w1 w2 c0.activeSkus hW0) c0.unitMicroUsd
              have hMinLe := hMinAuxMono w1 w2 cRest _ _ hW0 hC0Le
              refine ⟨_, _, ?_, ?_, Nat.add_le_add hMinLe hMLe⟩
              · dsimp only [sumDecoupledStageDualMinsOpt, evalStageDualMinOpt]; rw [hS1]
              · dsimp only [sumDecoupledStageDualMinsOpt, evalStageDualMinOpt]; rw [hS2]
    have ⟨m1, m2, hS1, hS2, hMLe⟩ := hSumMono Λ1.1 Λ2.1 Cs Λ1.2.1 Λ2.2.1 hNonEmpty hLe.down
    dsimp only
    rw [hS1, hS2]; exact hMLe⟩
  map_congr := fun _ => trivial
  map_id := fun _ => trivial
  map_comp := fun _ _ => trivial

/-- Constant coupled primal-cost functor on `DualSplitUCat fees Cs.length` (`0` axioms). -/
def primalCostUFunctor (fees : List Nat) (Cs : List (List TurnkeyCostVal))
    (tup : List TurnkeyCostVal) :
    _root_.FieldLean.Core.UFunctor (DualSplitUCat fees Cs.length) NatLeUCat where
  obj := fun _ => turnkeyTotalMicroUsd fees (combineCostList tup)
  map := fun _ => ⟨Nat.le_refl _⟩
  map_congr := fun _ => trivial
  map_id := fun _ => trivial
  map_comp := fun _ _ => trivial

/-- **Weak Lagrangian Duality Natural Transformation (`weakDualityUNatTrans`)**:
    For ANY feasible multi-stage candidate tuple `tup` (`TupleInStageCands tup Cs`), weak Lagrangian
    duality is a constructive natural transformation `dualEnvelopeUFunctor ⟹ primalCostUFunctor`
    (`0` axioms)! -/
def weakDualityUNatTrans (fees : List Nat) (Cs : List (List TurnkeyCostVal))
    (hNonEmpty : ∀ C, C ∈ Cs → C ≠ [])
    (tup : List TurnkeyCostVal) (hTupIn : TupleInStageCands tup Cs) :
    _root_.FieldLean.Core.UNatTrans
      (dualEnvelopeUFunctor fees Cs hNonEmpty)
      (primalCostUFunctor fees Cs tup) where
  app := fun Λ => ⟨by
    have hBleToLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
      intro m; induction m with
      | zero => intro n _; exact Nat.zero_le n
      | succ m0 ih => intro n h; cases n with | zero => exact nomatch h | succ n0 => exact Nat.succ_le_succ (ih n0 h)
    have hBleFalseGt : ∀ (m n : Nat), Nat.ble m n = false → n ≤ m := by
      intro m; induction m with
      | zero => intro n h; cases n <;> exact nomatch h
      | succ m0 ih => intro n h; cases n with | zero => exact Nat.zero_le _ | succ n0 => exact Nat.succ_le_succ (ih n0 h)
    have hMinAuxLe : ∀ (w : List Nat) (cs : List TurnkeyCostVal) (best : Nat),
        minStageDualCostAux w best cs ≤ best ∧
        ∀ c, c ∈ cs → minStageDualCostAux w best cs ≤ turnkeyTotalMicroUsd w c := by
      intro w cs; induction cs with
      | nil => intro best; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
      | cons c rest ih =>
        intro best; dsimp only [minStageDualCostAux]
        cases hB : Nat.ble (turnkeyTotalMicroUsd w c) best with
        | true =>
          rw [if_pos rfl]; have ⟨hC, hR⟩ := ih (turnkeyTotalMicroUsd w c)
          exact ⟨Nat.le_trans hC (hBleToLe _ _ hB), fun z hz => by cases hz with | head => exact hC | tail _ ht => exact hR z ht⟩
        | false =>
          rw [if_neg Bool.noConfusion]; have ⟨hB0, hR⟩ := ih best
          exact ⟨hB0, fun z hz => by cases hz with | head => exact Nat.le_trans hB0 (hBleFalseGt _ _ hB) | tail _ ht => exact hR z ht⟩
    have hSumLe : ∀ (ws : List (List Nat)) (cs : List (List TurnkeyCostVal)) (ts : List TurnkeyCostVal),
        ws.length = cs.length → TupleInStageCands ts cs →
        ∃ lb, sumDecoupledStageDualMinsOpt ws cs = some lb ∧ ws.length = ts.length ∧ lb ≤ dualStageCostSum ws ts := by
      intro ws; induction ws with
      | nil =>
        intro cs ts hL hIn
        cases cs with
        | cons _ _ => exact nomatch hL
        | nil => cases ts with | cons _ _ => exact nomatch hIn | nil => exact ⟨0, rfl, rfl, Nat.le_refl 0⟩
      | cons w r ih =>
        intro cs ts hL hIn
        cases cs with
        | nil => exact nomatch hL
        | cons C Cs' =>
          cases ts with
          | nil => exact nomatch hIn
          | cons t tRest =>
            cases C with
            | nil => exact nomatch hIn.1
            | cons c0 cRest =>
              have ⟨lbR, hSR, hLenR, hLeR⟩ := ih Cs' tRest (Nat.succ.inj hL) hIn.2
              have hHeadLe : minStageDualCostAux w (turnkeyTotalMicroUsd w c0) cRest ≤ turnkeyTotalMicroUsd w t := by
                cases hIn.1 with
                | head => exact (hMinAuxLe w cRest (turnkeyTotalMicroUsd w t)).1
                | tail _ ht => exact (hMinAuxLe w cRest (turnkeyTotalMicroUsd w c0)).2 t ht
              refine ⟨minStageDualCostAux w (turnkeyTotalMicroUsd w c0) cRest + lbR, ?_, congrArg Nat.succ hLenR, Nat.add_le_add hHeadLe hLeR⟩
              dsimp only [sumDecoupledStageDualMinsOpt, evalStageDualMinOpt]; rw [hSR]
    have ⟨lb, hSLb, hLenEq, hLbLe⟩ := hSumLe Λ.1 Cs tup Λ.2.1 hTupIn
    dsimp only [dualEnvelopeUFunctor, primalCostUFunctor]
    rw [hSLb]
    exact Nat.le_trans hLbLe ((submodular_feeder_primal_dual_gap_and_lagrangian_certificate fees Λ.1 Λ.2.2).1 tup hLenEq).2⟩
  naturality := fun _ => trivial

/-- **Order-Theoretic / Thin-Preorder Functorial Certificate TKP-CAT20 (`checkLagrangianDualCertifiedBool_induces_uIso_and_global_opt`)**:
    Thin-preorder (`DualSplitUCat ⥤ NatLeUCat`, `equiv := True`) functorial packaging of strong
    Lagrangian duality (`0` axioms; genuinely non-thin Setoid categorical theory `TKP-CAT22`–`25` lives
    in `TurnkeyPcbaNonThinCategoricalTheory.lean`):
    Whenever `checkLagrangianDualCertifiedBool fees Λ.1 Cs (turnkeyTotalMicroUsd fees (combineCostList witnessTup)) = true`
    for a feasible witness tuple `TupleInStageCands witnessTup Cs`:
    1. The weak-duality natural transformation component at `Λ` promotes to a constructive
       thin-preorder **Isomorphism** `UIso NatLeUCat (dualEnvelope.obj Λ) (primalCost.obj Λ)` (`dualLb = primalCost`), AND
    2. `witnessTup` is globally optimal across the ENTIRE exponential product `TupleInStageCands cand Cs`! -/
def checkLagrangianDualCertifiedBool_induces_uIso_and_global_opt
    (fees : List Nat) (Cs : List (List TurnkeyCostVal))
    (hNonEmpty : ∀ C, C ∈ Cs → C ≠ [])
    (Λ : DualSplitObj fees Cs.length)
    (witnessTup : List TurnkeyCostVal) (hWitIn : TupleInStageCands witnessTup Cs)
    (hCert : checkLagrangianDualCertifiedBool fees Λ.1 Cs
      (turnkeyTotalMicroUsd fees (combineCostList witnessTup)) = true) :
    _root_.FieldLean.Core.UIso NatLeUCat
      ((dualEnvelopeUFunctor fees Cs hNonEmpty).obj Λ)
      ((primalCostUFunctor fees Cs witnessTup).obj Λ) ×
    PLift (∀ cand : List TurnkeyCostVal, TupleInStageCands cand Cs →
      turnkeyTotalMicroUsd fees (combineCostList witnessTup) ≤
      turnkeyTotalMicroUsd fees (combineCostList cand)) :=
  let hWitLeDual : turnkeyTotalMicroUsd fees (combineCostList witnessTup) ≤
      (dualEnvelopeUFunctor fees Cs hNonEmpty).obj Λ := by
    have hAnd : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := fun {a b} h => by
      cases a with | false => exact nomatch h | true => exact ⟨rfl, h⟩
    have hBleToLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
      intro m; induction m with
      | zero => intro n _; exact Nat.zero_le n
      | succ m0 ih => intro n h; cases n with | zero => exact nomatch h | succ n0 => exact Nat.succ_le_succ (ih n0 h)
    unfold checkLagrangianDualCertifiedBool at hCert
    have hGap := (hAnd hCert).2
    dsimp only [dualEnvelopeUFunctor]
    cases hOpt : sumDecoupledStageDualMinsOpt Λ.1 Cs with
    | none => rw [hOpt] at hGap; exact nomatch hGap
    | some lb => rw [hOpt] at hGap; exact hBleToLe _ _ hGap
  let iso : _root_.FieldLean.Core.UIso NatLeUCat
      ((dualEnvelopeUFunctor fees Cs hNonEmpty).obj Λ)
      ((primalCostUFunctor fees Cs witnessTup).obj Λ) :=
    { hom := (weakDualityUNatTrans fees Cs hNonEmpty witnessTup hWitIn).app Λ
      inv := ⟨hWitLeDual⟩
      hom_inv_id := trivial
      inv_hom_id := trivial }
  let opt : PLift (∀ cand : List TurnkeyCostVal, TupleInStageCands cand Cs →
      turnkeyTotalMicroUsd fees (combineCostList witnessTup) ≤
      turnkeyTotalMicroUsd fees (combineCostList cand)) :=
    ⟨fun cand hCandIn =>
      Nat.le_trans hWitLeDual ((weakDualityUNatTrans fees Cs hNonEmpty cand hCandIn).app Λ).down⟩
  (iso, opt)

/-- Catalog-valid partial schematic object for `StageExtensionUCat cat`. -/
abbrev CatValidSchemObj (cat : List OrderableCotsPart) : Type :=
  { s : SynthesizedSchematic // ∀ x, x ∈ s.components → x.part ∈ cat }

/-- **Multi-Stage Derivation Category (`StageExtensionUCat`)**:
    Objects are catalog-valid partial schematics; morphisms `s₁ ⟶ s₂` witness a finite chain of
    multi-stage `SystemGraphSpec` extensions `s₂ ∈ expandStageChain ic stages [s₁]` with identity
    `[]` and composition = stage-chain concatenation `stages₁ ++ stages₂` (`0` axioms). -/
def StageExtensionUCat (cat : List OrderableCotsPart) :
    _root_.FieldLean.Core.UCategory.{0, 0} (CatValidSchemObj cat) where
  Hom := fun s1 s2 =>
    PLift (∃ stages : List SystemGraphSpec,
      s2.1 ∈ expandStageChain (indexCatalogParts cat) stages [s1.1])
  equiv := fun _ _ => True
  id := fun _ => ⟨[], .head []⟩
  comp := fun f g =>
    ⟨let ⟨st1, h1⟩ := f.down; let ⟨st2, h2⟩ := g.down
     ⟨st1 ++ st2, (expandStageChain_append_mem_iff (indexCatalogParts cat) st1 st2 [_] _).2 ⟨_, h1, h2⟩⟩⟩
  equiv_refl  := fun _ => trivial
  equiv_symm  := fun _ => trivial
  equiv_trans := fun _ _ => trivial
  comp_congr  := fun _ _ => trivial
  id_comp     := fun _ => trivial
  comp_id     := fun _ => trivial
  assoc       := fun _ _ _ => trivial

/-- **Permanent-Core Lower-Bound Functor (`permanentCoreCostUFunctor`)**:
    Maps every partial schematic `s ∈ StageExtensionUCat cat` to `permanentCoreCostLowerBound s.1`
    and every arbitrary-depth multi-stage derivation `s₁ ⟶ s₂` monotonically into `NatLeUCat` (`0` axioms). -/
def permanentCoreCostUFunctor (cat : List OrderableCotsPart)
    (hCat : validCatalogInputBool cat = true) :
    _root_.FieldLean.Core.UFunctor (StageExtensionUCat cat) NatLeUCat where
  obj := fun s => permanentCoreCostLowerBound s.1
  map := fun {s1 s2} f =>
    ⟨let ⟨st, h⟩ := f.down
     (permanentCoreCostLowerBound_chain_mono_and_admissible cat hCat st s1.1 s2.1 s1.2 h).2.1⟩
  map_congr := fun _ => trivial
  map_id := fun _ => trivial
  map_comp := fun _ _ => trivial

/-- **Order-Theoretic / Thin-Preorder Functorial Certificate TKP-CAT21 (`stageExtension_coslice_cone_pruning_sound`)**:
    Thin-preorder (`StageExtensionUCat cat ⥤ NatLeUCat`, `equiv := True`) functorial packaging of
    arbitrary-depth multi-stage Branch-and-Bound coslice-cone pruning soundness (`0` axioms; genuinely
    non-thin Setoid categorical theory `TKP-CAT22`–`25` lives in `TurnkeyPcbaNonThinCategoricalTheory.lean`):
    For ANY incumbent `best` and ANY intermediate partial schematic `p : CatValidSchemObj cat` at
    ANY stage depth, if `schemDynamicTurnkeyCostMicroUsd best ≤ (permanentCoreCostUFunctor cat hCat).obj p`,
    then for **EVERY** reachability morphism `f : p ⟶ leaf` in the coslice cone `p / StageExtensionUCat cat`
    (the entire multi-stage downstream subtree rooted at `p` of arbitrary depth `d`),
    `schemDynamicTurnkeyCostMicroUsd best ≤ schemDynamicTurnkeyCostMicroUsd leaf.1`! -/
theorem stageExtension_coslice_cone_pruning_sound
    (cat : List OrderableCotsPart) (hCat : validCatalogInputBool cat = true)
    (best : SynthesizedSchematic) (p : CatValidSchemObj cat)
    (hPrune : schemDynamicTurnkeyCostMicroUsd best ≤ (permanentCoreCostUFunctor cat hCat).obj p) :
    ∀ (leaf : CatValidSchemObj cat), (StageExtensionUCat cat).Hom p leaf →
      schemDynamicTurnkeyCostMicroUsd best ≤ schemDynamicTurnkeyCostMicroUsd leaf.1 := by
  intro leaf f
  have hMono : (permanentCoreCostUFunctor cat hCat).obj p ≤ (permanentCoreCostUFunctor cat hCat).obj leaf :=
    ((permanentCoreCostUFunctor cat hCat).map f).down
  have hLeafLe : (permanentCoreCostUFunctor cat hCat).obj leaf ≤ schemDynamicTurnkeyCostMicroUsd leaf.1 :=
    permanentCoreCostLowerBound_le_total cat hCat leaf.1 leaf.2
  exact Nat.le_trans hPrune (Nat.le_trans hMono hLeafLe)

end TurnkeyPcba

end AxiomaticCircuits
