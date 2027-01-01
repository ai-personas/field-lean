import FieldLean.Hardware.TurnkeyPcbaCatalog
import FieldLean.Analysis.RationalModel

set_option autoImplicit false

/-!
# Turnkey PCBA 4-Family Requirement-to-Schematic Synthesizer, Exact Saddle-Corner Interval Theory & Global Cost-Optimal BOM Solver

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`)
formalization of:

1. **Exact First-Order Saddle-Corner Tolerance & Antitone MLCC DC-Bias Theorems (`OrderedField F`)**:
   - `homographicRegulator_saddle_corner_exact_enclosure`: Proves without stationary-point $O(\delta^2)$
     approximations that for any regulator feedback divider `V_out = V_ref * (R_top + R_bot) / R_bot`,
     every `(V_ref, R_top, R_bot)` in the 3D tolerance cube `[v-, v+] × [a-, a+] × [b-, b+]` satisfies
     `V_out(v-, a-, b+) ≤ V_out(V_ref, R_top, R_bot) ≤ V_out(v+, a+, b-)`, with both bounds attained
     at opposite saddle corners in the tolerance box!
   - `passiveAttenuator_saddle_corner_exact_enclosure`: Proves exact opposite-corner bounds
     `b- / (a+ + b-) ≤ r_load / (r_ser + r_load) ≤ b+ / (a- + b+)` for resistive dividers/attenuators.
   - `mlccDcBias_antitone_galois_corner_enclosure`: Proves hyperbolic Class-II X5R/X7R capacitance
     `C_eff(V) = (C_0 * V_k) / (V_k + V)` is strictly antitone for `0 ≤ V_1 ≤ V_2`, so certifying
     ripple/stability at peak operating voltage `V_max` certifies the entire voltage range `[0, V_max]`.
2. **Constructive Positive Interval Enclosure E-Category (`PosIntervalECat F`)**:
   Setoid-enriched category of box-certified monotone physical transfer morphisms, lifted directly
   into `FieldLean.Core.UCategory` via `smcToCoreUCat`.
3. **4-Family Declarative Requirement-to-Schematic Synthesizer & Global Cost-Optimal BOM Solver**:
   Accepts pure electrical/functional requirements (`BoardRequirementSpec`: DC Power Regulators,
   Active/Passive Precision Analog Filters & AFEs, Composite Powered Analog Systems, and Digital
   CMOS Timer/PWM Logic-IO Boards — **zero manual circuit AST or pre-solved values**), synthesizes
   all mandatory bench support circuits (connectors, PTC fuses, TVS/Schottky/ESD protection,
   DC-bias-derated decoupling, feedback/bias networks, status LEDs), and proves global turnkey
   (unit + Extended feeder) cost optimality across the feasible candidate space.
4. **Port-Typed Schematic Netlist E-Category (`PcbaSchemECat`)**:
   Proves multi-pin schematic netlists form a Setoid E-category under prefix-disjoint rail gluing
   with subadditive turnkey assembly cost under shared Extended SKUs.
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

universe u

/-! ## Part 1: Exact Saddle-Corner Tolerance & Antitone MLCC DC-Bias Theorems -/

/-- Certified strictly positive closed interval `[lo, hi]` over any `[OrderedField F]`. -/
structure PosInterval (F : Type u) [OrderedField F] where
  lo   : F
  hi   : F
  hPos : (0 : F) < lo
  hLe  : lo ≤ hi

/-- Point membership in a `PosInterval F`. -/
def PosInterval.mem {F : Type u} [OrderedField F] (I : PosInterval F) (x : F) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Closed-loop adjustable regulator output voltage `V_out = V_ref * (R_top + R_bot) / R_bot`. -/
def regulatorVout {F : Type u} [OrderedField F] (vRef rTop rBot : F) : F :=
  (vRef * (rTop + rBot)) / rBot

/-- Passive resistive divider / Bridged-T voltage gain `G = R_load / (R_ser + R_load)`. -/
def attenuatorGain {F : Type u} [OrderedField F] (rSer rLoad : F) : F :=
  rLoad / (rSer + rLoad)

/-- Hyperbolic Class-II MLCC voltage-biased effective capacitance `C_eff(V) = (C_0 * V_knee) / (V_knee + V)`. -/
def mlccBiasCapField {F : Type u} [OrderedField F] (cNom vKnee vDc : F) : F :=
  (cNom * vKnee) / (vKnee + vDc)

private theorem div_sub_div_cross {F : Type u} [OrderedField F]
    (n1 d1 n2 d2 : F) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    n2 / d2 - n1 / d1 = (n2 * d1 - n1 * d2) * inv d2 * inv d1 := by
  have h1 : n2 / d2 = (n2 * d1) * inv d2 * inv d1 := by
    calc n2 / d2
      _ = (n2 * 1) * inv d2 := by rw [mul_one, div_eq_mul_inv]
      _ = (n2 * (d1 * inv d1)) * inv d2 := by rw [mul_inv_cancel hd1]
      _ = ((n2 * d1) * inv d1) * inv d2 := by rw [mul_assoc n2 d1 (inv d1)]
      _ = (n2 * d1) * (inv d1 * inv d2) := mul_assoc (n2 * d1) (inv d1) (inv d2)
      _ = (n2 * d1) * (inv d2 * inv d1) := by rw [mul_comm (inv d1) (inv d2)]
      _ = (n2 * d1) * inv d2 * inv d1 := (mul_assoc (n2 * d1) (inv d2) (inv d1)).symm
  have h2 : n1 / d1 = (n1 * d2) * inv d2 * inv d1 := by
    calc n1 / d1
      _ = (n1 * 1) * inv d1 := by rw [mul_one, div_eq_mul_inv]
      _ = (n1 * (d2 * inv d2)) * inv d1 := by rw [mul_inv_cancel hd2]
      _ = (n1 * d2) * inv d2 * inv d1 := by rw [mul_assoc n1 d2 (inv d2)]
  rw [h1, h2]
  calc (n2 * d1) * inv d2 * inv d1 - (n1 * d2) * inv d2 * inv d1
    _ = ((n2 * d1) * inv d2 - (n1 * d2) * inv d2) * inv d1 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← _root_.AxiomaticCircuits.shared_828_neg_mul,
          ← NonOrderedField.right_distrib]
    _ = (n2 * d1 - n1 * d2) * inv d2 * inv d1 := by
      apply congrArg (fun z => z * inv d1)
      rw [sub_eq_add_neg, sub_eq_add_neg, ← _root_.AxiomaticCircuits.shared_828_neg_mul,
          ← NonOrderedField.right_distrib]

/-- **Theorem TKP-S1 (`homographicRegulator_saddle_corner_exact_enclosure`)**:
    Exact non-asymptotic 3D tolerance-cube theorem for regulator feedback networks:
    For any `Iv, Ia, Ib : PosInterval F` and any `(vRef, rTop, rBot)` with
    `vRef ∈ Iv`, `rTop ∈ Ia`, `rBot ∈ Ib`:
    1. `regulatorVout Iv.lo Ia.lo Ib.hi ≤ regulatorVout vRef rTop rBot`,
    2. `regulatorVout vRef rTop rBot ≤ regulatorVout Iv.hi Ia.hi Ib.lo`, and
    3. Both opposite saddle corners `(Iv.lo, Ia.lo, Ib.hi)` and `(Iv.hi, Ia.hi, Ib.lo)` belong
       to `Iv × Ia × Ib`, establishing exact zero-slack Galois extremal reflection (`0` axioms). -/
theorem homographicRegulator_saddle_corner_exact_enclosure
    {F : Type u} [OrderedField F]
    (Iv Ia Ib : PosInterval F)
    {vRef rTop rBot : F}
    (hv : Iv.mem vRef) (ha : Ia.mem rTop) (hb : Ib.mem rBot) :
    regulatorVout Iv.lo Ia.lo Ib.hi ≤ regulatorVout vRef rTop rBot ∧
    regulatorVout vRef rTop rBot ≤ regulatorVout Iv.hi Ia.hi Ib.lo ∧
    (Iv.mem Iv.lo ∧ Ia.mem Ia.lo ∧ Ib.mem Ib.hi) ∧
    (Iv.mem Iv.hi ∧ Ia.mem Ia.hi ∧ Ib.mem Ib.lo) := by
  have hvLoPos : (0 : F) < Iv.lo := Iv.hPos
  have haLoPos : (0 : F) < Ia.lo := Ia.hPos
  have hbLoPos : (0 : F) < Ib.lo := Ib.hPos
  have hvRefPos : (0 : F) < vRef :=
    add_pos_of_pos_of_nonneg hvLoPos (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hv.1) |> fun h => by
      have heq : Iv.lo + (vRef - Iv.lo) = vRef := by
        rw [add_comm Iv.lo, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      rw [heq] at h; exact h
  have hrTopNonneg : (0 : F) ≤ rTop :=
    _root_.AxiomaticCircuits.hyst_le_trans (le_of_lt haLoPos) ha.1
  have hrBotPos : (0 : F) < rBot := by
    have h := add_pos_of_pos_of_nonneg hbLoPos (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hb.1)
    have heq : Ib.lo + (rBot - Ib.lo) = rBot := by
      rw [add_comm Ib.lo, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    rw [heq] at h; exact h
  have hbHiPos : (0 : F) < Ib.hi := by
    have h := add_pos_of_pos_of_nonneg hbLoPos (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le Ib.hLe)
    have heq : Ib.lo + (Ib.hi - Ib.lo) = Ib.hi := by
      rw [add_comm Ib.lo, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    rw [heq] at h; exact h
  have hFive : ∀ (p q r s t : F), (p - q) + ((q - r) + (s - t)) = (p + s) - (r + t) := by
    intro p q r s t
    rw [sub_eq_add_neg p q, sub_eq_add_neg q r, sub_eq_add_neg s t,
        ← add_assoc (q + -r) s (-t),
        add_assoc p (-q) _,
        ← add_assoc (-q) (q + -r + s) (-t),
        ← add_assoc (-q) (q + -r) s,
        ← add_assoc (-q) q (-r),
        neg_add_cancel, zero_add,
        add_comm (-r) s,
        add_assoc s (-r) (-t),
        ← _root_.AxiomaticCircuits.shared_631_foc_neg_add r t,
        ← add_assoc p s (-(r + t)),
        ← sub_eq_add_neg (p + s) (r + t)]
  have hPairFactor : ∀ (u1 u2 w1 w2 k : F),
      ((u1 - u2) * w1) * k + (u2 * (w1 - w2)) * k = (u1 * w1) * k - (u2 * w2) * k := by
    intro u1 u2 w1 w2 k
    rw [← NonOrderedField.right_distrib,
        sub_eq_add_neg ((u1 * w1) * k) ((u2 * w2) * k),
        ← _root_.AxiomaticCircuits.shared_828_neg_mul (u2 * w2) k,
        ← NonOrderedField.right_distrib]
    apply congrArg (fun z => z * k)
    rw [sub_eq_add_neg u1 u2, NonOrderedField.right_distrib, _root_.AxiomaticCircuits.shared_828_neg_mul,
        sub_eq_add_neg w1 w2, mul_add u2 w1 (-w2), _root_.AxiomaticCircuits.shared_614_mul_neg,
        add_assoc (u1 * w1), ← add_assoc (-(u2 * w1)) (u2 * w1), neg_add_cancel, zero_add]
  have hLower : regulatorVout Iv.lo Ia.lo Ib.hi ≤ regulatorVout vRef rTop rBot := by
    apply _root_.AxiomaticCircuits.efuse_le_of_sub_nonneg
    unfold regulatorVout
    rw [div_sub_div_cross (Iv.lo * (Ia.lo + Ib.hi)) Ib.hi (vRef * (rTop + rBot)) rBot
          (ne_of_gt hbHiPos) (ne_of_gt hrBotPos)]
    have hNumDecomp :
        (vRef * (rTop + rBot)) * Ib.hi - (Iv.lo * (Ia.lo + Ib.hi)) * rBot =
          (((vRef - Iv.lo) * rTop) * Ib.hi + (Iv.lo * (rTop - Ia.lo)) * Ib.hi) +
          ((Iv.lo * Ia.lo) * (Ib.hi - rBot) + ((vRef - Iv.lo) * rBot) * Ib.hi) := by
      have hT1 := hPairFactor vRef Iv.lo rTop Ia.lo Ib.hi
      have hT2 : (Iv.lo * Ia.lo) * (Ib.hi - rBot) = (Iv.lo * Ia.lo) * Ib.hi - (Iv.lo * Ia.lo) * rBot := by
        rw [sub_eq_add_neg Ib.hi rBot, mul_add, _root_.AxiomaticCircuits.shared_614_mul_neg, ← sub_eq_add_neg]
      have hT3 : ((vRef - Iv.lo) * rBot) * Ib.hi = (vRef * rBot) * Ib.hi - (Iv.lo * Ib.hi) * rBot := by
        rw [sub_eq_add_neg vRef Iv.lo, NonOrderedField.right_distrib, _root_.AxiomaticCircuits.shared_828_neg_mul,
            NonOrderedField.right_distrib, _root_.AxiomaticCircuits.shared_828_neg_mul,
            mul_assoc Iv.lo rBot Ib.hi, mul_comm rBot Ib.hi, ← mul_assoc Iv.lo Ib.hi rBot, ← sub_eq_add_neg]
      have hRhs :
          (((vRef - Iv.lo) * rTop) * Ib.hi + (Iv.lo * (rTop - Ia.lo)) * Ib.hi) +
            ((Iv.lo * Ia.lo) * (Ib.hi - rBot) + ((vRef - Iv.lo) * rBot) * Ib.hi) =
          (vRef * (rTop + rBot)) * Ib.hi - (Iv.lo * (Ia.lo + Ib.hi)) * rBot := by
        rw [hT1, hT2, hT3, hFive]
        rw [mul_add vRef rTop rBot, NonOrderedField.right_distrib (vRef * rTop) (vRef * rBot) Ib.hi,
            mul_add Iv.lo Ia.lo Ib.hi, NonOrderedField.right_distrib (Iv.lo * Ia.lo) (Iv.lo * Ib.hi) rBot]
      exact hRhs.symm
    rw [hNumDecomp]
    have hSumNonneg :
        (0 : F) ≤ (((vRef - Iv.lo) * rTop) * Ib.hi + (Iv.lo * (rTop - Ia.lo)) * Ib.hi) +
          ((Iv.lo * Ia.lo) * (Ib.hi - rBot) + ((vRef - Iv.lo) * rBot) * Ib.hi) :=
      add_nonneg
        (add_nonneg
          (mul_nonneg (mul_nonneg (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hv.1) hrTopNonneg) (le_of_lt hbHiPos))
          (mul_nonneg (mul_nonneg (le_of_lt hvLoPos) (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le ha.1)) (le_of_lt hbHiPos)))
        (add_nonneg
          (mul_nonneg (mul_nonneg (le_of_lt hvLoPos) (le_of_lt haLoPos)) (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hb.2))
          (mul_nonneg (mul_nonneg (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hv.1) (le_of_lt hrBotPos)) (le_of_lt hbHiPos)))
    exact mul_nonneg (mul_nonneg hSumNonneg (le_of_lt (inv_pos hrBotPos))) (le_of_lt (inv_pos hbHiPos))
  have hUpper : regulatorVout vRef rTop rBot ≤ regulatorVout Iv.hi Ia.hi Ib.lo := by
    apply _root_.AxiomaticCircuits.efuse_le_of_sub_nonneg
    unfold regulatorVout
    rw [div_sub_div_cross (vRef * (rTop + rBot)) rBot (Iv.hi * (Ia.hi + Ib.lo)) Ib.lo
          (ne_of_gt hrBotPos) (ne_of_gt hbLoPos)]
    have haHiPos : (0 : F) < Ia.hi := by
      have h := add_pos_of_pos_of_nonneg haLoPos (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le Ia.hLe)
      have heq : Ia.lo + (Ia.hi - Ia.lo) = Ia.hi := by
        rw [add_comm Ia.lo, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      rw [heq] at h; exact h
    have hNumDecomp :
        (Iv.hi * (Ia.hi + Ib.lo)) * rBot - (vRef * (rTop + rBot)) * Ib.lo =
          (((Iv.hi - vRef) * Ia.hi) * rBot + (vRef * (Ia.hi - rTop)) * rBot) +
          ((vRef * rTop) * (rBot - Ib.lo) + ((Iv.hi - vRef) * Ib.lo) * rBot) := by
      have hT1 := hPairFactor Iv.hi vRef Ia.hi rTop rBot
      have hT2 : (vRef * rTop) * (rBot - Ib.lo) = (vRef * rTop) * rBot - (vRef * rTop) * Ib.lo := by
        rw [sub_eq_add_neg rBot Ib.lo, mul_add, _root_.AxiomaticCircuits.shared_614_mul_neg, ← sub_eq_add_neg]
      have hT3 : ((Iv.hi - vRef) * Ib.lo) * rBot = (Iv.hi * Ib.lo) * rBot - (vRef * rBot) * Ib.lo := by
        rw [sub_eq_add_neg Iv.hi vRef, NonOrderedField.right_distrib, _root_.AxiomaticCircuits.shared_828_neg_mul,
            NonOrderedField.right_distrib, _root_.AxiomaticCircuits.shared_828_neg_mul,
            mul_assoc vRef Ib.lo rBot, mul_comm Ib.lo rBot, ← mul_assoc vRef rBot Ib.lo, ← sub_eq_add_neg]
      have hRhs :
          (((Iv.hi - vRef) * Ia.hi) * rBot + (vRef * (Ia.hi - rTop)) * rBot) +
            ((vRef * rTop) * (rBot - Ib.lo) + ((Iv.hi - vRef) * Ib.lo) * rBot) =
          (Iv.hi * (Ia.hi + Ib.lo)) * rBot - (vRef * (rTop + rBot)) * Ib.lo := by
        rw [hT1, hT2, hT3, hFive]
        rw [mul_add Iv.hi Ia.hi Ib.lo, NonOrderedField.right_distrib (Iv.hi * Ia.hi) (Iv.hi * Ib.lo) rBot,
            mul_add vRef rTop rBot, NonOrderedField.right_distrib (vRef * rTop) (vRef * rBot) Ib.lo]
      exact hRhs.symm
    rw [hNumDecomp]
    have hSumNonneg :
        (0 : F) ≤ (((Iv.hi - vRef) * Ia.hi) * rBot + (vRef * (Ia.hi - rTop)) * rBot) +
          ((vRef * rTop) * (rBot - Ib.lo) + ((Iv.hi - vRef) * Ib.lo) * rBot) :=
      add_nonneg
        (add_nonneg
          (mul_nonneg (mul_nonneg (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hv.2) (le_of_lt haHiPos)) (le_of_lt hrBotPos))
          (mul_nonneg (mul_nonneg (le_of_lt hvRefPos) (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le ha.2)) (le_of_lt hrBotPos)))
        (add_nonneg
          (mul_nonneg (mul_nonneg (le_of_lt hvRefPos) hrTopNonneg) (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hb.1))
          (mul_nonneg (mul_nonneg (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hv.2) (le_of_lt hbLoPos)) (le_of_lt hrBotPos)))
    exact mul_nonneg (mul_nonneg hSumNonneg (le_of_lt (inv_pos hbLoPos))) (le_of_lt (inv_pos hrBotPos))
  exact ⟨hLower, hUpper,
    ⟨⟨le_refl Iv.lo, Iv.hLe⟩, ⟨le_refl Ia.lo, Ia.hLe⟩, ⟨Ib.hLe, le_refl Ib.hi⟩⟩,
    ⟨⟨Iv.hLe, le_refl Iv.hi⟩, ⟨Ia.hLe, le_refl Ia.hi⟩, ⟨le_refl Ib.lo, Ib.hLe⟩⟩⟩

/-- **Theorem TKP-S2 (`passiveAttenuator_saddle_corner_exact_enclosure`)**:
    Exact opposite-corner tolerance theorem for resistive voltage dividers / Bridged-T attenuators
    `attenuatorGain rSer rLoad = rLoad / (rSer + rLoad)`:
    For all `rSer ∈ Ia` and `rLoad ∈ Ib`,
    `attenuatorGain Ia.hi Ib.lo ≤ attenuatorGain rSer rLoad ≤ attenuatorGain Ia.lo Ib.hi` (`0` axioms). -/
theorem passiveAttenuator_saddle_corner_exact_enclosure
    {F : Type u} [OrderedField F]
    (Ia Ib : PosInterval F)
    {rSer rLoad : F}
    (ha : Ia.mem rSer) (hb : Ib.mem rLoad) :
    attenuatorGain Ia.hi Ib.lo ≤ attenuatorGain rSer rLoad ∧
    attenuatorGain rSer rLoad ≤ attenuatorGain Ia.lo Ib.hi := by
  have haLoPos : (0 : F) < Ia.lo := Ia.hPos
  have hbLoPos : (0 : F) < Ib.lo := Ib.hPos
  have haHiPos : (0 : F) < Ia.hi := by
    have h := add_pos_of_pos_of_nonneg haLoPos (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le Ia.hLe)
    have heq : Ia.lo + (Ia.hi - Ia.lo) = Ia.hi := by
      rw [add_comm Ia.lo, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    rw [heq] at h; exact h
  have hbHiPos : (0 : F) < Ib.hi := by
    have h := add_pos_of_pos_of_nonneg hbLoPos (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le Ib.hLe)
    have heq : Ib.lo + (Ib.hi - Ib.lo) = Ib.hi := by
      rw [add_comm Ib.lo, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    rw [heq] at h; exact h
  have hrSerPos : (0 : F) < rSer := by
    have h := add_pos_of_pos_of_nonneg haLoPos (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le ha.1)
    have heq : Ia.lo + (rSer - Ia.lo) = rSer := by
      rw [add_comm Ia.lo, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    rw [heq] at h; exact h
  have hrLoadPos : (0 : F) < rLoad := by
    have h := add_pos_of_pos_of_nonneg hbLoPos (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hb.1)
    have heq : Ib.lo + (rLoad - Ib.lo) = rLoad := by
      rw [add_comm Ib.lo, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    rw [heq] at h; exact h
  have hdMidPos : (0 : F) < rSer + rLoad := add_pos hrSerPos hrLoadPos
  have hdLoPos : (0 : F) < Ia.hi + Ib.lo := add_pos haHiPos hbLoPos
  have hdHiPos : (0 : F) < Ia.lo + Ib.hi := add_pos haLoPos hbHiPos
  constructor
  · apply _root_.AxiomaticCircuits.efuse_le_of_sub_nonneg
    unfold attenuatorGain
    rw [div_sub_div_cross Ib.lo (Ia.hi + Ib.lo) rLoad (rSer + rLoad)
          (ne_of_gt hdLoPos) (ne_of_gt hdMidPos)]
    have hCross :
        rLoad * (Ia.hi + Ib.lo) - Ib.lo * (rSer + rLoad) =
          (rLoad - Ib.lo) * Ia.hi + Ib.lo * (Ia.hi - rSer) := by
      calc rLoad * (Ia.hi + Ib.lo) - Ib.lo * (rSer + rLoad)
        _ = (rLoad * Ia.hi + rLoad * Ib.lo) - (Ib.lo * rSer + Ib.lo * rLoad) := by
          rw [mul_add, mul_add]
        _ = rLoad * Ia.hi - Ib.lo * rSer := by
          rw [mul_comm Ib.lo rLoad, sub_eq_add_neg, _root_.AxiomaticCircuits.shared_631_foc_neg_add,
              add_comm (-(Ib.lo * rSer)), ← add_assoc, add_assoc (rLoad * Ia.hi),
              add_neg_cancel, add_zero, ← sub_eq_add_neg]
        _ = (rLoad - Ib.lo) * Ia.hi + Ib.lo * (Ia.hi - rSer) := by
          rw [sub_eq_add_neg rLoad Ib.lo, NonOrderedField.right_distrib, _root_.AxiomaticCircuits.shared_828_neg_mul,
              sub_eq_add_neg Ia.hi rSer, mul_add Ib.lo Ia.hi (-rSer), _root_.AxiomaticCircuits.shared_614_mul_neg,
              add_assoc (rLoad * Ia.hi), ← add_assoc (-(Ib.lo * Ia.hi)) (Ib.lo * Ia.hi),
              neg_add_cancel, zero_add, ← sub_eq_add_neg]
    rw [hCross]
    have hN : (0 : F) ≤ (rLoad - Ib.lo) * Ia.hi + Ib.lo * (Ia.hi - rSer) :=
      add_nonneg
        (mul_nonneg (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hb.1) (le_of_lt haHiPos))
        (mul_nonneg (le_of_lt hbLoPos) (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le ha.2))
    exact mul_nonneg (mul_nonneg hN (le_of_lt (inv_pos hdMidPos))) (le_of_lt (inv_pos hdLoPos))
  · apply _root_.AxiomaticCircuits.efuse_le_of_sub_nonneg
    unfold attenuatorGain
    rw [div_sub_div_cross rLoad (rSer + rLoad) Ib.hi (Ia.lo + Ib.hi)
          (ne_of_gt hdMidPos) (ne_of_gt hdHiPos)]
    have hCross :
        Ib.hi * (rSer + rLoad) - rLoad * (Ia.lo + Ib.hi) =
          Ib.hi * (rSer - Ia.lo) + (Ib.hi - rLoad) * Ia.lo := by
      calc Ib.hi * (rSer + rLoad) - rLoad * (Ia.lo + Ib.hi)
        _ = (Ib.hi * rSer + Ib.hi * rLoad) - (rLoad * Ia.lo + rLoad * Ib.hi) := by
          rw [mul_add, mul_add]
        _ = Ib.hi * rSer - rLoad * Ia.lo := by
          rw [mul_comm rLoad Ib.hi, sub_eq_add_neg, _root_.AxiomaticCircuits.shared_631_foc_neg_add,
              add_comm (-(rLoad * Ia.lo)), ← add_assoc, add_assoc (Ib.hi * rSer),
              add_neg_cancel, add_zero, ← sub_eq_add_neg]
        _ = Ib.hi * (rSer - Ia.lo) + (Ib.hi - rLoad) * Ia.lo := by
          rw [sub_eq_add_neg rSer Ia.lo, mul_add Ib.hi rSer (-Ia.lo), _root_.AxiomaticCircuits.shared_614_mul_neg,
              sub_eq_add_neg Ib.hi rLoad, NonOrderedField.right_distrib, _root_.AxiomaticCircuits.shared_828_neg_mul,
              mul_comm Ib.hi Ia.lo, add_assoc (Ib.hi * rSer), ← add_assoc (-(Ia.lo * Ib.hi)) (Ia.lo * Ib.hi),
              neg_add_cancel, zero_add, ← sub_eq_add_neg]
    rw [hCross]
    have hN : (0 : F) ≤ Ib.hi * (rSer - Ia.lo) + (Ib.hi - rLoad) * Ia.lo :=
      add_nonneg
        (mul_nonneg (le_of_lt hbHiPos) (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le ha.1))
        (mul_nonneg (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hb.2) (le_of_lt haLoPos))
    exact mul_nonneg (mul_nonneg hN (le_of_lt (inv_pos hdHiPos))) (le_of_lt (inv_pos hdMidPos))

/-- **Theorem TKP-S3 (`mlccDcBias_antitone_galois_corner_enclosure`)**:
    Class-II X5R/X7R MLCC DC-bias derating `mlccBiasCapField cNom vKnee vDc` is strictly antitone
    in DC bias voltage: for `0 < cNom`, `0 < vKnee`, and `0 ≤ v1 ≤ v2`,
    `mlccBiasCapField cNom vKnee v2 ≤ mlccBiasCapField cNom vKnee v1`.
    Consequently, satisfying a minimum capacitance floor `cFloor ≤ mlccBiasCapField cNom vKnee vMax`
    at peak rail voltage `vMax` automatically certifies `cFloor ≤ mlccBiasCapField cNom vKnee v`
    at every operating bias `0 ≤ v ≤ vMax` (`0` axioms). -/
theorem mlccDcBias_antitone_galois_corner_enclosure
    {F : Type u} [OrderedField F]
    {cNom vKnee v1 v2 cFloor : F}
    (hc : (0 : F) < cNom) (hk : (0 : F) < vKnee)
    (hv1 : (0 : F) ≤ v1) (h12 : v1 ≤ v2) :
    mlccBiasCapField cNom vKnee v2 ≤ mlccBiasCapField cNom vKnee v1 ∧
    (cFloor ≤ mlccBiasCapField cNom vKnee v2 → cFloor ≤ mlccBiasCapField cNom vKnee v1) := by
  have hv2 : (0 : F) ≤ v2 := _root_.AxiomaticCircuits.hyst_le_trans hv1 h12
  have hd1 : (0 : F) < vKnee + v1 := add_pos_of_pos_of_nonneg hk hv1
  have hd2 : (0 : F) < vKnee + v2 := add_pos_of_pos_of_nonneg hk hv2
  have hAnti : mlccBiasCapField cNom vKnee v2 ≤ mlccBiasCapField cNom vKnee v1 := by
    apply _root_.AxiomaticCircuits.efuse_le_of_sub_nonneg
    unfold mlccBiasCapField
    rw [div_sub_div_cross (cNom * vKnee) (vKnee + v2) (cNom * vKnee) (vKnee + v1)
          (ne_of_gt hd2) (ne_of_gt hd1)]
    have hNum :
        (cNom * vKnee) * (vKnee + v2) - (cNom * vKnee) * (vKnee + v1) =
          (cNom * vKnee) * (v2 - v1) := by
      rw [sub_eq_add_neg ((cNom * vKnee) * (vKnee + v2)),
          ← _root_.AxiomaticCircuits.shared_614_mul_neg (cNom * vKnee) (vKnee + v1),
          ← mul_add (cNom * vKnee) (vKnee + v2) (-(vKnee + v1))]
      apply congrArg (fun z => (cNom * vKnee) * z)
      rw [_root_.AxiomaticCircuits.shared_631_foc_neg_add vKnee v1,
          add_comm vKnee v2, add_assoc v2 vKnee (-vKnee + -v1),
          ← add_assoc vKnee (-vKnee) (-v1), add_neg_cancel, zero_add,
          ← sub_eq_add_neg v2 v1]
    rw [hNum]
    have hProd : (0 : F) ≤ (cNom * vKnee) * (v2 - v1) :=
      mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hk)) (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le h12)
    exact mul_nonneg (mul_nonneg hProd (le_of_lt (inv_pos hd1))) (le_of_lt (inv_pos hd2))
  exact ⟨hAnti, fun hFloor => _root_.AxiomaticCircuits.hyst_le_trans hFloor hAnti⟩

/-! ## Part 2: Constructive Positive Interval Enclosure E-Category (`PosIntervalECat F`) -/

/-- Certified positive-interval-preserving physical transfer morphism between signal domains. -/
structure IntervalTransferHom (F : Type u) [OrderedField F] where
  eval      : F → F
  mapBox    : PosInterval F → PosInterval F
  eval_pos  : ∀ {x : F}, (0 : F) < x → (0 : F) < eval x
  box_sound : ∀ (I : PosInterval F) (x : F), I.mem x → (mapBox I).mem (eval x)

/-- Setoid-enriched E-Category of worst-case interval-certified physical transfer operators (`0` axioms). -/
def PosIntervalECat (F : Type u) [OrderedField F] : smc_ECategory Unit where
  Hom := fun _ _ => IntervalTransferHom F
  equiv := fun f g => ∀ x : F, (0 : F) < x → f.eval x = g.eval x
  id := fun _ =>
    { eval := fun x => x
      mapBox := fun I => I
      eval_pos := fun hx => hx
      box_sound := fun _ _ h => h }
  comp := fun f g =>
    { eval := fun x => g.eval (f.eval x)
      mapBox := fun I => g.mapBox (f.mapBox I)
      eval_pos := fun hx => g.eval_pos (f.eval_pos hx)
      box_sound := fun I x hx => g.box_sound (f.mapBox I) (f.eval x) (f.box_sound I x hx) }
  equiv_refl := fun _ _ _ => rfl
  equiv_symm := fun h x hx => (h x hx).symm
  equiv_trans := fun h1 h2 x hx => (h1 x hx).trans (h2 x hx)
  comp_congr := fun {_ _ _} {f1 f2 g1 g2} hf hg x hx => by
    change g1.eval (f1.eval x) = g2.eval (f2.eval x)
    have hfx : f1.eval x = f2.eval x := hf x hx
    have hpos : (0 : F) < f2.eval x := f2.eval_pos hx
    rw [hfx]
    exact hg (f2.eval x) hpos
  id_comp := fun _ _ _ => rfl
  comp_id := fun _ _ _ => rfl
  assoc := fun _ _ _ _ _ => rfl

/-- **Theorem TKP-S4 (`posIntervalECat_core_lift_and_composite_enclosure`)**:
    `PosIntervalECat F` lifts via `smcToCoreUCat` into a `FieldLean.Core.UCategory` whose morphism
    composition preserves worst-case interval certificates across arbitrary multi-stage cascades. -/
theorem posIntervalECat_core_lift_and_composite_enclosure
    {F : Type u} [OrderedField F]
    (f g : IntervalTransferHom F) (I : PosInterval F) {x : F} (hx : I.mem x) :
    let coreCat := smcToCoreUCat (PosIntervalECat F)
    let fg := coreCat.comp (A := ()) (B := ()) (C := ()) f g
    (fg.mapBox I).mem (fg.eval x) ∧
    coreCat.equiv (coreCat.comp (coreCat.id ()) fg) fg := by
  intro coreCat fg
  exact ⟨fg.box_sound I x hx, coreCat.id_comp fg⟩

/-! ## Part 3: 4-Family Declarative Requirement DSL (Zero Manual Schematic AST!) -/

/-- Declarative requirement for a DC-DC or linear regulated power board (`0` pre-solved components!). -/
structure PowerRegulatorReq where
  vInMinMv        : Nat
  vInMaxMv        : Nat
  vOutTargetMv    : Nat
  vOutTolPermille : Nat
  iLoadMaxMa      : Nat
  vRippleMaxMv    : Nat
  tAmbMaxC        : Nat
deriving Repr, DecidableEq

/-- Supported precision analog filter and constant-impedance AFE response classes. -/
inductive AnalogAfeKind where
  | sallenKeyLowPass2ndOrder
  | sallenKeyHighPass2ndOrder
  | passiveTwinTNotch
  | constantZBridgedT
deriving Repr, DecidableEq

/-- Declarative requirement for an active or passive analog signal-conditioning board. -/
structure AnalogFilterAfeReq where
  afeKind       : AnalogAfeKind
  fCharHz       : Nat
  z0Ohm         : Nat
  attenPermille : Nat
  tolPermille   : Nat
  vSupplyMv     : Nat
deriving Repr, DecidableEq

/-- Declarative requirement for a regulated digital CMOS clock/PWM timer & ESD-protected GPIO board. -/
structure DigitalTimerIoReq where
  vInMinMv        : Nat
  vInMaxMv        : Nat
  vLogicMv        : Nat
  fClockHz        : Nat
  freqTolPermille : Nat
  iGpioMaxMa      : Nat
  tAmbMaxC        : Nat
deriving Repr, DecidableEq

/-- Unified 4-family functional requirement specification accepted by the Turnkey PCBA Compiler. -/
inductive BoardRequirementSpec where
  | dcPowerBoard       (req : PowerRegulatorReq)
  | analogAfeBoard     (req : AnalogFilterAfeReq)
  | poweredAnalogBoard (pwr : PowerRegulatorReq) (afe : AnalogFilterAfeReq)
  | digitalTimerBoard  (req : DigitalTimerIoReq)
deriving Repr, DecidableEq

/-! ## Part 4: Pin-Complete Multi-Net Schematic IR & Compliance / Cost Model -/

/-- Synthesized electrical net carrying peak voltage (for IPC-2221B clearance) and peak current
    (for IPC-2152 trace width sizing). Net `0` is canonically `"GND"`. -/
structure SchemNet where
  netId   : Nat
  netName : String
  vPeakMv : Nat
  iPeakMa : Nat
deriving DecidableEq

/-- Synthesized physical COTS component instance with explicit pin-to-net bindings and operating stress. -/
structure SynthesizedCompInst where
  refDes    : String
  part      : OrderableCotsPart
  vOpPeakMv : Nat
  iOpPeakMa : Nat
  pOpPeakMw : Nat
  pinNets   : List (Nat × Nat)
deriving DecidableEq

/-- Synthesized topology tag recording which circuit architecture Lean automatically discovered. -/
inductive SynthesizedArchKind where
  | archLowDropoutLinear
  | archSynchronousBuck
  | archActiveSallenKeyLowPass
  | archActiveSallenKeyHighPass
  | archPassiveTwinTNotch
  | archConstantZBridgedT
  | archPoweredSallenKeySystem
  | archRegulatedCmosTimerIo
  | archMultiStageSystem
deriving Repr, DecidableEq

/-- Complete synthesized multi-pin COTS schematic netlist with certified operating envelope & BOM cost. -/
structure SynthesizedSchematic where
  boardTitle         : String
  archKind           : SynthesizedArchKind
  nets               : List SchemNet
  components         : List SynthesizedCompInst
  vOutWorstMinMv     : Nat
  vOutWorstMaxMv     : Nat
  rippleWorstMv      : Nat
  fCharWorstMinHz    : Nat
  fCharWorstMaxHz    : Nat
  maxJunctionTempMc  : Nat
  costVal            : TurnkeyCostVal
deriving DecidableEq

/-- Total turnkey PCBA assembly cost (unit placements + deduplicated Extended feeder fees) in µUSD. -/
def schemTurnkeyCostMicroUsd (s : SynthesizedSchematic) : Nat :=
  turnkeyTotalMicroUsd catalogFeederFeeTable s.costVal

private def listNthCatalogPart : List OrderableCotsPart → Nat → Option OrderableCotsPart
  | [], _ => none
  | p :: _, 0 => some p
  | _ :: ps, k + 1 => listNthCatalogPart ps k

/-- Lookup an `OrderableCotsPart` from `verifiedJlcpcbCatalog` by `skuIndex` (positional fast path). -/
def lookupCatalogSku (idx : Nat) : OrderableCotsPart :=
  match listNthCatalogPart verifiedJlcpcbCatalog idx with
  | some p =>
    if Nat.beq p.skuIndex idx then p
    else
      match verifiedJlcpcbCatalog.find? (fun q => Nat.beq q.skuIndex idx) with
      | some q => q
      | none => p
  | none =>
    match verifiedJlcpcbCatalog.find? (fun q => Nat.beq q.skuIndex idx) with
    | some q => q
    | none =>
      { skuIndex := 0, mpn := "0603WAF4990T5E", manufacturer := "UNI-ROYAL", lcscPart := "C23186"
        description := "RES 499 Ohm 1% 0.1W 0603", isBasicJlcpcb := true
        unitMicroUsd := 1800, feederMicroUsd := 0
        category := .resistor 499000, footprint := fpSmd0603 "R_0603_1608Metric", pinCount := 2
        tolPermille := 10, vMaxMv := 75000, iMaxMa := 500, pMaxMw := 100, rThetaJaCPerW := 400, tJMaxC := 155 }

/-- Extract resistor nominal resistance in milli-Ohms (`0` if non-resistor). -/
def resistorMilliOhm (p : OrderableCotsPart) : Nat :=
  match p.category with
  | .resistor r => r
  | _ => 0

/-- Extract capacitor ESR in milli-Ohms. -/
def capacitorEsrMohm (p : OrderableCotsPart) : Nat :=
  match p.category with
  | .capacitorC0g _ esr => esr
  | .capacitorMlccX _ esr _ => esr
  | _ => 1000

/-! ### Component & Netlist Derating, Pin-Completeness, and Worst-Case Saddle-Corner Checkers -/

/-- Check that a component instance has exact pin coverage `1..part.pinCount` mapped to declared nets,
    and satisfies strict industry derating:
    - `V_op ≤ 80% V_max` (`5 * vOp ≤ 4 * vMax`),
    - `I_op ≤ 80% I_max` (`5 * iOp ≤ 4 * iMax`),
    - `P_op ≤ 75% P_max` (`4 * pOp ≤ 3 * pMax`),
    - `T_J = T_amb + P_op * R_θJA ≤ T_Jmax` (`tAmbC * 1000 + pOpMw * rTheta ≤ tJMaxC * 1000`),
    - For power inductors, `I_pk ≤ 80% I_sat` (`5 * iOp ≤ 4 * iSat`). -/
def checkCompInstDeratingAndPinsBool (declaredNetIds : List Nat) (tAmbC : Nat)
    (inst : SynthesizedCompInst) : Bool :=
  let pinsComplete :=
    (inst.pinNets.length == inst.part.pinCount) &&
    inst.part.footprint.pads.all fun pad =>
      match inst.pinNets.find? (fun pn => pn.1 == pad.pinNumber) with
      | none => false
      | some (_, nid) => declaredNetIds.contains nid
  let vOk := Nat.ble (5 * inst.vOpPeakMv) (4 * inst.part.vMaxMv)
  let iOk := Nat.ble (5 * inst.iOpPeakMa) (4 * inst.part.iMaxMa)
  let pOk := Nat.ble (4 * inst.pOpPeakMw) (3 * inst.part.pMaxMw)
  let tjOk := Nat.ble (tAmbC * 1000 + inst.pOpPeakMw * inst.part.rThetaJaCPerW) (inst.part.tJMaxC * 1000)
  let satOk :=
    match inst.part.category with
    | .powerInductor _ _ iSatMa => Nat.ble (5 * inst.iOpPeakMa) (4 * iSatMa)
    | _ => true
  pinsComplete && vOk && iOk && pOk && tjOk && satOk

/-- Structural pairwise uniqueness check on `List Nat` (`0` dependencies on `zipIdx`). -/
def allDistinctNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinctNat xs

/-- Structural pairwise uniqueness check on `List String`. -/
def allDistinctStr : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinctStr xs

private def instPinNetOrZero (inst : SynthesizedCompInst) (pinNum : Nat) : Nat :=
  match inst.pinNets.find? (fun pn => pn.1 == pinNum) with
  | some (_, nid) => nid
  | none => 0

private def isTwoPinConnecting (inst : SynthesizedCompInst) (nA nB : Nat) : Bool :=
  let p1 := instPinNetOrZero inst 1
  let p2 := instPinNetOrZero inst 2
  ((p1 == nA) && (p2 == nB)) || ((p1 == nB) && (p2 == nA))

/-- Total DC-bias-derated capacitance (in pF) of all **undamped low-ESR (`< 200 mΩ`)** capacitors
    connected directly across `(voutNid, GND)` — used to forbid parallel bulk low-ESR MLCCs that
    would short out the `AMS1117` ESR damping zero at crossover! -/
def directLowEsrBypassCapPf (s : SynthesizedSchematic) (voutNid vOutMax : Nat) : Nat :=
  s.components.foldl (fun acc c =>
    if isTwoPinConnecting c voutNid 0 && !(Nat.ble 200 (capacitorEsrMohm c.part)) then
      acc + effectiveCapacitancePf c.part vOutMax
    else acc) 0

/-- Verify that every fixed linear LDO (`AMS1117`) in schematic `s` has:
    1. An output stabilization branch whose effective ESR sits inside the datasheet phase-margin
       tunnel `[200 mΩ, 1500 mΩ]` and whose DC-bias-derated capacitance satisfies
       `4.5 µF ≤ C_eff ≤ 44 µF` (either a high-ESR cap directly across `(VOUT, GND)` or a series
       damping resistor `R_DAMP` + bulk MLCC `C_OUT1`), AND
    2. At most `250 nF` of parallel undamped low-ESR (`< 200 mΩ`) bypass capacitance directly
       across `(VOUT, GND)` so the secondary bypass pole stays `≥ 420 kHz` without defeating `R_DAMP`! -/
def checkLdoEsrDampingStabilityBool (s : SynthesizedSchematic) : Bool :=
  s.components.all fun u =>
    match u.part.category with
    | .ldoFixedReg vNomMv _ _ =>
      let voutNid := instPinNetOrZero u 2
      let vOutMax := (vNomMv * (1000 + u.part.tolPermille) + 999) / 1000
      let directHighEsrOk :=
        s.components.any fun c =>
          let cEff := effectiveCapacitancePf c.part vOutMax
          let esr := capacitorEsrMohm c.part
          isTwoPinConnecting c voutNid 0 &&
          Nat.ble 4500000 cEff && Nat.ble cEff 44000000 && Nat.ble 200 esr && Nat.ble esr 1500
      let dampedSeriesOk :=
        s.components.any fun r =>
          match r.part.category with
          | .resistor rMohm =>
            let p1 := instPinNetOrZero r 1
            let p2 := instPinNetOrZero r 2
            let midOpt :=
              if p1 == voutNid && p2 != 0 && p2 != voutNid then some p2
              else if p2 == voutNid && p1 != 0 && p1 != voutNid then some p1
              else none
            match midOpt with
            | none => false
            | some midNid =>
              s.components.any fun c =>
                let cEff := effectiveCapacitancePf c.part vOutMax
                let rTot := rMohm + capacitorEsrMohm c.part
                isTwoPinConnecting c midNid 0 &&
                Nat.ble 4500000 cEff && Nat.ble cEff 44000000 && Nat.ble 200 rTot && Nat.ble rTot 1500
          | _ => false
      let parallelBypassSafe := Nat.ble (directLowEsrBypassCapPf s voutNid vOutMax) 250000
      (directHighEsrOk || dampedSeriesOk) && parallelBypassSafe
    | _ => true

/-- **Theorem TKP-S2B (`checkLdoEsrDampingStabilityBool_certifies_bode_zero_and_bypass_pole`)**:
    Connected end-to-end frequency-domain Bode stability certificate (`0` axioms):
    Whenever `checkLdoEsrDampingStabilityBool s = true`, for EVERY fixed linear LDO `u ∈ s.components`
    with `.ldoFixedReg vNomMv dropoutMv iqUa`, there exists an actual stabilizing branch in `s.components`
    with effective resistance `rEffMohm ∈ [200, 1500] mΩ` and DC-bias-derated capacitance
    `cEffPf ∈ [4.5 µF, 44 µF]` such that (using the certified enclosure $2\pi \in [6.28, 6.29]$):
    1. The stabilizing ESR zero $f_z = \frac{1}{2\pi R_{\text{eff}} C_{\text{eff}}}$ lies strictly
       inside the `[2.4 kHz, 177 kHz]` phase-margin boost window:
       `2400 * 629 * rEffMohm * cEffPf ≤ 10^17 ∧ 10^17 ≤ 177000 * 628 * rEffMohm * cEffPf`, AND
    2. Total parallel undamped low-ESR (`< 200 mΩ`) bypass capacitance directly across `(VOUT, GND)`
       satisfies `directLowEsrBypassCapPf ≤ 250 nF`, keeping the secondary parallel-bypass pole
       $f_{p,\text{byp}} = \frac{1}{2\pi R_{\text{eff}} C_{\text{byp}}} \ge 420\text{ kHz}$ strictly
       above the ESR zero window (`420000 * 629 * rEffMohm * C_byp ≤ 10^17`)! -/
theorem checkLdoEsrDampingStabilityBool_certifies_bode_zero_and_bypass_pole
    (s : SynthesizedSchematic) (hStab : checkLdoEsrDampingStabilityBool s = true)
    (u : SynthesizedCompInst) (huMem : u ∈ s.components)
    (vNomMv dropoutMv iqUa : Nat)
    (huCat : u.part.category = .ldoFixedReg vNomMv dropoutMv iqUa) :
    let voutNid := instPinNetOrZero u 2
    let vOutMax := (vNomMv * (1000 + u.part.tolPermille) + 999) / 1000
    ∃ rEffMohm cEffPf : Nat,
      200 ≤ rEffMohm ∧ rEffMohm ≤ 1500 ∧
      4500000 ≤ cEffPf ∧ cEffPf ≤ 44000000 ∧
      2400 * 629 * rEffMohm * cEffPf ≤ 100000000000000000 ∧
      100000000000000000 ≤ 177000 * 628 * rEffMohm * cEffPf ∧
      directLowEsrBypassCapPf s voutNid vOutMax ≤ 250000 ∧
      420000 * 629 * rEffMohm * directLowEsrBypassCapPf s voutNid vOutMax ≤ 100000000000000000 := by
  have hBleToLe : ∀ (a b : Nat), Nat.ble a b = true → a ≤ b := by
    intro a; induction a with
    | zero => intro b _; exact Nat.zero_le b
    | succ a ih => intro b h; cases b with | zero => exact nomatch h | succ b => exact Nat.succ_le_succ (ih b h)
  have hAnd : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := by
    intro a b h; cases a with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hOr : ∀ {a b : Bool}, (a || b) = true → a = true ∨ b = true := by
    intro a b h; cases a with | true => exact Or.inl rfl | false => exact Or.inr h
  have hAllMem : ∀ {α : Type} (p : α → Bool) (xs : List α) (x : α),
      xs.all p = true → x ∈ xs → p x = true := by
    intro α p xs x hAll hMem; induction xs with
    | nil => exact nomatch hMem
    | cons a rest ih =>
      have ⟨ha, hr⟩ := hAnd hAll
      cases hMem with
      | head => exact ha
      | tail _ ht => exact ih hr ht
  have hAnyMem : ∀ {α : Type} (p : α → Bool) (xs : List α),
      xs.any p = true → ∃ x, x ∈ xs ∧ p x = true := by
    intro α p xs hAny; induction xs with
    | nil => exact nomatch hAny
    | cons a rest ih =>
      cases hOr hAny with
      | inl ha => exact ⟨a, List.Mem.head _, ha⟩
      | inr hr =>
        have ⟨x, hx, hp⟩ := ih hr
        exact ⟨x, List.Mem.tail _ hx, hp⟩
  have hU := hAllMem _ s.components u hStab huMem
  dsimp only at hU
  rw [huCat] at hU
  dsimp only at hU
  have ⟨hBranchOr, hBypBle⟩ := hAnd hU
  have hBypLe : directLowEsrBypassCapPf s (instPinNetOrZero u 2)
      ((vNomMv * (1000 + u.part.tolPermille) + 999) / 1000) ≤ 250000 :=
    hBleToLe _ _ hBypBle
  have mkWitness : ∀ (rEff cEff : Nat),
      200 ≤ rEff → rEff ≤ 1500 → 4500000 ≤ cEff → cEff ≤ 44000000 →
      ∃ rEffMohm cEffPf : Nat,
        200 ≤ rEffMohm ∧ rEffMohm ≤ 1500 ∧
        4500000 ≤ cEffPf ∧ cEffPf ≤ 44000000 ∧
        2400 * 629 * rEffMohm * cEffPf ≤ 100000000000000000 ∧
        100000000000000000 ≤ 177000 * 628 * rEffMohm * cEffPf ∧
        directLowEsrBypassCapPf s (instPinNetOrZero u 2)
          ((vNomMv * (1000 + u.part.tolPermille) + 999) / 1000) ≤ 250000 ∧
        420000 * 629 * rEffMohm * directLowEsrBypassCapPf s (instPinNetOrZero u 2)
          ((vNomMv * (1000 + u.part.tolPermille) + 999) / 1000) ≤ 100000000000000000 := by
    intro rEff cEff hRLo hRHi hCLo hCHi
    refine ⟨rEff, cEff, hRLo, hRHi, hCLo, hCHi, ?_, ?_, hBypLe, ?_⟩
    · exact Nat.le_trans
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (2400 * 629)) hRHi) hCHi) (by decide)
    · exact Nat.le_trans (by decide)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (177000 * 628)) hRLo) hCLo)
    · exact Nat.le_trans
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (420000 * 629)) hRHi) hBypLe) (by decide)
  cases hOr hBranchOr with
  | inl hDir =>
    have ⟨c, _, hcOk⟩ := hAnyMem _ s.components hDir
    have ⟨h1, hEsrHi⟩ := hAnd hcOk
    have ⟨h2, hEsrLo⟩ := hAnd h1
    have ⟨h3, hCapHi⟩ := hAnd h2
    have ⟨_, hCapLo⟩ := hAnd h3
    exact mkWitness (capacitorEsrMohm c.part)
      (effectiveCapacitancePf c.part ((vNomMv * (1000 + u.part.tolPermille) + 999) / 1000))
      (hBleToLe _ _ hEsrLo) (hBleToLe _ _ hEsrHi) (hBleToLe _ _ hCapLo) (hBleToLe _ _ hCapHi)
  | inr hSer =>
    have ⟨r, _, hrOk⟩ := hAnyMem _ s.components hSer
    cases hrCat : r.part.category with
    | resistor rMohm =>
      rw [hrCat] at hrOk; dsimp only at hrOk
      cases hMid : (if instPinNetOrZero r 1 == instPinNetOrZero u 2 &&
                       instPinNetOrZero r 2 != 0 && instPinNetOrZero r 2 != instPinNetOrZero u 2
                    then some (instPinNetOrZero r 2)
                    else if instPinNetOrZero r 2 == instPinNetOrZero u 2 &&
                            instPinNetOrZero r 1 != 0 && instPinNetOrZero r 1 != instPinNetOrZero u 2
                    then some (instPinNetOrZero r 1)
                    else none) with
      | none => rw [hMid] at hrOk; exact nomatch hrOk
      | some midNid =>
        rw [hMid] at hrOk; dsimp only at hrOk
        have ⟨c, _, hcOk⟩ := hAnyMem _ s.components hrOk
        have ⟨h1, hEsrHi⟩ := hAnd hcOk
        have ⟨h2, hEsrLo⟩ := hAnd h1
        have ⟨h3, hCapHi⟩ := hAnd h2
        have ⟨_, hCapLo⟩ := hAnd h3
        exact mkWitness (rMohm + capacitorEsrMohm c.part)
          (effectiveCapacitancePf c.part ((vNomMv * (1000 + u.part.tolPermille) + 999) / 1000))
          (hBleToLe _ _ hEsrLo) (hBleToLe _ _ hEsrHi) (hBleToLe _ _ hCapLo) (hBleToLe _ _ hCapHi)
    | _ => rw [hrCat] at hrOk; exact nomatch hrOk

/-- Scalar corollary of `checkLdoEsrDampingStabilityBool_certifies_bode_zero_and_bypass_pole`
    bounding `R_eff_mΩ * C_eff_nF` inside `[900,000, 66,000,000]` (`[2.4 kHz, 177 kHz]` zero). -/
theorem ams1117_esr_tunnel_stability_certified
    (rDampMohm cEsrMohm cEffNf : Nat)
    (hEsrLo : 200 ≤ rDampMohm + cEsrMohm)
    (hEsrHi : rDampMohm + cEsrMohm ≤ 1500)
    (hCapLo : 4500 ≤ cEffNf)
    (hCapHi : cEffNf ≤ 44000) :
    900000 ≤ (rDampMohm + cEsrMohm) * cEffNf ∧
    (rDampMohm + cEsrMohm) * cEffNf ≤ 66000000 :=
  ⟨Nat.mul_le_mul hEsrLo hCapLo, Nat.mul_le_mul hEsrHi hCapHi⟩

/-- Structural & support-subcircuit completeness check for any `SynthesizedSchematic`:
    - Net `0` is `"GND"`, all `netId`s and `refDes` strings are pairwise distinct,
    - `costVal` equals `partsListTurnkeyCost (components.map (·.part))` identically,
    - Contains mandatory real-world bench blocks: at least one external connector (`J_`),
      at least one protection device (`F1` / `D_TVS` / `D_ESD`), decoupling capacitance,
      and ESR-tunnel output stabilization (`200..1500 mΩ`) on every `AMS1117` LDO stage! -/
def checkSchematicStructuralIntegrityBool (tAmbC : Nat) (s : SynthesizedSchematic) : Bool :=
  let netIds := s.nets.map (·.netId)
  let hasGnd0 :=
    match s.nets.find? (fun n => n.netId == 0) with
    | some n => (n.netName == "GND") && (n.vPeakMv == 0)
    | none => false
  let uniqueNets := allDistinctNat netIds && allDistinctStr (s.nets.map (·.netName))
  let uniqueRefs := allDistinctStr (s.components.map (·.refDes))
  let allCompsDerated := s.components.all (checkCompInstDeratingAndPinsBool netIds tAmbC)
  let costConsistent := (s.costVal == partsListTurnkeyCost (s.components.map (·.part)))
  let hasConnector :=
    s.components.any fun c =>
      match c.part.category with
      | .screwTerm2P | .gpioHeader4P => true
      | _ => false
  let hasProtection :=
    s.components.any fun c =>
      match c.part.category with
      | .ptcResetFuse _ _ | .tvsClampDiode _ _ | .dualEsdDiode _ => true
      | _ => false
  let hasCapacitor :=
    s.components.any fun c =>
      match c.part.category with
      | .capacitorC0g _ _ | .capacitorMlccX _ _ _ => true
      | _ => false
  hasGnd0 && uniqueNets && uniqueRefs && allCompsDerated &&
  costConsistent && hasConnector && hasProtection && hasCapacitor &&
  checkLdoEsrDampingStabilityBool s

/-- Requirement-specific worst-case electrical interval compliance predicate (`Bool`). -/
def checkSchemElectricalTargetBool (spec : BoardRequirementSpec) (s : SynthesizedSchematic) : Bool :=
  match spec with
  | .dcPowerBoard req =>
    let vLoAllow := (req.vOutTargetMv * (1000 - req.vOutTolPermille)) / 1000
    let vHiAllow := (req.vOutTargetMv * (1000 + req.vOutTolPermille) + 999) / 1000
    Nat.ble vLoAllow s.vOutWorstMinMv &&
    Nat.ble s.vOutWorstMinMv s.vOutWorstMaxMv &&
    Nat.ble s.vOutWorstMaxMv vHiAllow &&
    Nat.ble s.rippleWorstMv req.vRippleMaxMv &&
    Nat.ble s.maxJunctionTempMc 125000 &&
    checkSchematicStructuralIntegrityBool req.tAmbMaxC s
  | .analogAfeBoard req =>
    let fLoAllow := (req.fCharHz * (1000 - req.tolPermille)) / 1000
    let fHiAllow := (req.fCharHz * (1000 + req.tolPermille) + 999) / 1000
    (match req.afeKind with
     | .constantZBridgedT =>
       let gLoAllow := (req.attenPermille * (1000 - req.tolPermille)) / 1000
       let gHiAllow := (req.attenPermille * (1000 + req.tolPermille) + 999) / 1000
       Nat.ble gLoAllow s.vOutWorstMinMv && Nat.ble s.vOutWorstMaxMv gHiAllow
     | _ =>
       Nat.ble fLoAllow s.fCharWorstMinHz &&
       Nat.ble s.fCharWorstMinHz s.fCharWorstMaxHz &&
       Nat.ble s.fCharWorstMaxHz fHiAllow) &&
    checkSchematicStructuralIntegrityBool 45 s
  | .poweredAnalogBoard pwr afe =>
    let vLoAllow := (pwr.vOutTargetMv * (1000 - pwr.vOutTolPermille)) / 1000
    let vHiAllow := (pwr.vOutTargetMv * (1000 + pwr.vOutTolPermille) + 999) / 1000
    let fLoAllow := (afe.fCharHz * (1000 - afe.tolPermille)) / 1000
    let fHiAllow := (afe.fCharHz * (1000 + afe.tolPermille) + 999) / 1000
    (pwr.vOutTargetMv == afe.vSupplyMv) &&
    Nat.ble vLoAllow s.vOutWorstMinMv && Nat.ble s.vOutWorstMaxMv vHiAllow &&
    Nat.ble s.rippleWorstMv pwr.vRippleMaxMv &&
    Nat.ble fLoAllow s.fCharWorstMinHz && Nat.ble s.fCharWorstMaxHz fHiAllow &&
    checkSchematicStructuralIntegrityBool pwr.tAmbMaxC s
  | .digitalTimerBoard req =>
    let vLoAllow := (req.vLogicMv * 960) / 1000
    let vHiAllow := (req.vLogicMv * 1040) / 1000
    let fLoAllow := (req.fClockHz * (1000 - req.freqTolPermille)) / 1000
    let fHiAllow := (req.fClockHz * (1000 + req.freqTolPermille) + 999) / 1000
    Nat.ble vLoAllow s.vOutWorstMinMv && Nat.ble s.vOutWorstMaxMv vHiAllow &&
    Nat.ble fLoAllow s.fCharWorstMinHz && Nat.ble s.fCharWorstMaxHz fHiAllow &&
    checkSchematicStructuralIntegrityBool req.tAmbMaxC s

/-! ## Part 5: Candidate Topology Builders Across All 4 Hardware Families -/

/-- Build a candidate Low-Dropout Linear Regulator (`AMS1117-3.3` or `AMS1117-5.0`) board schematic
    complete with input screw terminal, PTC polyfuse, SMBJ16A TVS surge clamp, SS34 reverse-polarity
    Schottky diode, DC-bias-derated input & output MLCCs, `0.47 Ω` series ESR stabilization damping
    resistor (`R_DAMP` keeping `AMS1117` phase margin inside its `0.2–1.5 Ω` ESR stability tunnel),
    power-good green LED, and output terminal. -/
def buildCandidateLdoBoard (req : PowerRegulatorReq)
    (ldoSku fuseSku cInSku cOutSku rLedSku : Nat) : Option SynthesizedSchematic :=
  let uLdo  := lookupCatalogSku ldoSku
  let fPtc  := lookupCatalogSku fuseSku
  let dTvs  := lookupCatalogSku 28
  let dRev  := lookupCatalogSku 29
  let cIn1  := lookupCatalogSku cInSku
  let cIn2  := lookupCatalogSku 21
  let rDamp := lookupCatalogSku 39
  let cOut1 := lookupCatalogSku cOutSku
  let cOut2 := lookupCatalogSku 21
  let rLed  := lookupCatalogSku rLedSku
  let dLed  := lookupCatalogSku 36
  let jIn   := lookupCatalogSku 37
  let jOut  := lookupCatalogSku 37
  match uLdo.category, fPtc.category with
  | .ldoFixedReg vNomMv dropoutMv iqUa, .ptcResetFuse _ rColdMohm =>
    let vSchottkyMv := 420
    let vFuseDropMv := (req.iLoadMaxMa * rColdMohm) / 1000
    -- Verify minimum input headroom above dropout after reverse Schottky + PTC fuse drops
    if req.vInMinMv < vNomMv + dropoutMv + vSchottkyMv + vFuseDropMv then none
    else
      let vOutMin := (vNomMv * (1000 - uLdo.tolPermille)) / 1000
      let vOutMax := (vNomMv * (1000 + uLdo.tolPermille) + 999) / 1000
      let cEffOutPf := effectiveCapacitancePf cOut1 vOutMax
      let rEffEsrMohm := resistorMilliOhm rDamp + capacitorEsrMohm cOut1
      -- Require >= 4.5 uF DC-bias-derated effective capacitance and 200..1500 mOhm ESR damping tunnel
      if (cEffOutPf < 4500000) || (rEffEsrMohm < 200) || (rEffEsrMohm > 1500) then none
      else
        let rLedOhm := resistorMilliOhm rLed / 1000
        if rLedOhm < 330 then none
        else
          let iLedMa := if vOutMax > 2100 then (vOutMax - 2100) / rLedOhm + 1 else 1
          let iTotalInMa := req.iLoadMaxMa + iLedMa + iqUa / 1000 + 1
          let vInProtMax := if req.vInMaxMv > 300 then req.vInMaxMv - 300 else req.vInMaxMv
          let pLdoMw := ((vInProtMax - vOutMin) * (req.iLoadMaxMa + iLedMa)) / 1000 + 10
          let pSchottkyMw := (vSchottkyMv * iTotalInMa) / 1000 + 5
          let pFuseMw := (iTotalInMa * iTotalInMa * rColdMohm) / 1000000 + 2
          let pLedResMw := (iLedMa * iLedMa * rLedOhm) / 1000 + 1
          let tjLdoMc := req.tAmbMaxC * 1000 + pLdoMw * uLdo.rThetaJaCPerW
          let nets : List SchemNet :=
            [ { netId := 0, netName := "GND",      vPeakMv := 0,            iPeakMa := iTotalInMa }
            , { netId := 1, netName := "VIN_RAW",  vPeakMv := req.vInMaxMv, iPeakMa := iTotalInMa }
            , { netId := 2, netName := "VIN_FUSE", vPeakMv := req.vInMaxMv, iPeakMa := iTotalInMa }
            , { netId := 3, netName := "VIN_PROT", vPeakMv := vInProtMax,   iPeakMa := iTotalInMa }
            , { netId := 4, netName := "VOUT_REG", vPeakMv := vOutMax,      iPeakMa := req.iLoadMaxMa + iLedMa }
            , { netId := 5, netName := "LED_MID",  vPeakMv := 2200,         iPeakMa := iLedMa }
            , { netId := 6, netName := "LDO_DAMP", vPeakMv := vOutMax,      iPeakMa := 150 } ]
          let comps : List SynthesizedCompInst :=
            [ { refDes := "J_IN",   part := jIn,   vOpPeakMv := req.vInMaxMv, iOpPeakMa := iTotalInMa, pOpPeakMw := 5,           pinNets := [(1, 1), (2, 0)] }
            , { refDes := "F1",     part := fPtc,  vOpPeakMv := req.vInMaxMv, iOpPeakMa := iTotalInMa, pOpPeakMw := pFuseMw,     pinNets := [(1, 1), (2, 2)] }
            , { refDes := "D_TVS",  part := dTvs,  vOpPeakMv := req.vInMaxMv, iOpPeakMa := 5,          pOpPeakMw := 5,           pinNets := [(1, 2), (2, 0)] }
            , { refDes := "D_REV",  part := dRev,  vOpPeakMv := req.vInMaxMv, iOpPeakMa := iTotalInMa, pOpPeakMw := pSchottkyMw, pinNets := [(1, 3), (2, 2)] }
            , { refDes := "C_IN1",  part := cIn1,  vOpPeakMv := vInProtMax,   iOpPeakMa := 100,        pOpPeakMw := 5,           pinNets := [(1, 3), (2, 0)] }
            , { refDes := "C_IN2",  part := cIn2,  vOpPeakMv := vInProtMax,   iOpPeakMa := 50,         pOpPeakMw := 2,           pinNets := [(1, 3), (2, 0)] }
            , { refDes := "U1",     part := uLdo,  vOpPeakMv := vInProtMax,   iOpPeakMa := req.iLoadMaxMa + iLedMa, pOpPeakMw := pLdoMw,
                pinNets := [(1, 0), (2, 4), (3, 3), (4, 4)] }
            , { refDes := "R_DAMP", part := rDamp, vOpPeakMv := vOutMax,      iOpPeakMa := 150,        pOpPeakMw := 11,          pinNets := [(1, 4), (2, 6)] }
            , { refDes := "C_OUT1", part := cOut1, vOpPeakMv := vOutMax,      iOpPeakMa := 150,        pOpPeakMw := 5,           pinNets := [(1, 6), (2, 0)] }
            , { refDes := "C_OUT2", part := cOut2, vOpPeakMv := vOutMax,      iOpPeakMa := 50,         pOpPeakMw := 2,           pinNets := [(1, 4), (2, 0)] }
            , { refDes := "R_LED",  part := rLed,  vOpPeakMv := vOutMax,      iOpPeakMa := iLedMa,     pOpPeakMw := pLedResMw,   pinNets := [(1, 4), (2, 5)] }
            , { refDes := "D_LED",  part := dLed,  vOpPeakMv := 2200,         iOpPeakMa := iLedMa,     pOpPeakMw := (2100 * iLedMa) / 1000 + 1, pinNets := [(1, 0), (2, 5)] }
            , { refDes := "J_OUT",  part := jOut,  vOpPeakMv := vOutMax,      iOpPeakMa := req.iLoadMaxMa, pOpPeakMw := 5,       pinNets := [(1, 4), (2, 0)] } ]
          some
            { boardTitle        := "Turnkey Low-Noise Protected Linear LDO Power Supply"
              archKind          := .archLowDropoutLinear
              nets              := nets
              components        := comps
              vOutWorstMinMv    := vOutMin
              vOutWorstMaxMv    := vOutMax
              rippleWorstMv     := 5
              fCharWorstMinHz   := 0
              fCharWorstMaxHz   := 0
              maxJunctionTempMc := tjLdoMc
              costVal           := partsListTurnkeyCost (comps.map (·.part)) }
  | _, _ => none

/-- Build a candidate Synchronous Buck Regulator (`TPS563201DDCR`, `580 kHz`, `V_ref = 768 mV ± 1%`)
    board schematic with full input protection (`PTC + SMBJ16A + SS34`), DC-bias-derated input & output
    MLCC banks, `100 nF` bootstrap capacitor, shielded power inductor (`SWPA4020`), exact saddle-corner
    feedback divider `(R_FBT, R_FBB)`, power-good LED, and screw terminals. -/
def buildCandidateSyncBuckBoard (req : PowerRegulatorReq)
    (fuseSku indSku rTopSku rBotSku cOutSku rLedSku : Nat) : Option SynthesizedSchematic :=
  let uBuck := lookupCatalogSku 33
  let fPtc  := lookupCatalogSku fuseSku
  let dTvs  := lookupCatalogSku 28
  let dRev  := lookupCatalogSku 29
  let cIn1  := lookupCatalogSku 22
  let cIn2  := lookupCatalogSku 21
  let cBst  := lookupCatalogSku 21
  let lPwr  := lookupCatalogSku indSku
  let rTop  := lookupCatalogSku rTopSku
  let rBot  := lookupCatalogSku rBotSku
  let cOut1 := lookupCatalogSku cOutSku
  let cOut2 := lookupCatalogSku cOutSku
  let rLed  := lookupCatalogSku rLedSku
  let dLed  := lookupCatalogSku 36
  let jIn   := lookupCatalogSku 37
  let jOut  := lookupCatalogSku 37
  match uBuck.category, fPtc.category, lPwr.category with
  | .syncBuckReg vRefMv fSwKhz rHiMohm rLoMohm, .ptcResetFuse _ rColdMohm, .powerInductor indNh dcrMohm _ =>
    let vSchottkyMv := 420
    let vInMinReg := if req.vInMinMv > vSchottkyMv + 100 then req.vInMinMv - vSchottkyMv - 100 else 0
    -- TPS563201 UVLO requires >= 4500 mV at VIN pin and step-down headroom V_in_min >= V_out + 1200 mV
    if (vInMinReg < 4500) || (vInMinReg < req.vOutTargetMv + 1200) then none
    else
      let rTopM := resistorMilliOhm rTop
      let rBotM := resistorMilliOhm rBot
      if (rTopM == 0) || (rBotM == 0) then none
      else
        -- Exact saddle-corner feedback bounds (Theorem TKP-S1):
        -- V_out_min = V_ref_min * (R_top_min + R_bot_max) / R_bot_max
        -- V_out_max = V_ref_max * (R_top_max + R_bot_min) / R_bot_min
        let vRefMinUm := vRefMv * (1000 - uBuck.tolPermille)
        let vRefMaxUm := vRefMv * (1000 + uBuck.tolPermille)
        let aLo := (rTopM / 1000) * (1000 - rTop.tolPermille)
        let aHi := (rTopM / 1000) * (1000 + rTop.tolPermille)
        let bLo := (rBotM / 1000) * (1000 - rBot.tolPermille)
        let bHi := (rBotM / 1000) * (1000 + rBot.tolPermille)
        if (bLo == 0) || (bHi == 0) then none
        else
          let vOutMin := (vRefMinUm * (aLo + bHi)) / (1000 * bHi)
          let vOutMax := (vRefMaxUm * (aHi + bLo) + 1000 * bLo - 1) / (1000 * bLo)
          let vInProtMax := if req.vInMaxMv > 300 then req.vInMaxMv - 300 else req.vInMaxMv
          -- Peak inductor ripple at V_in_max: dI_L (mA) = V_out * (V_in - V_out) * 10^6 / (L_nH * f_kHz * V_in)
          let dIlMa :=
            if vInProtMax > vOutMax then
              (vOutMax * (vInProtMax - vOutMax) * 1000) / ((indNh / 1000) * fSwKhz * vInProtMax) + 25
            else 150
          let rLedOhm := resistorMilliOhm rLed / 1000
          if rLedOhm < 330 then none
          else
            let iLedMa := if vOutMax > 2100 then (vOutMax - 2100) / rLedOhm + 1 else 1
            let iLoadTotMa := req.iLoadMaxMa + iLedMa + 2
            let iIndPeakMa := iLoadTotMa + dIlMa / 2
            -- Antitone DC-bias-derated output capacitance at upper voltage corner vOutMax (Theorem TKP-S3)!
            let cOutEffPf := 2 * effectiveCapacitancePf cOut1 vOutMax
            if cOutEffPf < 6000000 then none
            else
              let esrParMohm := (capacitorEsrMohm cOut1 + 1) / 2
              -- Worst-case output voltage ripple (mV) = dI_L * ESR_par + dI_L / (8 * f_sw * C_eff)
              let vRipEsrMv := (dIlMa * esrParMohm) / 1000 + 1
              let vRipCapMv := (dIlMa * 1000000) / (8 * fSwKhz * (cOutEffPf / 1000)) + 2
              let vRippleTotMv := vRipEsrMv + vRipCapMv
              let iInAvgMa := (iLoadTotMa * vOutMax) / vInMinReg + 35
              let rEffMohm := (rHiMohm * vOutMax + rLoMohm * (vInProtMax - vOutMax)) / vInProtMax
              let pBuckCondMw := (iLoadTotMa * iLoadTotMa * rEffMohm) / 1000000
              let pBuckSwMw := (vInProtMax * iLoadTotMa * fSwKhz) / 150000000 + 65
              let pBuckTotMw := pBuckCondMw + pBuckSwMw
              let pIndMw := (iLoadTotMa * iLoadTotMa * dcrMohm) / 1000000 + 15
              let pSchottkyMw := (vSchottkyMv * iInAvgMa) / 1000 + 5
              let pFuseMw := (iInAvgMa * iInAvgMa * rColdMohm) / 1000000 + 2
              let tjBuckMc := req.tAmbMaxC * 1000 + pBuckTotMw * uBuck.rThetaJaCPerW
              let nets : List SchemNet :=
                [ { netId := 0, netName := "GND",      vPeakMv := 0,              iPeakMa := iIndPeakMa }
                , { netId := 1, netName := "VIN_RAW",  vPeakMv := req.vInMaxMv,   iPeakMa := iInAvgMa }
                , { netId := 2, netName := "VIN_FUSE", vPeakMv := req.vInMaxMv,   iPeakMa := iInAvgMa }
                , { netId := 3, netName := "VIN_PROT", vPeakMv := vInProtMax,     iPeakMa := iIndPeakMa }
                , { netId := 4, netName := "SW_NODE",  vPeakMv := vInProtMax,     iPeakMa := iIndPeakMa }
                , { netId := 5, netName := "VBST",     vPeakMv := vInProtMax + 5500, iPeakMa := 50 }
                , { netId := 6, netName := "VFB",      vPeakMv := 900,            iPeakMa := 2 }
                , { netId := 7, netName := "VOUT_REG", vPeakMv := vOutMax,        iPeakMa := iLoadTotMa }
                , { netId := 8, netName := "LED_MID",  vPeakMv := 2200,           iPeakMa := iLedMa } ]
              let comps : List SynthesizedCompInst :=
                [ { refDes := "J_IN",   part := jIn,   vOpPeakMv := req.vInMaxMv, iOpPeakMa := iInAvgMa,   pOpPeakMw := 8,           pinNets := [(1, 1), (2, 0)] }
                , { refDes := "F1",     part := fPtc,  vOpPeakMv := req.vInMaxMv, iOpPeakMa := iInAvgMa,   pOpPeakMw := pFuseMw,     pinNets := [(1, 1), (2, 2)] }
                , { refDes := "D_TVS",  part := dTvs,  vOpPeakMv := req.vInMaxMv, iOpPeakMa := 5,          pOpPeakMw := 5,           pinNets := [(1, 2), (2, 0)] }
                , { refDes := "D_REV",  part := dRev,  vOpPeakMv := req.vInMaxMv, iOpPeakMa := iInAvgMa,   pOpPeakMw := pSchottkyMw, pinNets := [(1, 3), (2, 2)] }
                , { refDes := "C_IN1",  part := cIn1,  vOpPeakMv := vInProtMax,   iOpPeakMa := 600,        pOpPeakMw := 15,          pinNets := [(1, 3), (2, 0)] }
                , { refDes := "C_IN2",  part := cIn2,  vOpPeakMv := vInProtMax,   iOpPeakMa := 150,        pOpPeakMw := 5,           pinNets := [(1, 3), (2, 0)] }
                , { refDes := "U1",     part := uBuck, vOpPeakMv := vInProtMax,   iOpPeakMa := iIndPeakMa, pOpPeakMw := pBuckTotMw,
                    pinNets := [(1, 0), (2, 4), (3, 3), (4, 6), (5, 3), (6, 5)] }
                , { refDes := "C_BST",  part := cBst,  vOpPeakMv := 6000,         iOpPeakMa := 50,         pOpPeakMw := 2,           pinNets := [(1, 5), (2, 4)] }
                , { refDes := "L1",     part := lPwr,  vOpPeakMv := vInProtMax,   iOpPeakMa := iIndPeakMa, pOpPeakMw := pIndMw,      pinNets := [(1, 4), (2, 7)] }
                , { refDes := "C_OUT1", part := cOut1, vOpPeakMv := vOutMax,      iOpPeakMa := dIlMa,      pOpPeakMw := 12,          pinNets := [(1, 7), (2, 0)] }
                , { refDes := "C_OUT2", part := cOut2, vOpPeakMv := vOutMax,      iOpPeakMa := dIlMa,      pOpPeakMw := 12,          pinNets := [(1, 7), (2, 0)] }
                , { refDes := "R_FBT",  part := rTop,  vOpPeakMv := vOutMax,      iOpPeakMa := 1,          pOpPeakMw := 2,           pinNets := [(1, 7), (2, 6)] }
                , { refDes := "R_FBB",  part := rBot,  vOpPeakMv := 900,          iOpPeakMa := 1,          pOpPeakMw := 1,           pinNets := [(1, 6), (2, 0)] }
                , { refDes := "R_LED",  part := rLed,  vOpPeakMv := vOutMax,      iOpPeakMa := iLedMa,     pOpPeakMw := (iLedMa * iLedMa * rLedOhm) / 1000 + 1, pinNets := [(1, 7), (2, 8)] }
                , { refDes := "D_LED",  part := dLed,  vOpPeakMv := 2200,         iOpPeakMa := iLedMa,     pOpPeakMw := (2100 * iLedMa) / 1000 + 1, pinNets := [(1, 0), (2, 8)] }
                , { refDes := "J_OUT",  part := jOut,  vOpPeakMv := vOutMax,      iOpPeakMa := req.iLoadMaxMa, pOpPeakMw := 8,       pinNets := [(1, 7), (2, 0)] } ]
              some
                { boardTitle        := "Turnkey High-Efficiency Protected Synchronous Buck Power Supply"
                  archKind          := .archSynchronousBuck
                  nets              := nets
                  components        := comps
                  vOutWorstMinMv    := vOutMin
                  vOutWorstMaxMv    := vOutMax
                  rippleWorstMv     := vRippleTotMv
                  fCharWorstMinHz   := 0
                  fCharWorstMaxHz   := 0
                  maxJunctionTempMc := tjBuckMc
                  costVal           := partsListTurnkeyCost (comps.map (·.part)) }
  | _, _, _ => none

/-- Build a candidate Precision Analog Filter / Constant-Z AFE board across all 4 AFE topologies:
    - `sallenKeyLowPass2ndOrder` / `sallenKeyHighPass2ndOrder` (active single-supply `MCP6002` with
      Op-Amp A buffering `V_DD / 2` virtual ground and Op-Amp B realizing the 2nd-order Sallen-Key filter),
    - `passiveTwinTNotch` (6-element `R-R-2C / C-C-R/2` Twin-T interference notch + `BAV99` ESD clamp),
    - `constantZBridgedT` (constant-resistance `R0` Bridged-T attenuator + load + `BAV99` ESD clamp). -/
def buildCandidateAnalogAfeBoard (req : AnalogFilterAfeReq)
    (rMainSku cMainSku : Nat) : Option SynthesizedSchematic :=
  let rMain := lookupCatalogSku rMainSku
  let cMain := lookupCatalogSku cMainSku
  let dEsd  := lookupCatalogSku 30
  let cDec1 := lookupCatalogSku 21
  let cDec2 := lookupCatalogSku 22
  let jIn   := lookupCatalogSku 37
  let jOut  := lookupCatalogSku 37
  let rOhm  := resistorMilliOhm rMain / 1000
  let cPf   := effectiveCapacitancePf cMain (req.vSupplyMv / 2 + 1000)
  match req.afeKind with
  | .sallenKeyLowPass2ndOrder | .sallenKeyHighPass2ndOrder =>
    if (rOhm == 0) || (cPf == 0) || (req.vSupplyMv < 2700) || (req.vSupplyMv > 5500) then none
    else
      let uOp   := lookupCatalogSku 34
      let rBias := rMain -- Reuses rMain SKU for V_DD/2 divider to save Extended feeder setup fee!
      let rAcIn := lookupCatalogSku 12
      -- f_c = 1 / (2 * pi * R * C) ≈ 159,154,943 / (R_ohm * C_nF) = 159,154,943,000 / (R_ohm * C_pF)
      let rLo := (rOhm * (1000 - rMain.tolPermille)) / 1000
      let rHi := (rOhm * (1000 + rMain.tolPermille) + 999) / 1000
      let cLo := (cPf * (1000 - cMain.tolPermille)) / 1000
      let cHi := (cPf * (1000 + cMain.tolPermille) + 999) / 1000
      if (rLo * cLo == 0) || (rHi * cHi == 0) then none
      else
        let fMinHz := 159154943000 / (rHi * cHi)
        let fMaxHz := (159154943000 + rLo * cLo - 1) / (rLo * cLo)
        let isLp := (req.afeKind == .sallenKeyLowPass2ndOrder)
        let nets : List SchemNet :=
          [ { netId := 0, netName := "GND",        vPeakMv := 0,             iPeakMa := 25 }
          , { netId := 1, netName := "VDD_AFE",    vPeakMv := req.vSupplyMv, iPeakMa := 25 }
          , { netId := 2, netName := "AFE_IN",     vPeakMv := req.vSupplyMv, iPeakMa := 10 }
          , { netId := 3, netName := "VBIAS_DIV",  vPeakMv := req.vSupplyMv / 2 + 100, iPeakMa := 2 }
          , { netId := 4, netName := "VBIAS_BUF",  vPeakMv := req.vSupplyMv / 2 + 100, iPeakMa := 5 }
          , { netId := 5, netName := "SK_AC_IN",   vPeakMv := req.vSupplyMv, iPeakMa := 5 }
          , { netId := 6, netName := "SK_MID",     vPeakMv := req.vSupplyMv, iPeakMa := 5 }
          , { netId := 7, netName := "SK_POS_IN",  vPeakMv := req.vSupplyMv, iPeakMa := 5 }
          , { netId := 8, netName := "AFE_OUT",    vPeakMv := req.vSupplyMv, iPeakMa := 15 } ]
        let skComps : List SynthesizedCompInst :=
          if isLp then
            [ { refDes := "R_SK1", part := rMain, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 2, pOpPeakMw := 2, pinNets := [(1, 5), (2, 6)] }
            , { refDes := "R_SK2", part := rMain, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 2, pOpPeakMw := 2, pinNets := [(1, 6), (2, 7)] }
            , { refDes := "C_SK1", part := cMain, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 2, pOpPeakMw := 1, pinNets := [(1, 6), (2, 8)] }
            , { refDes := "C_SK2", part := cMain, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 2, pOpPeakMw := 1, pinNets := [(1, 7), (2, 4)] } ]
          else
            [ { refDes := "C_SK1", part := cMain, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 2, pOpPeakMw := 1, pinNets := [(1, 5), (2, 6)] }
            , { refDes := "C_SK2", part := cMain, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 2, pOpPeakMw := 1, pinNets := [(1, 6), (2, 7)] }
            , { refDes := "R_SK1", part := rMain, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 2, pOpPeakMw := 2, pinNets := [(1, 6), (2, 8)] }
            , { refDes := "R_SK2", part := rMain, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 2, pOpPeakMw := 2, pinNets := [(1, 7), (2, 4)] } ]
        let baseComps : List SynthesizedCompInst :=
          [ { refDes := "J_PWR",  part := jIn,   vOpPeakMv := req.vSupplyMv, iOpPeakMa := 25, pOpPeakMw := 2, pinNets := [(1, 1), (2, 0)] }
          , { refDes := "J_SIG",  part := jIn,   vOpPeakMv := req.vSupplyMv, iOpPeakMa := 10, pOpPeakMw := 2, pinNets := [(1, 2), (2, 0)] }
          , { refDes := "D_ESD",  part := dEsd,  vOpPeakMv := req.vSupplyMv, iOpPeakMa := 5,  pOpPeakMw := 2, pinNets := [(1, 0), (2, 1), (3, 2)] }
          , { refDes := "C_DEC1", part := cDec1, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 15, pOpPeakMw := 1, pinNets := [(1, 1), (2, 0)] }
          , { refDes := "C_DEC2", part := cDec2, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 25, pOpPeakMw := 2, pinNets := [(1, 1), (2, 0)] }
          , { refDes := "R_VB1",  part := rBias, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 1,  pOpPeakMw := 2, pinNets := [(1, 1), (2, 3)] }
          , { refDes := "R_VB2",  part := rBias, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 1,  pOpPeakMw := 2, pinNets := [(1, 3), (2, 0)] }
          , { refDes := "C_VB",   part := cDec1, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 5,  pOpPeakMw := 1, pinNets := [(1, 3), (2, 0)] }
          , { refDes := "C_CIN",  part := cDec2, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 5,  pOpPeakMw := 1, pinNets := [(1, 2), (2, 5)] }
          , { refDes := "R_BIN",  part := rAcIn, vOpPeakMv := req.vSupplyMv, iOpPeakMa := 1,  pOpPeakMw := 1, pinNets := [(1, 5), (2, 4)] }
          , { refDes := "U_AFE",  part := uOp,   vOpPeakMv := req.vSupplyMv, iOpPeakMa := 12, pOpPeakMw := 45,
              pinNets := [(1, 4), (2, 4), (3, 3), (4, 0), (5, 7), (6, 8), (7, 8), (8, 1)] } ] ++
          skComps ++
          [ { refDes := "J_OUT",  part := jOut,  vOpPeakMv := req.vSupplyMv, iOpPeakMa := 15, pOpPeakMw := 2, pinNets := [(1, 8), (2, 0)] } ]
        some
          { boardTitle        := if isLp then "Turnkey Single-Supply Sallen-Key 2nd-Order Low-Pass AFE"
                                 else "Turnkey Single-Supply Sallen-Key 2nd-Order High-Pass AFE"
            archKind          := if isLp then .archActiveSallenKeyLowPass else .archActiveSallenKeyHighPass
            nets              := nets
            components        := baseComps
            vOutWorstMinMv    := req.vSupplyMv / 2 - 50
            vOutWorstMaxMv    := req.vSupplyMv / 2 + 50
            rippleWorstMv     := 2
            fCharWorstMinHz   := fMinHz
            fCharWorstMaxHz   := fMaxHz
            maxJunctionTempMc := 45000 + 45 * uOp.rThetaJaCPerW
            costVal           := partsListTurnkeyCost (baseComps.map (·.part)) }
  | .passiveTwinTNotch =>
    -- Classic 6-element Twin-T Notch (`R, R, R/2` via 2 parallel `R`s for zero extra SKU feeder + exact matching,
    -- and `C, C, 2C` via 2 parallel `C`s!): 8 symmetric matched elements from just 2 SKUs!
    if (rOhm == 0) || (cPf == 0) then none
    else
      let rLo := (rOhm * (1000 - rMain.tolPermille)) / 1000
      let rHi := (rOhm * (1000 + rMain.tolPermille) + 999) / 1000
      let cLo := (cPf * (1000 - cMain.tolPermille)) / 1000
      let cHi := (cPf * (1000 + cMain.tolPermille) + 999) / 1000
      if (rLo * cLo == 0) || (rHi * cHi == 0) then none
      else
        let fMinHz := 159154943000 / (rHi * cHi)
        let fMaxHz := (159154943000 + rLo * cLo - 1) / (rLo * cLo)
        let nets : List SchemNet :=
          [ { netId := 0, netName := "GND",        vPeakMv := 0,    iPeakMa := 20 }
          , { netId := 1, netName := "NOTCH_IN",   vPeakMv := 5000, iPeakMa := 15 }
          , { netId := 2, netName := "TT_LOW_MID", vPeakMv := 5000, iPeakMa := 10 }
          , { netId := 3, netName := "TT_HI_MID",  vPeakMv := 5000, iPeakMa := 10 }
          , { netId := 4, netName := "NOTCH_OUT",  vPeakMv := 5000, iPeakMa := 15 }
          , { netId := 5, netName := "ESD_CLAMP",  vPeakMv := 5000, iPeakMa := 10 } ]
        let comps : List SynthesizedCompInst :=
          [ { refDes := "J_IN",   part := jIn,   vOpPeakMv := 5000, iOpPeakMa := 15, pOpPeakMw := 2, pinNets := [(1, 1), (2, 0)] }
          , { refDes := "D_ESD",  part := dEsd,  vOpPeakMv := 5000, iOpPeakMa := 5,  pOpPeakMw := 2, pinNets := [(1, 0), (2, 5), (3, 1)] }
          , { refDes := "C_ESD",  part := cDec1, vOpPeakMv := 5000, iOpPeakMa := 10, pOpPeakMw := 1, pinNets := [(1, 5), (2, 0)] }
          , { refDes := "R_TT1",  part := rMain, vOpPeakMv := 5000, iOpPeakMa := 5,  pOpPeakMw := 5, pinNets := [(1, 1), (2, 2)] }
          , { refDes := "R_TT2",  part := rMain, vOpPeakMv := 5000, iOpPeakMa := 5,  pOpPeakMw := 5, pinNets := [(1, 2), (2, 4)] }
          , { refDes := "C_TT3A", part := cMain, vOpPeakMv := 5000, iOpPeakMa := 5,  pOpPeakMw := 1, pinNets := [(1, 2), (2, 0)] }
          , { refDes := "C_TT3B", part := cMain, vOpPeakMv := 5000, iOpPeakMa := 5,  pOpPeakMw := 1, pinNets := [(1, 2), (2, 0)] }
          , { refDes := "C_TT1",  part := cMain, vOpPeakMv := 5000, iOpPeakMa := 5,  pOpPeakMw := 1, pinNets := [(1, 1), (2, 3)] }
          , { refDes := "C_TT2",  part := cMain, vOpPeakMv := 5000, iOpPeakMa := 5,  pOpPeakMw := 1, pinNets := [(1, 3), (2, 4)] }
          , { refDes := "R_TT3A", part := rMain, vOpPeakMv := 5000, iOpPeakMa := 5,  pOpPeakMw := 5, pinNets := [(1, 3), (2, 0)] }
          , { refDes := "R_TT3B", part := rMain, vOpPeakMv := 5000, iOpPeakMa := 5,  pOpPeakMw := 5, pinNets := [(1, 3), (2, 0)] }
          , { refDes := "J_OUT",  part := jOut,  vOpPeakMv := 5000, iOpPeakMa := 15, pOpPeakMw := 2, pinNets := [(1, 4), (2, 0)] } ]
        some
          { boardTitle        := "Turnkey Matched Single-SKU Twin-T Interference Notch & ESD AFE"
            archKind          := .archPassiveTwinTNotch
            nets              := nets
            components        := comps
            vOutWorstMinMv    := 0
            vOutWorstMaxMv    := 0
            rippleWorstMv     := 0
            fCharWorstMinHz   := fMinHz
            fCharWorstMaxHz   := fMaxHz
            maxJunctionTempMc := 46000
            costVal           := partsListTurnkeyCost (comps.map (·.part)) }
  | .constantZBridgedT =>
    -- Constant-resistance R0 = 100 Ohm Bridged-T attenuator (gain = R0 / (R0 + Z1) = 1/2 when Z1 = Z2 = R0)
    -- with ESD clamp, RF bypass decoupling cap, and 100 Ohm matched termination!
    if rOhm != req.z0Ohm then none
    else
      let rLo := (rOhm * (1000 - rMain.tolPermille)) / 1000
      let rHi := (rOhm * (1000 + rMain.tolPermille) + 999) / 1000
      if (rLo + rHi == 0) then none
      else
        -- Exact opposite-corner Bridged-T gain bounds (Theorem TKP-S2):
        let gMinPermille := (1000 * rLo) / (rHi + rLo)
        let gMaxPermille := (1000 * rHi + rLo + rHi - 1) / (rLo + rHi)
        let nets : List SchemNet :=
          [ { netId := 0, netName := "GND",       vPeakMv := 0,    iPeakMa := 50 }
          , { netId := 1, netName := "RF_IN",     vPeakMv := 5000, iPeakMa := 50 }
          , { netId := 2, netName := "BT_MID",    vPeakMv := 3500, iPeakMa := 35 }
          , { netId := 3, netName := "RF_OUT",    vPeakMv := 2600, iPeakMa := 30 }
          , { netId := 4, netName := "ESD_CLAMP", vPeakMv := 5000, iPeakMa := 10 } ]
        let comps : List SynthesizedCompInst :=
          [ { refDes := "J_IN",    part := jIn,   vOpPeakMv := 5000, iOpPeakMa := 50, pOpPeakMw := 2,  pinNets := [(1, 1), (2, 0)] }
          , { refDes := "D_ESD",   part := dEsd,  vOpPeakMv := 5000, iOpPeakMa := 5,  pOpPeakMw := 2,  pinNets := [(1, 0), (2, 4), (3, 1)] }
          , { refDes := "C_ESD",   part := cDec1, vOpPeakMv := 5000, iOpPeakMa := 10, pOpPeakMw := 1,  pinNets := [(1, 4), (2, 0)] }
          , { refDes := "R_ARM1",  part := rMain, vOpPeakMv := 2500, iOpPeakMa := 25, pOpPeakMw := 25, pinNets := [(1, 1), (2, 2)] }
          , { refDes := "R_ARM2",  part := rMain, vOpPeakMv := 2500, iOpPeakMa := 25, pOpPeakMw := 25, pinNets := [(1, 2), (2, 3)] }
          , { refDes := "R_BRDG",  part := rMain, vOpPeakMv := 2500, iOpPeakMa := 25, pOpPeakMw := 25, pinNets := [(1, 1), (2, 3)] }
          , { refDes := "R_SHNT",  part := rMain, vOpPeakMv := 2500, iOpPeakMa := 25, pOpPeakMw := 25, pinNets := [(1, 2), (2, 0)] }
          , { refDes := "R_TERM",  part := rMain, vOpPeakMv := 2500, iOpPeakMa := 25, pOpPeakMw := 25, pinNets := [(1, 3), (2, 0)] }
          , { refDes := "J_OUT",   part := jOut,  vOpPeakMv := 2600, iOpPeakMa := 30, pOpPeakMw := 2,  pinNets := [(1, 3), (2, 0)] } ]
        some
          { boardTitle        := "Turnkey Constant-Resistance Zobel Bridged-T Precision RF/Sensor AFE"
            archKind          := .archConstantZBridgedT
            nets              := nets
            components        := comps
            vOutWorstMinMv    := gMinPermille
            vOutWorstMaxMv    := gMaxPermille
            rippleWorstMv     := 0
            fCharWorstMinHz   := req.fCharHz
            fCharWorstMaxHz   := req.fCharHz
            maxJunctionTempMc := 45000 + 25 * rMain.rThetaJaCPerW
            costVal           := partsListTurnkeyCost (comps.map (·.part)) }

/-! ## Part 6: Port-Typed Schematic Netlist E-Category (`PcbaSchemECat`) & Submodular Composition -/

/-- Electrical port boundary signature `(nominalVoltageMv, maxCurrentMa)`. -/
structure PcbaPortSig where
  nominalVoltageMv : Nat
  maxCurrentMa     : Nat
deriving Repr, DecidableEq

/-- Prefix and shift internal net IDs of a downstream stage `s2` when gluing its supply/input net
    `inNet2` directly onto upstream stage `s1`'s output rail `outNet1` (sharing `GND = 0`). -/
def glueDownstreamNetId (offset outNet1 inNet2 nid : Nat) : Nat :=
  if nid == 0 then 0
  else if nid == inNet2 then outNet1
  else offset + nid

/-- Compose an upstream power/conditioning schematic `s1` (`outNet1`) with a downstream schematic `s2`
    (`inNet2`, removing `s2`'s redundant external `J_PWR` connector and sharing `GND` + Extended SKUs!). -/
def composePoweredSchematics (title : String) (arch : SynthesizedArchKind)
    (s1 : SynthesizedSchematic) (outNet1 : Nat)
    (s2 : SynthesizedSchematic) (inNet2 : Nat) : SynthesizedSchematic :=
  let netOffset := s1.nets.foldl (fun m n => if m < n.netId then n.netId else m) 0 + 10
  let hasLdoUpstream :=
    s1.components.any fun c =>
      match c.part.category with | .ldoFixedReg _ _ _ => true | _ => false
  let s1CompsFiltered := s1.components.filter (fun c => c.refDes != "J_OUT")
  let s2CompsFiltered :=
    s2.components.filter (fun c => (c.refDes != "J_PWR") && (!hasLdoUpstream || (c.refDes != "C_DEC2")))
  let s2NetsMapped :=
    (s2.nets.filter (fun n => (n.netId != 0) && (n.netId != inNet2))).map fun n =>
      { netId   := netOffset + n.netId
        netName := "S2_" ++ n.netName
        vPeakMv := n.vPeakMv
        iPeakMa := n.iPeakMa }
  let s2CompsMapped :=
    s2CompsFiltered.map fun c =>
      { refDes    := "A_" ++ c.refDes
        part      := c.part
        vOpPeakMv := c.vOpPeakMv
        iOpPeakMa := c.iOpPeakMa
        pOpPeakMw := c.pOpPeakMw
        pinNets   := c.pinNets.map fun (p, nid) => (p, glueDownstreamNetId netOffset outNet1 inNet2 nid) }
  let allComps := s1CompsFiltered ++ s2CompsMapped
  { boardTitle        := title
    archKind          := arch
    nets              := s1.nets ++ s2NetsMapped
    components        := allComps
    vOutWorstMinMv    := s1.vOutWorstMinMv
    vOutWorstMaxMv    := s1.vOutWorstMaxMv
    rippleWorstMv     := s1.rippleWorstMv
    fCharWorstMinHz   := s2.fCharWorstMinHz
    fCharWorstMaxHz   := s2.fCharWorstMaxHz
    maxJunctionTempMc := if s1.maxJunctionTempMc ≤ s2.maxJunctionTempMc then s2.maxJunctionTempMc else s1.maxJunctionTempMc
    costVal           := partsListTurnkeyCost (allComps.map (·.part)) }

/-- Build a candidate Regulated Digital CMOS Timer / PWM Logic-IO board (`TLC555CDR` + regulated rail +
    POR reset pull-up + C0G timing tank + control-pin filter + `BAV99` ESD + 4-pin GPIO header). -/
def buildCandidateDigitalTimerBoard (req : DigitalTimerIoReq)
    (pwrSchem : SynthesizedSchematic) (pwrOutNet : Nat)
    (raSku rbSku ctSku : Nat) : Option SynthesizedSchematic :=
  let u555  := lookupCatalogSku 35
  let rPor  := lookupCatalogSku 5
  let rA    := lookupCatalogSku raSku
  let rB    := lookupCatalogSku rbSku
  let cT    := lookupCatalogSku ctSku
  let cCont := lookupCatalogSku 19
  let cDec  := lookupCatalogSku 21
  let dEsd  := lookupCatalogSku 30
  let jGpio := lookupCatalogSku 38
  let raOhm := resistorMilliOhm rA / 1000
  let rbOhm := resistorMilliOhm rB / 1000
  let ctPf  := effectiveCapacitancePf cT req.vLogicMv
  if (raOhm < 1000) || (rbOhm < 1000) || (ctPf == 0) then none
  else
    -- CMOS 555 astable frequency: f = 1 / (ln(2) * (R_A + 2*R_B) * C_T) ≈ 1,442,695,040,889 / ((R_A + 2*R_B)_ohm * C_T_pF)
    let rSumLo := ((raOhm * (1000 - rA.tolPermille)) + 2 * (rbOhm * (1000 - rB.tolPermille))) / 1000
    let rSumHi := ((raOhm * (1000 + rA.tolPermille)) + 2 * (rbOhm * (1000 + rB.tolPermille)) + 999) / 1000
    let cLo := (ctPf * (1000 - cT.tolPermille)) / 1000
    let cHi := (ctPf * (1000 + cT.tolPermille) + 999) / 1000
    if (rSumLo * cLo == 0) || (rSumHi * cHi == 0) then none
    else
      let fMinHz := (1442695040889 * (1000 - u555.tolPermille)) / (1000 * rSumHi * cHi)
      let fMaxHz := (1442695040889 * (1000 + u555.tolPermille) + 1000 * rSumLo * cLo - 1) / (1000 * rSumLo * cLo)
      let vddMax := pwrSchem.vOutWorstMaxMv
      let digSub : SynthesizedSchematic :=
        { boardTitle        := "CMOS Timer Core"
          archKind          := .archRegulatedCmosTimerIo
          nets :=
            [ { netId := 0, netName := "GND",       vPeakMv := 0,      iPeakMa := req.iGpioMaxMa + 20 }
            , { netId := 1, netName := "VDD_LOGIC", vPeakMv := vddMax, iPeakMa := req.iGpioMaxMa + 20 }
            , { netId := 2, netName := "TMR_RST",   vPeakMv := vddMax, iPeakMa := 2 }
            , { netId := 3, netName := "TMR_DISCH", vPeakMv := vddMax, iPeakMa := 10 }
            , { netId := 4, netName := "TMR_TANK",  vPeakMv := vddMax, iPeakMa := 5 }
            , { netId := 5, netName := "TMR_CONT",  vPeakMv := vddMax, iPeakMa := 2 }
            , { netId := 6, netName := "CLK_PWM",   vPeakMv := vddMax, iPeakMa := req.iGpioMaxMa } ]
          components :=
            [ { refDes := "J_PWR",  part := lookupCatalogSku 37, vOpPeakMv := vddMax, iOpPeakMa := 20, pOpPeakMw := 1, pinNets := [(1, 1), (2, 0)] }
            , { refDes := "C_UDEC", part := cDec,  vOpPeakMv := vddMax, iOpPeakMa := 20, pOpPeakMw := 1, pinNets := [(1, 1), (2, 0)] }
            , { refDes := "R_POR",  part := rPor,  vOpPeakMv := vddMax, iOpPeakMa := 1,  pOpPeakMw := 2, pinNets := [(1, 1), (2, 2)] }
            , { refDes := "R_TMRA", part := rA,    vOpPeakMv := vddMax, iOpPeakMa := 3,  pOpPeakMw := 5, pinNets := [(1, 1), (2, 3)] }
            , { refDes := "R_TMRB", part := rB,    vOpPeakMv := vddMax, iOpPeakMa := 3,  pOpPeakMw := 5, pinNets := [(1, 3), (2, 4)] }
            , { refDes := "C_TMRC", part := cT,    vOpPeakMv := vddMax, iOpPeakMa := 3,  pOpPeakMw := 1, pinNets := [(1, 4), (2, 0)] }
            , { refDes := "C_CONT", part := cCont, vOpPeakMv := vddMax, iOpPeakMa := 1,  pOpPeakMw := 1, pinNets := [(1, 5), (2, 0)] }
            , { refDes := "U_TMR",  part := u555,  vOpPeakMv := vddMax, iOpPeakMa := req.iGpioMaxMa + 5, pOpPeakMw := 55,
                pinNets := [(1, 0), (2, 4), (3, 6), (4, 2), (5, 5), (6, 4), (7, 3), (8, 1)] }
            , { refDes := "D_ESD",  part := dEsd,  vOpPeakMv := vddMax, iOpPeakMa := 5,  pOpPeakMw := 2, pinNets := [(1, 0), (2, 1), (3, 6)] }
            , { refDes := "J_GPIO", part := jGpio, vOpPeakMv := vddMax, iOpPeakMa := req.iGpioMaxMa, pOpPeakMw := 5,
                pinNets := [(1, 1), (2, 6), (3, 4), (4, 0)] } ]
          vOutWorstMinMv    := pwrSchem.vOutWorstMinMv
          vOutWorstMaxMv    := pwrSchem.vOutWorstMaxMv
          rippleWorstMv     := pwrSchem.rippleWorstMv
          fCharWorstMinHz   := fMinHz
          fCharWorstMaxHz   := fMaxHz
          maxJunctionTempMc := req.tAmbMaxC * 1000 + 55 * u555.rThetaJaCPerW
          costVal           := TurnkeyCostVal.zero }
      some (composePoweredSchematics
              "Turnkey Regulated CMOS Precision Clock/PWM & Protected GPIO Logic Board"
              .archRegulatedCmosTimerIo pwrSchem pwrOutNet digSub 1)

/-- Pointwise bit lookup in a `SkuMask` (`false` beyond explicit list length). -/
def skuMaskTest : SkuMask → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => skuMaskTest bs k

/-- Padded pointwise equivalence on `SkuMask` (`0` axioms, `0` `funext`). -/
def skuMaskEquiv (m1 m2 : SkuMask) : Prop :=
  ∀ k : Nat, skuMaskTest m1 k = skuMaskTest m2 k

theorem skuMaskEquiv_refl (m : SkuMask) : skuMaskEquiv m m :=
  fun _ => rfl

theorem skuMaskEquiv_symm {m1 m2 : SkuMask} (h : skuMaskEquiv m1 m2) : skuMaskEquiv m2 m1 :=
  fun k => (h k).symm

theorem skuMaskEquiv_trans {m1 m2 m3 : SkuMask}
    (h1 : skuMaskEquiv m1 m2) (h2 : skuMaskEquiv m2 m3) : skuMaskEquiv m1 m3 :=
  fun k => (h1 k).trans (h2 k)

theorem skuMaskUnion_right_nil : ∀ (m : SkuMask), skuMaskUnion m [] = m
  | [] => rfl
  | _ :: _ => rfl

private theorem skuMaskTest_union :
    ∀ (m1 m2 : SkuMask) (k : Nat),
      skuMaskTest (skuMaskUnion m1 m2) k = (skuMaskTest m1 k || skuMaskTest m2 k)
  | [], m2, k => by
    change skuMaskTest m2 k = (false || skuMaskTest m2 k)
    cases skuMaskTest m2 k <;> rfl
  | x :: _, [], 0 => by
    change x = (x || false)
    cases x <;> rfl
  | _ :: xs, [], k + 1 => by
    change skuMaskTest xs k = (skuMaskTest xs k || false)
    cases skuMaskTest xs k <;> rfl
  | _ :: _, _ :: _, 0 => rfl
  | _ :: xs, _ :: ys, k + 1 => skuMaskTest_union xs ys k

theorem skuMaskUnion_congr {a1 a2 b1 b2 : SkuMask}
    (ha : skuMaskEquiv a1 a2) (hb : skuMaskEquiv b1 b2) :
    skuMaskEquiv (skuMaskUnion a1 b1) (skuMaskUnion a2 b2) :=
  fun k => by
    rw [skuMaskTest_union a1 b1 k, skuMaskTest_union a2 b2 k, ha k, hb k]

theorem skuMaskUnion_assoc_equiv (m1 m2 m3 : SkuMask) :
    skuMaskEquiv (skuMaskUnion (skuMaskUnion m1 m2) m3) (skuMaskUnion m1 (skuMaskUnion m2 m3)) :=
  fun k => by
    rw [skuMaskTest_union, skuMaskTest_union, skuMaskTest_union, skuMaskTest_union]
    cases skuMaskTest m1 k <;> cases skuMaskTest m2 k <;> cases skuMaskTest m3 k <;> rfl

theorem skuFeederFee_nil_left : ∀ (m : SkuMask), skuFeederFee [] m = 0
  | [] => rfl
  | _ :: _ => rfl

private theorem skuFeederFee_allFalse_zero :
    ∀ (fees : List Nat) (m : SkuMask),
      (∀ k : Nat, skuMaskTest m k = false) → skuFeederFee fees m = 0
  | [], m, _ => skuFeederFee_nil_left m
  | _ :: _, [], _ => rfl
  | w :: ws, b :: bs, h => by
    have hb : b = false := h 0
    subst hb
    change (if false then w else 0) + skuFeederFee ws bs = 0
    have hIf : (if false then w else 0) = 0 := rfl
    rw [hIf, Nat.zero_add]
    exact skuFeederFee_allFalse_zero ws bs (fun k => h (k + 1))

theorem skuFeederFee_congr_of_equiv :
    ∀ (fees : List Nat) {m1 m2 : SkuMask},
      skuMaskEquiv m1 m2 → skuFeederFee fees m1 = skuFeederFee fees m2
  | [], m1, m2, _ => by rw [skuFeederFee_nil_left m1, skuFeederFee_nil_left m2]
  | w :: ws, [], m2, h =>
    (skuFeederFee_allFalse_zero (w :: ws) m2 (fun k => (h k).symm)).symm
  | w :: ws, x :: xs, [], h =>
    skuFeederFee_allFalse_zero (w :: ws) (x :: xs) (fun k => h k)
  | w :: ws, x :: xs, y :: ys, h => by
    have h0 : x = y := h 0
    have htl : skuMaskEquiv xs ys := fun k => h (k + 1)
    change (if x then w else 0) + skuFeederFee ws xs =
      (if y then w else 0) + skuFeederFee ws ys
    rw [h0, skuFeederFee_congr_of_equiv ws htl]

/-- Morphism in `PcbaSchemECat`: a port-typed multi-pin schematic netlist stage carrying its placed
    parts and exact SKU-set cost valuation. -/
structure PcbaSchemHom (A B : PcbaPortSig) where
  stageParts : List OrderableCotsPart
  cost       : TurnkeyCostVal

/-- Boundary power-envelope span `(A.nominalVoltageMv * A.maxCurrentMa, B.nominalVoltageMv * B.maxCurrentMa)`
    of any `PcbaSchemHom A B`. -/
def PcbaSchemHom.portPowerEnvelopeUw {A B : PcbaPortSig} (_ : PcbaSchemHom A B) : Nat × Nat :=
  (A.nominalVoltageMv * A.maxCurrentMa, B.nominalVoltageMv * B.maxCurrentMa)

theorem cotsList_length_append :
    ∀ (xs ys : List OrderableCotsPart), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys => by
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [cotsList_length_append xs ys, Nat.succ_add]

/-- Setoid-enriched E-Category of composable multi-pin COTS schematic stages (`0` axioms). -/
def PcbaSchemECat : smc_ECategory PcbaPortSig where
  Hom := PcbaSchemHom
  equiv := fun f g =>
    f.cost.unitMicroUsd = g.cost.unitMicroUsd ∧
    skuMaskEquiv f.cost.activeSkus g.cost.activeSkus ∧
    f.stageParts.length = g.stageParts.length
  id := fun _ =>
    { stageParts := []
      cost       := TurnkeyCostVal.zero }
  comp := fun f g =>
    { stageParts := f.stageParts ++ g.stageParts
      cost       := TurnkeyCostVal.combine f.cost g.cost }
  equiv_refl := fun f => ⟨rfl, skuMaskEquiv_refl f.cost.activeSkus, rfl⟩
  equiv_symm := fun ⟨h1, h2, h3⟩ =>
    ⟨h1.symm, skuMaskEquiv_symm h2, h3.symm⟩
  equiv_trans := fun ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ =>
    ⟨h1.trans k1, skuMaskEquiv_trans h2 k2, h3.trans k3⟩
  comp_congr := fun {_ _ _} {f1 f2 g1 g2} ⟨hu1, hm1, hl1⟩ ⟨hu2, hm2, hl2⟩ => by
    refine ⟨?_, skuMaskUnion_congr hm1 hm2, ?_⟩
    · dsimp only [TurnkeyCostVal.combine]; rw [hu1, hu2]
    · dsimp only; rw [cotsList_length_append, cotsList_length_append, hl1, hl2]
  id_comp := fun f => by
    dsimp only [TurnkeyCostVal.combine, TurnkeyCostVal.zero]
    exact ⟨Nat.zero_add f.cost.unitMicroUsd, skuMaskEquiv_refl f.cost.activeSkus, rfl⟩
  comp_id := fun f => by
    dsimp only [TurnkeyCostVal.combine, TurnkeyCostVal.zero]
    refine ⟨Nat.add_zero f.cost.unitMicroUsd, ?_, ?_⟩
    · rw [skuMaskUnion_right_nil f.cost.activeSkus]; exact skuMaskEquiv_refl _
    · rw [cotsList_length_append]; exact Nat.add_zero f.stageParts.length
  assoc := fun f g h => by
    dsimp only [TurnkeyCostVal.combine]
    exact ⟨Nat.add_assoc f.cost.unitMicroUsd g.cost.unitMicroUsd h.cost.unitMicroUsd,
      skuMaskUnion_assoc_equiv f.cost.activeSkus g.cost.activeSkus h.cost.activeSkus,
      by rw [cotsList_length_append, cotsList_length_append, cotsList_length_append, cotsList_length_append, Nat.add_assoc]⟩

end TurnkeyPcba

end AxiomaticCircuits
