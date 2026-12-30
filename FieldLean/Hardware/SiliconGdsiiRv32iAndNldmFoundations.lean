import FieldLean.Hardware.SynchronousStreamCoalgebra
import FieldLean.Hardware.GdsiiGerberVerilogCodecs
import FieldLean.Hardware.Rv32iFiveStagePipeline
import FieldLean.Hardware.TurnkeyPcbaFoundryCodecs

set_option autoImplicit false

/-!
# Silicon GDSII Real8, Signed Gerber FSLA33, Manhattan Channel Clique, RV32I & NLDM STA Foundations

Zero-axiom constructive hardware foundations across RS-274X `FSLAX33Y33` signed fixed-decimal
codecs, 2D Manhattan (`L1`) wirelength & monotone-trunk optimality, GDSII v6.0 Excess-64 base-16
`Real8` binary floating-point scaling, horizontal channel-routing clique density bounds, RV32I
32-bit `LUI+ADDI` sign-compensated constant synthesis & two's-complement MSB-bias arithmetic, and
VLSI Liberty `2×2` NLDM bilinear static-timing convex-hull enclosure (`0` axioms).
-/

namespace AxiomaticCircuits.TurnkeyPcba

/-- `encodeFixedDecDigits width` has exact length `width`, left inverse `decodeFixedDecDigits`, and injectivity `< 10^width`. -/
theorem encodeFixedDecDigits_inj_below_pow10 (width : Nat) :
    (∀ n : Nat, (encodeFixedDecDigits width n).length = width) ∧
    (∀ n : Nat, n < pow10Nat width → decodeFixedDecDigits (encodeFixedDecDigits width n) = some n) ∧
    (∀ n1 n2 : Nat, n1 < pow10Nat width → n2 < pow10Nat width →
      encodeFixedDecDigits width n1 = encodeFixedDecDigits width n2 → n1 = n2) := by
  have hLen : ∀ (k n : Nat), (encodeFixedDecDigits k n).length = k := by
    intro k; induction k with | zero => intro _; rfl | succ k ih => intro n; exact congrArg Nat.succ (ih (VerifiedFoundry.ediv n 10))
  have hDigit : ∀ (u : Nat), u < 10 → decodeDecDigitChar (decDigitChar u) = some u := by
    intro u hu; revert hu
    cases u with | zero => intro _; rfl | succ u => cases u with | zero => intro _; rfl | succ u =>
    cases u with | zero => intro _; rfl | succ u => cases u with | zero => intro _; rfl | succ u =>
    cases u with | zero => intro _; rfl | succ u => cases u with | zero => intro _; rfl | succ u =>
    cases u with | zero => intro _; rfl | succ u => cases u with | zero => intro _; rfl | succ u =>
    cases u with | zero => intro _; rfl | succ u => cases u with | zero => intro _; rfl | succ u =>
    intro h; exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 10 u) h)
  have hTenPos : 0 < 10 := Nat.succ_pos 9
  have hDec : ∀ (k v : Nat), v < pow10Nat k → decodeFixedDecDigits (encodeFixedDecDigits k v) = some v := by
    intro k; induction k with
    | zero => intro v hv; cases v with | zero => rfl | succ m => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le m)) hv)
    | succ k ih =>
      intro v hv; dsimp only [encodeFixedDecDigits, decodeFixedDecDigits]
      have hRem := hDigit (VerifiedFoundry.emod v 10) (VerifiedFoundry.emod_lt v 10 hTenPos)
      have hDivLt : VerifiedFoundry.ediv v 10 < pow10Nat k := by
        have hle := Nat.le_add_right (10 * VerifiedFoundry.ediv v 10) (VerifiedFoundry.emod v 10)
        rw [VerifiedFoundry.ediv_mod_spec v 10 hTenPos] at hle
        cases Nat.lt_or_ge (VerifiedFoundry.ediv v 10) (pow10Nat k) with
        | inl hlt => exact hlt
        | inr hge => exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 10 hge) hle) hv)
      rw [hRem, ih (VerifiedFoundry.ediv v 10) hDivLt]; dsimp only
      rw [Nat.add_comm (VerifiedFoundry.emod v 10) (10 * VerifiedFoundry.ediv v 10), VerifiedFoundry.ediv_mod_spec v 10 hTenPos]
  refine ⟨hLen width, hDec width, fun n1 n2 hn1 hn2 hEq => ?_⟩
  have h1 := hDec width n1 hn1; rw [hEq, hDec width n2 hn2] at h1; cases h1; rfl

/-- Big-endian 6-digit decimal magnitude characters for RS-274X `FSLAX33Y33` coordinates. -/
def encodeGerberMag6Chars (mag : Nat) : List Char :=
  match encodeFixedDecDigits 6 mag with | [d0, d1, d2, d3, d4, d5] => [d5, d4, d3, d2, d1, d0] | _ => []
/-- Serialize signed micrometers `|zUm| < 1000000` (`±999.999 mm`) into RS-274X `FSLAX33Y33` 6-digit format. -/
def emitSignedGerberCoord6 (zUm : Int) : Option String :=
  if zUm.natAbs < 1000000 then
    match zUm with
    | Int.ofNat 0 => some (String.mk ['0', '0', '0', '0', '0', '0'])
    | Int.ofNat (m + 1) => some (String.mk ('+' :: encodeGerberMag6Chars (m + 1)))
    | Int.negSucc m => some (String.mk ('-' :: encodeGerberMag6Chars (m + 1)))
  else none
/-- Parse RS-274X `FSLAX33Y33` signed 6-digit coordinates (`"000000"`, `"012345"`, `"+012345"`, `"-012345"`). -/
def parseSignedGerberCoord6 (s : String) : Option Int :=
  match s.data with
  | [d5, d4, d3, d2, d1, d0] => Option.map Int.ofNat (decodeFixedDecDigits [d0, d1, d2, d3, d4, d5])
  | [sign, d5, d4, d3, d2, d1, d0] =>
    if sign == '-' then Option.map (fun mag : Nat => -(Int.ofNat mag)) (decodeFixedDecDigits [d0, d1, d2, d3, d4, d5])
    else if sign == '+' then Option.map Int.ofNat (decodeFixedDecDigits [d0, d1, d2, d3, d4, d5]) else none
  | _ => none
/-- String-level RS-274X `FSLAX33Y33` sign-reflection involution (`"+dddddd" ↔ "-dddddd"`, `"000000" ↔ "000000"`). -/
def reflectSignedGerberCoord6 (s : String) : String :=
  match s.data with
  | sign :: cs => if sign == '+' then String.mk ('-' :: cs) else if sign == '-' then String.mk ('+' :: cs) else s
  | [] => s

/-- Exact RS-274X `FSLAX33Y33` signed 6-digit round-trip recovery and sign-negation reflection symmetry. -/
theorem signed_gerber_fsla33_roundtrip_and_negation_symmetry :
    (∀ zUm : Int, zUm.natAbs < 1000000 →
      ∃ str : String, emitSignedGerberCoord6 zUm = some str ∧ parseSignedGerberCoord6 str = some zUm) ∧
    (∀ (zUm : Int) (str : String), emitSignedGerberCoord6 zUm = some str → parseSignedGerberCoord6 str = some zUm) ∧
    (∀ zUm : Int, emitSignedGerberCoord6 (-zUm) = Option.map reflectSignedGerberCoord6 (emitSignedGerberCoord6 zUm)) ∧
    (∀ (zUm : Int) (str : String), emitSignedGerberCoord6 zUm = some str →
      parseSignedGerberCoord6 (reflectSignedGerberCoord6 str) = some (-zUm) ∧
      reflectSignedGerberCoord6 (reflectSignedGerberCoord6 str) = str) := by
  have hDec6 := (encodeFixedDecDigits_inj_below_pow10 6).2.1
  have hInt : ∀ z : Int, (-z).natAbs = z.natAbs ∧ -(-z) = z := by
    intro z; cases z with | negSucc _ => exact ⟨rfl, rfl⟩ | ofNat n => (cases n with | zero => exact ⟨rfl, rfl⟩ | succ _ => exact ⟨rfl, rfl⟩)
  have hBound : ∀ (zUm : Int), zUm.natAbs < 1000000 →
      ∃ str : String, emitSignedGerberCoord6 zUm = some str ∧ parseSignedGerberCoord6 str = some zUm := by
    intro zUm hIn; unfold emitSignedGerberCoord6; rw [if_pos hIn]
    cases zUm with
    | negSucc m =>
      exact ⟨String.mk ('-' :: encodeGerberMag6Chars (m + 1)), rfl,
        congrArg (Option.map (fun mag : Nat => -(Int.ofNat mag))) (hDec6 (m + 1) hIn)⟩
    | ofNat n =>
      cases n with
      | zero => exact ⟨String.mk ['0', '0', '0', '0', '0', '0'], rfl, rfl⟩
      | succ m =>
        exact ⟨String.mk ('+' :: encodeGerberMag6Chars (m + 1)), rfl,
          congrArg (Option.map Int.ofNat) (hDec6 (m + 1) hIn)⟩
  have hEmitParse : ∀ (zUm : Int) (str : String), emitSignedGerberCoord6 zUm = some str → parseSignedGerberCoord6 str = some zUm := by
    intro zUm str hEm; cases (inferInstance : Decidable (zUm.natAbs < 1000000)) with
    | isFalse hOut => unfold emitSignedGerberCoord6 at hEm; rw [if_neg hOut] at hEm; cases hEm
    | isTrue hIn =>
      cases hBound zUm hIn with | intro _ hP => cases hP with | intro hEm' hPa' =>
      rw [hEm] at hEm'; cases hEm'; exact hPa'
  have hReflect : ∀ (zUm : Int),
      emitSignedGerberCoord6 (-zUm) = Option.map reflectSignedGerberCoord6 (emitSignedGerberCoord6 zUm) := by
    intro zUm; cases (inferInstance : Decidable (zUm.natAbs < 1000000)) with
    | isFalse hOut =>
      have hOutNeg : ¬ ((-zUm).natAbs < 1000000) := by rw [(hInt zUm).1]; exact hOut
      unfold emitSignedGerberCoord6; rw [if_neg hOutNeg, if_neg hOut]; rfl
    | isTrue hIn =>
      have hInNeg : (-zUm).natAbs < 1000000 := by rw [(hInt zUm).1]; exact hIn
      unfold emitSignedGerberCoord6; rw [if_pos hInNeg, if_pos hIn]
      cases zUm with | negSucc _ => rfl | ofNat n => (cases n with | zero => rfl | succ _ => rfl)
  refine ⟨hBound, hEmitParse, hReflect, fun zUm str hEm => ?_⟩
  have hRef1 : emitSignedGerberCoord6 (-zUm) = some (reflectSignedGerberCoord6 str) :=
    Eq.trans (hReflect zUm) (congrArg (Option.map reflectSignedGerberCoord6) hEm)
  have hR2 := hReflect (-zUm); rw [(hInt zUm).2, hEm, hRef1] at hR2
  exact ⟨hEmitParse (-zUm) (reflectSignedGerberCoord6 str) hRef1,
    congrArg (fun o : Option String => match o with | some s => s | none => "") (Eq.symm hR2)⟩

/-- 1D and 2D rectilinear Manhattan (`L1`) distances and multi-hop chain wirelength. -/
def manhattanDist1D (a b : Int) : Nat := Int.natAbs (a - b)
def manhattanDist2D (p q : Int × Int) : Nat := manhattanDist1D p.1 q.1 + manhattanDist1D p.2 q.2
def manhattanChainWirelength (p : Int × Int) : List (Int × Int) → Nat
  | [] => 0
  | r :: rs => manhattanDist2D p r + manhattanChainWirelength r rs

/-- `2D` Manhattan (`L1`) symmetry, triangle inequality, and multi-hop chain lower bound (`0` axioms). -/
theorem manhattan_path_length_ge_endpoint_l1_distance
    (p q r : Int × Int) (waypoints : List (Int × Int)) :
    manhattanDist2D p q = manhattanDist2D q p ∧
    manhattanDist2D p q ≤ manhattanDist2D p r + manhattanDist2D r q ∧
    manhattanDist2D p q ≤ manhattanChainWirelength p (waypoints ++ [q]) := by
  have hSubNatAbs : ∀ (m k : Nat), (Int.subNatNat m k).natAbs ≤ m + k := by
    intro m k; unfold Int.subNatNat
    cases hk : k - m with
    | zero => exact Nat.le_trans (Nat.sub_le m k) (Nat.le_add_right m k)
    | succ d =>
      change d + 1 ≤ m + k; rw [← hk]
      exact Nat.le_trans (Nat.sub_le k m) (Nat.le_add_left k m)
  have hNatAbsAdd : ∀ (u v : Int), (u + v).natAbs ≤ u.natAbs + v.natAbs := by
    intro u v; cases u with
    | ofNat m =>
      cases v with
      | ofNat n => exact Nat.le_refl (m + n)
      | negSucc n => exact hSubNatAbs m (n + 1)
    | negSucc m =>
      cases v with
      | ofNat n =>
        change (Int.subNatNat n (m + 1)).natAbs ≤ (m + 1) + n
        rw [Nat.add_comm (m + 1) n]
        exact hSubNatAbs n (m + 1)
      | negSucc n =>
        change (m + n + 1) + 1 ≤ (m + 1) + (n + 1)
        rw [Nat.add_succ (m + 1) n, Nat.succ_add m n]
        exact Nat.le_refl _
  have hNatAbsNeg : ∀ (z : Int), (-z).natAbs = z.natAbs := by
    intro z; cases z with
    | ofNat n => cases n <;> rfl
    | negSucc _ => rfl
  have hAddLeftNeg : ∀ (b : Int), (-b) + b = 0 := fun b => by
    rw [_root_.AxiomaticCircuits.shared_235_ib_add_comm (-b) b,
        _root_.AxiomaticCircuits.shared_881_i_add_right_neg b]
  have hNegSub : ∀ (a b : Int), -(a - b) = b - a := fun a b => by
    rw [@Int.sub_eq_add_neg a b, _root_.AxiomaticCircuits.shared_781_zi_neg_add,
        _root_.AxiomaticCircuits.shared_713_zi_neg_neg,
        _root_.AxiomaticCircuits.shared_235_ib_add_comm (-a) b, ← @Int.sub_eq_add_neg b a]
  have hSubTel : ∀ (a b c : Int), (a - b) + (b - c) = a - c := fun a b c => by
    rw [@Int.sub_eq_add_neg a b, @Int.sub_eq_add_neg b c,
        _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc a (-b) (b + -c),
        ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-b) b (-c),
        hAddLeftNeg b, _root_.AxiomaticCircuits.shared_149_i_zero_add (-c),
        ← @Int.sub_eq_add_neg a c]
  have hSymm1D (a b : Int) : manhattanDist1D a b = manhattanDist1D b a := by
    unfold manhattanDist1D; rw [← hNegSub a b, hNatAbsNeg]
  have hTri1D (a b c : Int) : manhattanDist1D a c ≤ manhattanDist1D a b + manhattanDist1D b c := by
    unfold manhattanDist1D; rw [← hSubTel a b c]; exact hNatAbsAdd (a - b) (b - c)
  have hSymm2D : manhattanDist2D p q = manhattanDist2D q p := by
    unfold manhattanDist2D; rw [hSymm1D p.1 q.1, hSymm1D p.2 q.2]
  have hTri2D (u v w : Int × Int) :
      manhattanDist2D u w ≤ manhattanDist2D u v + manhattanDist2D v w := by
    unfold manhattanDist2D
    have hSum := Nat.add_le_add (hTri1D u.1 v.1 w.1) (hTri1D u.2 v.2 w.2)
    rw [Nat.add_assoc (manhattanDist1D u.1 v.1),
        ← Nat.add_assoc (manhattanDist1D v.1 w.1) (manhattanDist1D u.2 v.2),
        Nat.add_comm (manhattanDist1D v.1 w.1) (manhattanDist1D u.2 v.2),
        Nat.add_assoc (manhattanDist1D u.2 v.2),
        ← Nat.add_assoc (manhattanDist1D u.1 v.1)] at hSum
    exact hSum
  have hToQ (pts : List (Int × Int)) :
      ∀ s, manhattanDist2D s q ≤ manhattanChainWirelength s (pts ++ [q]) := by
    induction pts with
    | nil =>
      intro s; change manhattanDist2D s q ≤ manhattanDist2D s q + 0
      rw [Nat.add_zero]; exact Nat.le_refl _
    | cons w ws ih =>
      intro s
      change manhattanDist2D s q ≤ manhattanDist2D s w + manhattanChainWirelength w (ws ++ [q])
      exact Nat.le_trans (hTri2D s w q) (Nat.add_le_add_left (ih w) (manhattanDist2D s w))
  exact ⟨hSymm2D, hTri2D p r q, hToQ waypoints p⟩

/-- Nondecreasing pin X-order, horizontal trunk at `yTrunk`, and vertical pin escape stubs. -/
def MonotonePinX (x0 : Int) : List (Int × Int) → Prop
  | [] => True
  | p :: ps => x0 ≤ p.1 ∧ MonotonePinX p.1 ps
def lastPinX (x0 : Int) : List (Int × Int) → Int
  | [] => x0
  | p :: ps => lastPinX p.1 ps
def horizontalTrunkChain (yTrunk : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | p :: ps => (p.1, yTrunk) :: horizontalTrunkChain yTrunk ps
def verticalEscapeWirelength (yTrunk : Int) : List (Int × Int) → Nat
  | [] => 0
  | p :: ps => manhattanDist2D p (p.1, yTrunk) + verticalEscapeWirelength yTrunk ps
def pinStubAbsSum (yTrunk : Int) : List (Int × Int) → Nat
  | [] => 0
  | p :: ps => Int.natAbs (p.2 - yTrunk) + pinStubAbsSum yTrunk ps
def trunkAndEscapeNetWirelength (yTrunk : Int) (p0 : Int × Int) (pins : List (Int × Int)) : Nat :=
  manhattanChainWirelength (p0.1, yTrunk) (horizontalTrunkChain yTrunk pins) +
    verticalEscapeWirelength yTrunk (p0 :: pins)

/-- Monotone X-trunk optimality (`0` detour overhead) and additive vertical escape decomposition (`0` axioms). -/
theorem monotone_x_trunk_achieves_exact_span_wirelength
    (yTrunk : Int) (p0 : Int × Int) (pins : List (Int × Int)) (hMono : MonotonePinX p0.1 pins) :
    manhattanChainWirelength (p0.1, yTrunk) (horizontalTrunkChain yTrunk pins) =
      Int.natAbs (lastPinX p0.1 pins - p0.1) ∧
    manhattanChainWirelength (p0.1, yTrunk) (horizontalTrunkChain yTrunk pins) =
      manhattanDist2D (p0.1, yTrunk) (lastPinX p0.1 pins, yTrunk) ∧
    verticalEscapeWirelength yTrunk (p0 :: pins) = pinStubAbsSum yTrunk (p0 :: pins) ∧
    trunkAndEscapeNetWirelength yTrunk p0 pins =
      Int.natAbs (lastPinX p0.1 pins - p0.1) + pinStubAbsSum yTrunk (p0 :: pins) := by
  have hSubSelf : ∀ (z : Int), (z - z).natAbs = 0 := fun z => by
    rw [@Int.sub_eq_add_neg z z, _root_.AxiomaticCircuits.shared_881_i_add_right_neg z]; rfl
  have hAddLeftNeg : ∀ (b : Int), (-b) + b = 0 := fun b => by
    rw [_root_.AxiomaticCircuits.shared_235_ib_add_comm (-b) b,
        _root_.AxiomaticCircuits.shared_881_i_add_right_neg b]
  have hSubTel : ∀ (a b c : Int), (c - b) + (b - a) = c - a := fun a b c => by
    rw [@Int.sub_eq_add_neg c b, @Int.sub_eq_add_neg b a,
        _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc c (-b) (b + -a),
        ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc (-b) b (-a),
        hAddLeftNeg b, _root_.AxiomaticCircuits.shared_149_i_zero_add (-a),
        ← @Int.sub_eq_add_neg c a]
  have hNegSub : ∀ (a b : Int), -(a - b) = b - a := fun a b => by
    rw [@Int.sub_eq_add_neg a b, _root_.AxiomaticCircuits.shared_781_zi_neg_add,
        _root_.AxiomaticCircuits.shared_713_zi_neg_neg,
        _root_.AxiomaticCircuits.shared_235_ib_add_comm (-a) b, ← @Int.sub_eq_add_neg b a]
  have hNatAbsNeg : ∀ (z : Int), (-z).natAbs = z.natAbs := fun z => by
    cases z with | ofNat n => (cases n <;> rfl) | negSucc _ => rfl
  have hLeRefl : ∀ (a : Int), a ≤ a := fun a => by
    change Int.NonNeg (a - a)
    rw [@Int.sub_eq_add_neg a a, _root_.AxiomaticCircuits.shared_881_i_add_right_neg a]
    exact Int.NonNeg.mk 0
  have hNonNegOfLe : ∀ {a b : Int}, a ≤ b → ∃ m : Nat, b - a = Int.ofNat m := by
    intro a b h; change Int.NonNeg (b - a) at h
    cases hd : b - a with
    | ofNat m => exact ⟨m, rfl⟩
    | negSucc m => rw [hd] at h; cases h
  have hLeTrans : ∀ {a b c : Int}, a ≤ b → b ≤ c → a ≤ c := by
    intro a b c hab hbc
    rcases hNonNegOfLe hab with ⟨m, hm⟩
    rcases hNonNegOfLe hbc with ⟨n, hn⟩
    change Int.NonNeg (c - a)
    rw [← hSubTel a b c, hn, hm]
    exact Int.NonNeg.mk (n + m)
  have hOrderedNatAbs : ∀ {a b c : Int}, a ≤ b → b ≤ c →
      (b - a).natAbs + (c - b).natAbs = (c - a).natAbs := by
    intro a b c hab hbc
    rcases hNonNegOfLe hab with ⟨m, hm⟩
    rcases hNonNegOfLe hbc with ⟨n, hn⟩
    rw [← hSubTel a b c, hm, hn]
    change m + n = (Int.ofNat (n + m)).natAbs
    exact Nat.add_comm m n
  have hLe (ps : List (Int × Int)) : ∀ a, MonotonePinX a ps → a ≤ lastPinX a ps := by
    induction ps with
    | nil => intro a _; exact hLeRefl a
    | cons pt rest ih =>
      intro a hC; exact hLeTrans hC.1 (ih pt.1 hC.2)
  have hHoriz (a b : Int) : manhattanDist2D (a, yTrunk) (b, yTrunk) = Int.natAbs (b - a) := by
    change Int.natAbs (a - b) + Int.natAbs (yTrunk - yTrunk) = Int.natAbs (b - a)
    rw [hSubSelf yTrunk, Nat.add_zero, ← hNegSub a b, hNatAbsNeg]
  have hSpan (ps : List (Int × Int)) : ∀ a, MonotonePinX a ps →
      manhattanChainWirelength (a, yTrunk) (horizontalTrunkChain yTrunk ps) =
        Int.natAbs (lastPinX a ps - a) := by
    induction ps with
    | nil => intro a _; change 0 = Int.natAbs (a - a); exact (hSubSelf a).symm
    | cons pt rest ih =>
      intro a hC
      change manhattanDist2D (a, yTrunk) (pt.1, yTrunk) +
          manhattanChainWirelength (pt.1, yTrunk) (horizontalTrunkChain yTrunk rest) =
        Int.natAbs (lastPinX pt.1 rest - a)
      rw [hHoriz a pt.1, ih pt.1 hC.2]
      exact hOrderedNatAbs hC.1 (hLe rest pt.1 hC.2)
  have hStubs (ps : List (Int × Int)) :
      verticalEscapeWirelength yTrunk ps = pinStubAbsSum yTrunk ps := by
    induction ps with
    | nil => rfl
    | cons pt rest ih =>
      change (Int.natAbs (pt.1 - pt.1) + Int.natAbs (pt.2 - yTrunk)) +
          verticalEscapeWirelength yTrunk rest = Int.natAbs (pt.2 - yTrunk) + pinStubAbsSum yTrunk rest
      rw [hSubSelf pt.1, Nat.zero_add, ih]
  have hC1 := hSpan pins p0.1 hMono; have hC3 := hStubs (p0 :: pins)
  refine ⟨hC1, Eq.trans hC1 (Eq.symm (hHoriz p0.1 (lastPinX p0.1 pins))), hC3, ?_⟩
  unfold trunkAndEscapeNetWirelength; rw [hC1, hC3]

end AxiomaticCircuits.TurnkeyPcba

namespace AxiomaticCircuits

/-- 56-bit big-endian unsigned mantissa integer `M < 2^56` of an 8-byte GDSII v6.0 `Real8` word. -/
def gdsReal8Mantissa56 (r : GdsReal8) : Nat :=
  (((((r.m0.val * 256 + r.m1.val) * 256 + r.m2.val) * 256 + r.m3.val) * 256 + r.m4.val) * 256 +
    r.m5.val) * 256 + r.m6.val

/-- GDSII v6.0 base-16 normalization predicate: top hexadecimal nibble of `m0` is nonzero (`16 ≤ m0`). -/
def gdsReal8IsNormalized (r : GdsReal8) : Prop := 16 ≤ r.m0.val

/-- GDSII v6.0 `Real8` sign-bit negation: preserves zero (`M = 0`) and toggles bit 7 (`sign`) on nonzero words. -/
def gdsReal8Negate (r : GdsReal8) : GdsReal8 :=
  bif Nat.beq (gdsReal8Mantissa56 r) 0 then r else { r with sign := !r.sign }

/-- Exact unrounded base-16 GDSII `Real8` scaled integer mantissa valuation `M * 16 ^ exp7`. -/
def gdsReal8ScaledValuation (r : GdsReal8) : Nat := gdsReal8Mantissa56 r * (16 ^ r.exp7.val)

/-- Exact Excess-64 GDSII `Real8` rational `(numerator, denominator)` magnitude `(M * 16^exp7, 2^56 * 16^64)`. -/
def gdsReal8Excess64Rat (r : GdsReal8) : Nat × Nat := (gdsReal8ScaledValuation r, (2 ^ 56) * (16 ^ 64))

/-- Increment the 7-bit Excess-64 base-16 exponent of a `GdsReal8` word by `k` within `< 128`. -/
def gdsReal8StepExp (r : GdsReal8) (k : Nat) (hk : r.exp7.val + k < 128) : GdsReal8 :=
  { r with exp7 := ⟨r.exp7.val + k, hk⟩ }

/-- GDSII v6.0 `Real8` sign-flip involution, zero-preservation, normalized byte-0 bit-7 toggle, and magnitude invariance. -/
theorem gdsReal8_sign_flip_involution_and_magnitude_preservation (r : GdsReal8) :
    gdsReal8Negate (gdsReal8Negate r) = r ∧
    (gdsReal8Mantissa56 r = 0 → gdsReal8Negate r = r) ∧
    (gdsReal8IsNormalized r → encodeGdsReal8Bytes (gdsReal8Negate r) =
      mkU8 ((if !r.sign then 128 else 0) + r.exp7.val) :: (encodeGdsReal8Bytes r).tail) ∧
    ((gdsReal8Negate r).exp7, gdsReal8Mantissa56 (gdsReal8Negate r)) = (r.exp7, gdsReal8Mantissa56 r) := by
  have h_z_br : ∀ (x : GdsReal8), Nat.beq (gdsReal8Mantissa56 x) 0 = true → gdsReal8Negate x = x :=
    fun x hz => congrArg (fun (b : Bool) => bif b then x else { x with sign := !x.sign }) hz
  have h_nz_br : ∀ (x : GdsReal8), Nat.beq (gdsReal8Mantissa56 x) 0 = false →
      gdsReal8Negate x = { x with sign := !x.sign } :=
    fun x hnz => congrArg (fun (b : Bool) => bif b then x else { x with sign := !x.sign }) hnz
  have h_inv : gdsReal8Negate (gdsReal8Negate r) = r := by
    cases hz : Nat.beq (gdsReal8Mantissa56 r) 0 with
    | true =>
      have h1 : gdsReal8Negate r = r := h_z_br r hz
      exact Eq.trans (congrArg gdsReal8Negate h1) h1
    | false =>
      have h1 : gdsReal8Negate r = { r with sign := !r.sign } := h_nz_br r hz
      have hm : gdsReal8Mantissa56 { r with sign := !r.sign } = gdsReal8Mantissa56 r := rfl
      have hz2 : Nat.beq (gdsReal8Mantissa56 { r with sign := !r.sign }) 0 = false :=
        Eq.trans (congrArg (fun (n : Nat) => Nat.beq n 0) hm) hz
      have h2 : gdsReal8Negate { r with sign := !r.sign } =
          { { r with sign := !r.sign } with sign := !!r.sign } := h_nz_br _ hz2
      have h3 : ({ { r with sign := !r.sign } with sign := !!r.sign } : GdsReal8) = r := by
        cases r with
        | mk s e m0 m1 m2 m3 m4 m5 m6 => cases s <;> rfl
      exact Eq.trans (congrArg gdsReal8Negate h1) (Eq.trans h2 h3)
  have h_zero : gdsReal8Mantissa56 r = 0 → gdsReal8Negate r = r := fun hm0 =>
    h_z_br r (Eq.trans (congrArg (fun (n : Nat) => Nat.beq n 0) hm0) rfl)
  have h_norm_enc : gdsReal8IsNormalized r → encodeGdsReal8Bytes (gdsReal8Negate r) =
      mkU8 ((if !r.sign then 128 else 0) + r.exp7.val) :: (encodeGdsReal8Bytes r).tail := by
    intro h_norm
    have h_step : ∀ {x : Nat} (y : Nat), 0 < x → 0 < x * 256 + y := fun {x} y hx =>
      Nat.lt_of_lt_of_le (Nat.succ_pos 255 : 0 < 1 * 256)
        (Nat.le_trans (Nat.mul_le_mul_right 256 hx) (Nat.le_add_right (x * 256) y))
    have hm0_pos : 0 < r.m0.val := Nat.lt_of_lt_of_le (Nat.succ_pos 15 : 0 < 16) h_norm
    have hm_pos : 0 < gdsReal8Mantissa56 r :=
      h_step r.m6.val (h_step r.m5.val (h_step r.m4.val (h_step r.m3.val (h_step r.m2.val (h_step r.m1.val hm0_pos)))))
    have hnz : Nat.beq (gdsReal8Mantissa56 r) 0 = false := by
      cases hm_eq : gdsReal8Mantissa56 r with
      | zero => exact False.elim (Nat.lt_irrefl 0 (Eq.subst (motive := fun k => 0 < k) hm_eq hm_pos))
      | succ _ => rfl
    exact congrArg encodeGdsReal8Bytes (h_nz_br r hnz)
  have h_mag : ((gdsReal8Negate r).exp7, gdsReal8Mantissa56 (gdsReal8Negate r)) = (r.exp7, gdsReal8Mantissa56 r) := by
    cases hz : Nat.beq (gdsReal8Mantissa56 r) 0 with
    | true => rw [h_z_br r hz]
    | false => rw [h_nz_br r hz]; rfl
  exact ⟨h_inv, h_zero, h_norm_enc, h_mag⟩

/-- Incrementing the Excess-64 base-16 exponent by `k` scales integer and rational valuations by `16^k = 2^(4*k)` losslessly. -/
theorem gdsReal8_exponent_step_base16_exact_scaling (r : GdsReal8) (k : Nat) (hk : r.exp7.val + k < 128) :
    gdsReal8ScaledValuation (gdsReal8StepExp r k hk) = gdsReal8ScaledValuation r * (16 ^ k) ∧
    (gdsReal8Excess64Rat (gdsReal8StepExp r k hk)).1 * (gdsReal8Excess64Rat r).2 =
      (gdsReal8Excess64Rat r).1 * (16 ^ k) * (gdsReal8Excess64Rat (gdsReal8StepExp r k hk)).2 ∧
    ((gdsReal8StepExp r k hk).sign, gdsReal8Mantissa56 (gdsReal8StepExp r k hk)) = (r.sign, gdsReal8Mantissa56 r) ∧
    gdsReal8ScaledValuation (gdsReal8StepExp r k hk) = gdsReal8ScaledValuation r * (2 ^ (4 * k)) := by
  have h_pow : ∀ (n : Nat), 16 ^ (r.exp7.val + n) = (16 ^ r.exp7.val) * (16 ^ n) := by
    intro n
    induction n with
    | zero => exact Eq.symm (Nat.mul_one (16 ^ r.exp7.val))
    | succ m ih =>
      exact Eq.trans (congrArg (fun (t : Nat) => t * 16) ih)
        (_root_.FieldLean.Core.uNatSemiring.mul_assoc (16 ^ r.exp7.val) (16 ^ m) 16)
  have h_nib : ∀ (n : Nat), 16 ^ n = 2 ^ (4 * n) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      have h4 : ((2 ^ (4 * m)) * 2) * 2 = (2 ^ (4 * m)) * 4 :=
        _root_.FieldLean.Core.uNatSemiring.mul_assoc (2 ^ (4 * m)) 2 2
      have h8 : (((2 ^ (4 * m)) * 2) * 2) * 2 = (2 ^ (4 * m)) * 8 :=
        Eq.trans (congrArg (fun (t : Nat) => t * 2) h4)
          (_root_.FieldLean.Core.uNatSemiring.mul_assoc (2 ^ (4 * m)) 4 2)
      have h16 : ((((2 ^ (4 * m)) * 2) * 2) * 2) * 2 = (2 ^ (4 * m)) * 16 :=
        Eq.trans (congrArg (fun (t : Nat) => t * 2) h8)
          (_root_.FieldLean.Core.uNatSemiring.mul_assoc (2 ^ (4 * m)) 8 2)
      exact Eq.trans (congrArg (fun (t : Nat) => t * 16) ih) (Eq.symm h16)
  have h_scale : gdsReal8ScaledValuation (gdsReal8StepExp r k hk) = gdsReal8ScaledValuation r * (16 ^ k) :=
    Eq.trans (congrArg (fun (t : Nat) => gdsReal8Mantissa56 r * t) (h_pow k))
      (Eq.symm (_root_.FieldLean.Core.uNatSemiring.mul_assoc (gdsReal8Mantissa56 r) (16 ^ r.exp7.val) (16 ^ k)))
  have h_rat : (gdsReal8Excess64Rat (gdsReal8StepExp r k hk)).1 * (gdsReal8Excess64Rat r).2 =
      (gdsReal8Excess64Rat r).1 * (16 ^ k) * (gdsReal8Excess64Rat (gdsReal8StepExp r k hk)).2 :=
    congrArg (fun (n : Nat) => n * (gdsReal8Excess64Rat r).2) h_scale
  have h_shift : gdsReal8ScaledValuation (gdsReal8StepExp r k hk) = gdsReal8ScaledValuation r * (2 ^ (4 * k)) :=
    Eq.trans h_scale (congrArg (fun (t : Nat) => gdsReal8ScaledValuation r * t) (h_nib k))
  exact ⟨h_scale, h_rat, rfl, h_shift⟩

def chClique_stabsColumn {N : Nat} (l r : Fin N → Nat) (x : Nat) (i : Fin N) : Prop := l i ≤ x ∧ x ≤ r i
def chClique_hcgOverlap {N : Nat} (l r : Fin N → Nat) (i j : Fin N) : Prop := l i ≤ r j ∧ l j ≤ r i
def chClique_ValidTrackColoring {N T : Nat} (l r : Fin N → Nat) (track : Fin N → Fin T) : Prop :=
  ∀ i j : Fin N, i ≠ j → track i = track j → r i < l j ∨ r j < l i
private def chClique_b2n (b : Bool) : Nat := match b with | false => 0 | true => 1
private def chClique_densityAux {N : Nat} (l r : Fin N → Nat) (x : Nat) : (k : Nat) → k ≤ N → Nat
  | 0, _ => 0
  | k + 1, hk =>
    if l ⟨k, hk⟩ ≤ x ∧ x ≤ r ⟨k, hk⟩ then chClique_densityAux l r x k (Nat.le_of_succ_le hk) + 1
    else chClique_densityAux l r x k (Nat.le_of_succ_le hk)
/-- Local channel density `columnDensity(x)`: count of intervals `[l i, r i]` stabbing column `x`. -/
def chClique_columnDensity {N : Nat} (l r : Fin N → Nat) (x : Nat) : Nat := chClique_densityAux l r x N (Nat.le_refl N)
private def chClique_trackUsed {N T : Nat} (l r : Fin N → Nat) (track : Fin N → Fin T) (x t : Nat) : (k : Nat) → k ≤ N → Bool
  | 0, _ => false
  | k + 1, hk =>
    if l ⟨k, hk⟩ ≤ x ∧ x ≤ r ⟨k, hk⟩ ∧ (track ⟨k, hk⟩).val = t then true
    else chClique_trackUsed l r track x t k (Nat.le_of_succ_le hk)
private def chClique_usedTrackCount (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => chClique_usedTrackCount f m + chClique_b2n (f m)

/-- Closed horizontal intervals `[l1, r1]` and `[l2, r2]` (`l1 ≤ r1`, `l2 ≤ r2`) stabbing column `x`
    strictly overlap (`l1 ≤ r2 ∧ l2 ≤ r1`), forming a clique in the horizontal constraint graph. -/
theorem column_stabbing_intervals_pairwise_overlap
    (l1 r1 l2 r2 x : Nat) (h_wf1 : l1 ≤ r1) (h_wf2 : l2 ≤ r2)
    (h_stab1 : l1 ≤ x ∧ x ≤ r1) (h_stab2 : l2 ≤ x ∧ x ≤ r2) :
    (l1 ≤ r2 ∧ l2 ≤ r1) ∧ (l1 + l2 ≤ r1 + r2 ∧ ¬ (r1 < l2 ∨ r2 < l1)) ∧
    (∀ {N : Nat} (l r : Fin N → Nat) (i j : Fin N),
      chClique_stabsColumn l r x i → chClique_stabsColumn l r x j → chClique_hcgOverlap l r i j) := by
  have h_l1_r2 : l1 ≤ r2 := Nat.le_trans h_stab1.1 h_stab2.2; have h_l2_r1 : l2 ≤ r1 := Nat.le_trans h_stab2.1 h_stab1.2
  have h_no_sep : ¬ (r1 < l2 ∨ r2 < l1) := fun h_sep =>
    Or.elim h_sep (fun h12 => Nat.lt_irrefl l2 (Nat.lt_of_le_of_lt h_l2_r1 h12))
      (fun h21 => Nat.lt_irrefl l1 (Nat.lt_of_le_of_lt h_l1_r2 h21))
  exact ⟨⟨h_l1_r2, h_l2_r1⟩, ⟨Nat.add_le_add h_wf1 h_wf2, h_no_sep⟩,
    fun {_} _ _ _ _ hi hj => ⟨Nat.le_trans hi.1 hj.2, Nat.le_trans hj.1 hi.2⟩⟩

/-- Any valid non-overlapping track assignment `track : Fin N → Fin T` is strictly injective on
    intervals stabbing column `x`, proving the constructive pigeonhole bound `columnDensity(x) ≤ T`. -/
theorem valid_track_coloring_injective_on_column_clique_and_density_bound
    {N T : Nat} (l r : Fin N → Nat) (h_wf : ∀ i : Fin N, l i ≤ r i)
    (track : Fin N → Fin T) (h_valid : chClique_ValidTrackColoring l r track) (x : Nat) :
    let columnDensity := chClique_columnDensity l r
    (∀ i j : Fin N, chClique_stabsColumn l r x i → chClique_stabsColumn l r x j → track i = track j → i = j) ∧
    (columnDensity x ≤ T) := by
  intro columnDensity
  have h_inj : ∀ i j : Fin N, chClique_stabsColumn l r x i → chClique_stabsColumn l r x j → track i = track j → i = j :=
    fun i j hi hj h_tr => if h_eq : i = j then h_eq else False.elim
      ((column_stabbing_intervals_pairwise_overlap (l i) (r i) (l j) (r j) x
        (h_wf i) (h_wf j) hi hj).2.1.2 (h_valid i j h_eq h_tr))
  have h_ble : ∀ a b : Bool, (a = true → b = true) → chClique_b2n a ≤ chClique_b2n b := by
    intro a b; cases a <;> cases b
    · exact fun _ => Nat.le_refl 0
    · exact fun _ => Nat.zero_le 1
    · exact fun h => False.elim (Bool.noConfusion (h rfl))
    · exact fun _ => Nat.le_refl 1
  have h_cmono : ∀ (f g : Nat → Bool) (m : Nat), (∀ t, t < m → f t = true → g t = true) →
      chClique_usedTrackCount f m ≤ chClique_usedTrackCount g m := fun f g m => by
    induction m with
    | zero => exact fun _ => Nat.le_refl 0
    | succ mu ih =>
      intro hfg
      exact Nat.add_le_add (ih (fun t ht => hfg t (Nat.lt_succ_of_lt ht)))
        (h_ble (f mu) (g mu) (hfg mu (Nat.lt_succ_self mu)))
  have h_cstrict : ∀ (f g : Nat → Bool) (t0 m : Nat),
      (∀ t, t < m → f t = true → g t = true) → t0 < m → f t0 = false → g t0 = true →
      chClique_usedTrackCount f m + 1 ≤ chClique_usedTrackCount g m := fun f g t0 m => by
    induction m with
    | zero => exact fun _ ht0 _ _ => False.elim (Nat.not_lt_zero t0 ht0)
    | succ mu ih =>
      intro hfg ht0 hf0 hg0
      if h_eq : t0 = mu then
        have h_prev := h_cmono f g mu (fun t ht => hfg t (Nat.lt_succ_of_lt ht))
        have hf_mu : f mu = false := h_eq ▸ hf0; have hg_mu : g mu = true := h_eq ▸ hg0
        change (chClique_usedTrackCount f mu + chClique_b2n (f mu)) + 1 ≤ chClique_usedTrackCount g mu + chClique_b2n (g mu)
        rw [hf_mu, hg_mu]; exact Nat.add_le_add_right h_prev 1
      else
        have ht0_mu : t0 < mu := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ht0) h_eq
        have h_sum := Nat.add_le_add (ih (fun t ht => hfg t (Nat.lt_succ_of_lt ht)) ht0_mu hf0 hg0)
          (h_ble (f mu) (g mu) (hfg mu (Nat.lt_succ_self mu)))
        rw [Nat.add_right_comm (chClique_usedTrackCount f mu) 1 (chClique_b2n (f mu))] at h_sum; exact h_sum
  have h_prefix : ∀ (k : Nat) (hk : k ≤ N), chClique_densityAux l r x k hk ≤
      chClique_usedTrackCount (fun t => chClique_trackUsed l r track x t k hk) T := fun k => by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ u ih =>
      intro hu; have hu0 : u ≤ N := Nat.le_of_succ_le hu
      have h_umono : ∀ t, t < T → chClique_trackUsed l r track x t u hu0 = true →
          chClique_trackUsed l r track x t (u + 1) hu = true := fun t _ ht =>
        if h : l ⟨u, hu⟩ ≤ x ∧ x ≤ r ⟨u, hu⟩ ∧ (track ⟨u, hu⟩).val = t then if_pos h else (if_neg h).trans ht
      if hs : l ⟨u, hu⟩ ≤ x ∧ x ≤ r ⟨u, hu⟩ then
        have h_fresh : ∀ (j : Nat) (hj : j ≤ u),
            chClique_trackUsed l r track x (track ⟨u, hu⟩).val j (Nat.le_trans hj hu0) = false := fun j => by
          induction j with
          | zero => exact fun _ => rfl
          | succ v ihj =>
            intro hv; have hvN : v + 1 ≤ N := Nat.le_trans hv hu0
            have h_not : ¬ (l ⟨v, hvN⟩ ≤ x ∧ x ≤ r ⟨v, hvN⟩ ∧ (track ⟨v, hvN⟩).val = (track ⟨u, hu⟩).val) :=
              fun ⟨hlv, hrv, hteq⟩ => Nat.ne_of_lt hv (congrArg Fin.val (h_inj _ _ ⟨hlv, hrv⟩ hs (Fin.ext hteq)))
            exact (if_neg h_not).trans (ihj (Nat.le_of_succ_le hv))
        rw [show chClique_densityAux l r x (u + 1) hu = chClique_densityAux l r x u hu0 + 1 from if_pos hs]
        exact Nat.le_trans (Nat.add_le_add_right (ih hu0) 1) (h_cstrict _ _ (track ⟨u, hu⟩).val T
          h_umono (track ⟨u, hu⟩).isLt (h_fresh u (Nat.le_refl u)) (if_pos ⟨hs.1, hs.2, rfl⟩))
      else
        rw [show chClique_densityAux l r x (u + 1) hu = chClique_densityAux l r x u hu0 from if_neg hs]
        exact Nat.le_trans (ih hu0) (h_cmono _ _ T h_umono)
  have h_ub : ∀ (f : Nat → Bool) (m : Nat), chClique_usedTrackCount f m ≤ m := fun f m => by
    induction m with
    | zero => exact Nat.le_refl 0
    | succ mu ih => exact Nat.add_le_add ih (by cases f mu; exact Nat.zero_le 1; exact Nat.le_refl 1)
  exact ⟨h_inj, Nat.le_trans (h_prefix N (Nat.le_refl N)) (h_ub _ T)⟩

end AxiomaticCircuits

namespace AxiomaticCircuits.VerifiedFoundry

private def signExt12Span : Nat → Nat
  | 0 => 1
  | d + 1 => signExt12Span d + signExt12Span d

private def checkSignExt12Tree : Nat → Nat → Bool
  | 0, b => decide (signExt12To32 b = if b < 2048 then b else 2 ^ 32 - 4096 + b)
  | d + 1, b => checkSignExt12Tree d b && checkSignExt12Tree d (b + signExt12Span d)

theorem rv32i_signExt12_modular_value_characterization (lo12 : Nat) (hlo : lo12 < 4096) :
    signExt12To32 lo12 = (if lo12 < 2048 then lo12 else 2 ^ 32 - 4096 + lo12) ∧
    (lo12 < 2048 → signExt12To32 lo12 = lo12) ∧ (2048 ≤ lo12 → signExt12To32 lo12 = 2 ^ 32 - 4096 + lo12) := by
  have hAddSub : ∀ m n : Nat, m ≤ n → m + (n - m) = n := by
    intro m; induction m with
    | zero => intro n _; rw [Nat.zero_add]; exact Nat.sub_zero n
    | succ m0 ih =>
      intro n hle; cases n with
      | zero => nomatch hle
      | succ n0 =>
        rw [Nat.succ_sub_succ_eq_sub n0 m0, Nat.succ_add]
        exact congrArg Nat.succ (ih n0 (Nat.le_of_succ_le_succ hle))
  have hCancelLt : ∀ a b c : Nat, a + b < a + c → b < c := by
    intro a; induction a with
    | zero => intro b c h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
    | succ a0 ih => intro b c h; rw [Nat.succ_add, Nat.succ_add] at h; exact ih b c (Nat.lt_of_succ_lt_succ h)
  have hAnd : ∀ (x y : Bool), (x && y) = true → x = true ∧ y = true := by
    intro x _ h; cases x with
    | false => nomatch h
    | true => exact ⟨rfl, h⟩
  have hSound : ∀ d b off : Nat, checkSignExt12Tree d b = true → off < signExt12Span d →
      signExt12To32 (b + off) = (if b + off < 2048 then b + off else 2 ^ 32 - 4096 + (b + off)) := by
    intro d; induction d with
    | zero =>
      intro b off hChk hOff; cases off with
      | zero => exact of_decide_eq_true (hChk : decide (signExt12To32 b = if b < 2048 then b else 2 ^ 32 - 4096 + b) = true)
      | succ _ => nomatch (Nat.lt_of_succ_lt_succ hOff)
    | succ d0 ih =>
      intro b off hChk hOff; change off < signExt12Span d0 + signExt12Span d0 at hOff
      have hSp := hAnd (checkSignExt12Tree d0 b) (checkSignExt12Tree d0 (b + signExt12Span d0)) hChk
      cases Nat.lt_or_ge off (signExt12Span d0) with
      | inl hLt => exact ih b off hSp.1 hLt
      | inr hGe =>
        have hEq := hAddSub (signExt12Span d0) off hGe
        have hB : (b + signExt12Span d0) + (off - signExt12Span d0) = b + off := by rw [Nat.add_assoc, hEq]
        rw [← hEq] at hOff; rw [← hB]; exact ih _ _ hSp.2 (hCancelLt _ _ _ hOff)
  have hMain : signExt12To32 lo12 = (if lo12 < 2048 then lo12 else 2 ^ 32 - 4096 + lo12) := by
    have h0 := hSound 12 0 lo12 (@Eq.refl Bool true) hlo; rw [Nat.zero_add] at h0; exact h0
  exact ⟨hMain,
    fun hLt => Eq.trans hMain (if_pos hLt),
    fun hGe => Eq.trans hMain (if_neg (Nat.not_lt_of_ge hGe))⟩

def synthesizeRv32iConst32Pair (c : Nat) : Nat × Nat := (((c + 2048) / 4096) % (2 ^ 20), c % 4096)

theorem rv32i_lui_addi_sign_compensated_constant_synthesis (c : Nat) (hc : c < 2 ^ 32) :
    let hi20 := (synthesizeRv32iConst32Pair c).1; let lo12 := (synthesizeRv32iConst32Pair c).2
    hi20 < 2 ^ 20 ∧ lo12 < 4096 ∧ (hi20 * 4096 + signExt12To32 lo12) % (2 ^ 32) = c := by
  have hAddSubL : ∀ b a : Nat, (b + a) - b = a := by
    intro b; induction b with
    | zero => intro a; rw [Nat.zero_add]; exact Nat.sub_zero a
    | succ b0 ih => intro a; rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub (b0 + a) b0]; exact ih a
  have hAddSub : ∀ m n : Nat, m ≤ n → m + (n - m) = n := by
    intro m; induction m with
    | zero => intro n _; rw [Nat.zero_add]; exact Nat.sub_zero n
    | succ m0 ih =>
      intro n hle; cases n with
      | zero => nomatch hle
      | succ n0 =>
        rw [Nat.succ_sub_succ_eq_sub n0 m0, Nat.succ_add]
        exact congrArg Nat.succ (ih n0 (Nat.le_of_succ_le_succ hle))
  have hModLtId : ∀ {a b : Nat}, a < b → a % b = a := fun hLt => by
    rw [Nat.mod_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2))]
  have hDivLt0 : ∀ {a b : Nat}, a < b → a / b = 0 := fun hLt => by
    rw [Nat.div_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2))]
  have hAddMod : ∀ {a b : Nat}, 0 < b → a < b → (b + a) % b = a := by
    intro a b hb hLt
    rw [Nat.mod_eq, if_pos ⟨hb, Nat.le_add_right b a⟩, hAddSubL b a]
    exact hModLtId hLt
  have hLtDM : ∀ k x, x < k + 1 → (x / (k + 1)) * (k + 1) + x % (k + 1) = x ∧ x % (k + 1) < k + 1 :=
    fun _ _ h => by rw [hDivLt0 h, hModLtId h, Nat.zero_mul, Nat.zero_add]; exact ⟨rfl, h⟩
  have hDivMod : ∀ k fuel x : Nat, x ≤ fuel → (x / (k + 1)) * (k + 1) + x % (k + 1) = x ∧ x % (k + 1) < k + 1 := by
    intro k fuel; induction fuel with
    | zero => intro x hx; exact hLtDM k x (Nat.le_trans (Nat.succ_le_succ hx) (Nat.succ_le_succ (Nat.zero_le k)))
    | succ f ih =>
      intro x hx; cases Nat.lt_or_ge x (k + 1) with
      | inl hLt => exact hLtDM k x hLt
      | inr hGe =>
        have hSubLe : x - (k + 1) ≤ f := by
          cases x with
          | zero => nomatch hGe
          | succ x0 =>
            rw [Nat.succ_sub_succ_eq_sub x0 k]
            exact Nat.le_trans (Nat.sub_le x0 k) (Nat.le_of_succ_le_succ hx)
        have hRec := ih (x - (k + 1)) hSubLe
        rw [Nat.div_eq, if_pos ⟨Nat.zero_lt_succ k, hGe⟩, Nat.mod_eq, if_pos ⟨Nat.zero_lt_succ k, hGe⟩]
        refine ⟨?_, hRec.2⟩
        rw [_root_.FieldLean.Core.uNat_add_mul, Nat.one_mul, Nat.add_assoc,
            Nat.add_comm (k + 1) ((x - (k + 1)) % (k + 1)),
            ← Nat.add_assoc, hRec.1, Nat.add_comm (x - (k + 1)) (k + 1), hAddSub (k + 1) x hGe]
  have hPow2Pos : ∀ m : Nat, 0 < 2 ^ m := by
    intro m; induction m with
    | zero => exact Nat.succ_pos 0
    | succ m0 ih =>
      change 0 < 2 ^ m0 * 2
      rw [Nat.mul_two]
      exact Nat.lt_trans ih (Nat.lt_add_of_pos_right ih)
  have h4096Pos : 0 < 4096 := Nat.succ_pos 4095
  have h2Pow20Pos : 0 < 2 ^ 20 := hPow2Pos 20
  have h2Pow32Pos : 0 < 2 ^ 32 := hPow2Pos 32
  have hMulAddDiv : ∀ q d : Nat, d < 4096 → (q * 4096 + d) / 4096 = q := by
    intro q; induction q with
    | zero => intro d hd; rw [Nat.zero_mul, Nat.zero_add]; exact hDivLt0 hd
    | succ q0 ih =>
      intro d hd
      have hSt : (q0 + 1) * 4096 + d = 4096 + (q0 * 4096 + d) := by
        rw [_root_.FieldLean.Core.uNat_add_mul, Nat.one_mul, Nat.add_comm (q0 * 4096) 4096, Nat.add_assoc]
      rw [hSt, Nat.div_eq, if_pos ⟨h4096Pos, Nat.le_add_right 4096 _⟩, hAddSubL 4096 _, ih d hd]
  have hC : (c / 4096) * 4096 + c % 4096 = c ∧ c % 4096 < 4096 := hDivMod 4095 c c (Nat.le_refl c)
  have hHiLt : ((c + 2048) / 4096) % (2 ^ 20) < 2 ^ 20 :=
    (hDivMod (2 ^ 20 - 1) _ _ (Nat.le_refl ((c + 2048) / 4096))).2
  have hqLt : c / 4096 < 2 ^ 20 := by
    cases Nat.lt_or_ge (c / 4096) (2 ^ 20) with
    | inl hLt => exact hLt
    | inr hGe =>
      have hPowEq : (2 ^ 20) * 4096 = 2 ^ 32 := rfl
      have hMulGe : 2 ^ 32 ≤ (c / 4096) * 4096 := by
        rw [← hPowEq]; exact Nat.mul_le_mul_right 4096 hGe
      have h1 : 2 ^ 32 ≤ c := by
        rw [← hC.1]; exact Nat.le_trans hMulGe (Nat.le_add_right _ _)
      exact False.elim (Nat.lt_irrefl c (Nat.le_trans hc h1))
  refine ⟨hHiLt, hC.2, ?_⟩
  change ((((c + 2048) / 4096) % (2 ^ 20)) * 4096 + signExt12To32 (c % 4096)) % (2 ^ 32) = c
  have hSext := rv32i_signExt12_modular_value_characterization (c % 4096) hC.2
  cases Nat.lt_or_ge (c % 4096) 2048 with
  | inl hLoLt =>
    have hRemLt : c % 4096 + 2048 < 4096 := by
      have h0 := Nat.add_le_add hLoLt (Nat.le_refl 2048); rw [Nat.succ_add] at h0; exact h0
    have hEq : c + 2048 = (c / 4096) * 4096 + (c % 4096 + 2048) := by rw [← Nat.add_assoc, hC.1]
    rw [hEq, hMulAddDiv _ _ hRemLt, hModLtId hqLt, hSext.2.1 hLoLt, hC.1]; exact hModLtId hc
  | inr hLoGe =>
    have hRem : c % 4096 + 2048 = 4096 + (c % 4096 - 2048) := by
      have h0 : (2048 + (c % 4096 - 2048)) + 2048 = c % 4096 + 2048 :=
        congrArg (fun x => x + 2048) (hAddSub 2048 (c % 4096) hLoGe)
      rw [← h0, Nat.add_comm 2048 (c % 4096 - 2048), Nat.add_assoc (c % 4096 - 2048) 2048 2048]
      have h2048 : 2048 + 2048 = 4096 := rfl
      rw [h2048, Nat.add_comm (c % 4096 - 2048) 4096]
    have hC2048 : c + 2048 = (c / 4096 + 1) * 4096 + (c % 4096 - 2048) := by
      have h0 : ((c / 4096) * 4096 + c % 4096) + 2048 = c + 2048 :=
        congrArg (fun x => x + 2048) hC.1
      have hStepQ : (c / 4096) * 4096 + 4096 = (c / 4096 + 1) * 4096 := by
        rw [_root_.FieldLean.Core.uNat_add_mul (c / 4096) 1 4096, Nat.one_mul]
      rw [← h0, Nat.add_assoc ((c / 4096) * 4096) (c % 4096) 2048, hRem,
          ← Nat.add_assoc ((c / 4096) * 4096) 4096 (c % 4096 - 2048), hStepQ]
    have hDivEq : (c + 2048) / 4096 = c / 4096 + 1 := by
      rw [hC2048]; exact hMulAddDiv _ _ (Nat.le_trans (Nat.succ_le_succ (Nat.sub_le _ 2048)) hC.2)
    cases Nat.lt_or_ge (c / 4096 + 1) (2 ^ 20) with
    | inl hq1Lt =>
      have hSum32 : (c / 4096 + 1) * 4096 + (2 ^ 32 - 4096 + c % 4096) = 2 ^ 32 + c := by
        rw [_root_.FieldLean.Core.uNat_add_mul, Nat.one_mul, Nat.add_assoc ((c / 4096) * 4096) 4096,
            ← Nat.add_assoc 4096 (2 ^ 32 - 4096) (c % 4096),
            ← Nat.add_assoc ((c / 4096) * 4096) (4096 + (2 ^ 32 - 4096)) (c % 4096),
            Nat.add_comm ((c / 4096) * 4096) (4096 + (2 ^ 32 - 4096)),
            Nat.add_assoc (4096 + (2 ^ 32 - 4096)), hC.1]
      rw [hDivEq, hModLtId hq1Lt, hSext.2.2 hLoGe, hSum32]; exact hAddMod h2Pow32Pos hc
    | inr hq1Ge =>
      have hq1Eq : c / 4096 + 1 = 2 ^ 20 := Nat.le_antisymm hqLt hq1Ge
      have hqMax : c / 4096 = 2 ^ 20 - 1 := Nat.succ.inj (hq1Eq : Nat.succ (c / 4096) = Nat.succ (2 ^ 20 - 1))
      have hSextGe : signExt12To32 (c % 4096) = (2 ^ 20 - 1) * 4096 + c % 4096 := hSext.2.2 hLoGe
      rw [hDivEq, hq1Eq, ((@hAddMod 0 (2 ^ 20) h2Pow20Pos h2Pow20Pos) : (2 ^ 20) % (2 ^ 20) = 0),
          Nat.zero_mul, Nat.zero_add, hSextGe, ← hqMax, hC.1]
      exact hModLtId hc

/-- 32-bit one's-complement bitwise negation on an unsigned word `x < 2^32`. -/
def not32 (x : Nat) : Nat := (2 ^ 32 - 1) - x
/-- 32-bit two's-complement arithmetic negation `(~x + 1) mod 2^32`. -/
def neg32 (x : Nat) : Nat := (not32 x + 1) % (2 ^ 32)
/-- Mathematical two's-complement signed integer interpretation in `[-2^31, 2^31 - 1]` for `x < 2^32`. -/
def rv32iToSigned32 (x : Nat) : Int := if x < 2 ^ 31 then Int.ofNat x else Int.ofNat x - Int.ofNat (2 ^ 32)
/-- Mathematical 32-bit two's-complement signed less-than relation (`SLT` / `BLT` predicate). -/
def rv32iSignedLt32 (a b : Nat) : Prop := rv32iToSigned32 a < rv32iToSigned32 b

/-- RV32I 32-bit one's-complement and two's-complement negation theorem (`0` axioms). -/
theorem rv32i_bitwise_not32_add_word_eq_all_ones_and_twos_complement
    (x : Nat) (hx : x < 2 ^ 32) :
    x + not32 x = 2 ^ 32 - 1 ∧
    (x + ((not32 x + 1) % (2 ^ 32))) % (2 ^ 32) = 0 ∧
    neg32 (neg32 x) = x := by
  have hAddSub : ∀ m n : Nat, m ≤ n → m + (n - m) = n := by
    intro m; induction m with
    | zero => intro n _; rw [Nat.zero_add]; exact Nat.sub_zero n
    | succ m0 ih =>
      intro n hle; cases n with
      | zero => nomatch hle
      | succ n0 =>
        rw [Nat.succ_sub_succ_eq_sub n0 m0, Nat.succ_add]
        exact congrArg Nat.succ (ih n0 (Nat.le_of_succ_le_succ hle))
  have hAddSubL : ∀ b a : Nat, (b + a) - b = a := by
    intro b; induction b with
    | zero => intro a; rw [Nat.zero_add]; exact Nat.sub_zero a
    | succ b0 ih => intro a; rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub (b0 + a) b0]; exact ih a
  have hSubAdd1 : ∀ n m : Nat, m ≤ n → (n - m) + 1 = (n + 1) - m := fun n m hle => by
    have hEq : (m + (n - m)) + 1 = n + 1 := congrArg (fun u => u + 1) (hAddSub m n hle)
    rw [Nat.add_assoc m (n - m) 1] at hEq
    have hL : (m + ((n - m) + 1)) - m = (n - m) + 1 := hAddSubL m ((n - m) + 1)
    rw [hEq] at hL; exact hL.symm
  have hSubSub : ∀ n m : Nat, m ≤ n → n - (n - m) = m := fun n m hle => by
    have hEq : m + (n - m) = n := hAddSub m n hle
    rw [Nat.add_comm m (n - m)] at hEq
    have hL : ((n - m) + m) - (n - m) = m := hAddSubL (n - m) m
    rw [hEq] at hL; exact hL
  have hx1 : x ≤ 2 ^ 32 - 1 := Nat.le_of_lt_succ hx
  have hxM : x ≤ 2 ^ 32 := Nat.le_of_lt hx
  have hAddOnes : x + not32 x = 2 ^ 32 - 1 := hAddSub x (2 ^ 32 - 1) hx1
  cases x with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k =>
    have hInnerVal : not32 (k + 1) + 1 = 2 ^ 32 - (k + 1) := hSubAdd1 (2 ^ 32 - 1) (k + 1) hx1
    have hSum : (k + 1) + (2 ^ 32 - (k + 1)) = 2 ^ 32 := hAddSub (k + 1) (2 ^ 32) hxM
    have hInnerLt : 2 ^ 32 - (k + 1) < 2 ^ 32 := by
      have hPos : 0 < k + 1 := Nat.succ_pos k
      have hLt := Nat.add_lt_add_right hPos (2 ^ 32 - (k + 1))
      rw [Nat.zero_add, hSum] at hLt; exact hLt
    have hNegPos : neg32 (k + 1) = 2 ^ 32 - (k + 1) :=
      Eq.trans (congrArg (fun u => u % (2 ^ 32)) hInnerVal) (Nat.mod_eq_of_lt hInnerLt)
    have hModZero : ((k + 1) + ((not32 (k + 1) + 1) % (2 ^ 32))) % (2 ^ 32) = 0 :=
      Eq.trans (congrArg (fun y => ((k + 1) + y) % (2 ^ 32)) hNegPos)
        (Eq.trans (congrArg (fun u => u % (2 ^ 32)) hSum) rfl)
    have hRestore : not32 (2 ^ 32 - (k + 1)) + 1 = k + 1 :=
      Eq.trans (hSubAdd1 (2 ^ 32 - 1) (2 ^ 32 - (k + 1)) (Nat.le_of_lt_succ hInnerLt))
        (hSubSub (2 ^ 32) (k + 1) hxM)
    have hDoubleNeg : neg32 (neg32 (k + 1)) = k + 1 :=
      Eq.trans (congrArg neg32 hNegPos)
        (Eq.trans (congrArg (fun u => u % (2 ^ 32)) hRestore) (Nat.mod_eq_of_lt hx))
    exact ⟨hAddOnes, hModZero, hDoubleNeg⟩

/-- RV32I 32-bit signed comparison (`SLT` / `BLT`) MSB-bias equivalence theorem (`0` axioms). -/
theorem rv32i_signed_lt32_iff_msb_biased_unsigned_lt
    (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    rv32iSignedLt32 a b ↔ (a + 2 ^ 31) % (2 ^ 32) < (b + 2 ^ 31) % (2 ^ 32) := by
  have hAddSub : ∀ m n : Nat, m ≤ n → m + (n - m) = n := by
    intro m; induction m with
    | zero => intro n _; rw [Nat.zero_add]; exact Nat.sub_zero n
    | succ m0 ih =>
      intro n hle; cases n with
      | zero => nomatch hle
      | succ n0 =>
        rw [Nat.succ_sub_succ_eq_sub n0 m0, Nat.succ_add]
        exact congrArg Nat.succ (ih n0 (Nat.le_of_succ_le_succ hle))
  have hAddSubL : ∀ k m : Nat, (k + m) - k = m := by
    intro k; induction k with
    | zero => intro m; rw [Nat.zero_add]; exact Nat.sub_zero m
    | succ k0 ih => intro m; rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub (k0 + m) k0]; exact ih m
  have hCancelLt : ∀ k u v : Nat, k + u < k + v → u < v := by
    intro k; induction k with
    | zero => intro u v h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
    | succ k0 ih => intro u v h; rw [Nat.succ_add, Nat.succ_add] at h; exact ih u v (Nat.lt_of_succ_lt_succ h)
  have hOfNatAdd : ∀ u v : Nat, Int.ofNat (u + v) = Int.ofNat u + Int.ofNat v := fun _ _ => rfl
  have hAddLeftNeg : ∀ (w : Int), (-w) + w = 0 := fun w => by
    rw [_root_.AxiomaticCircuits.shared_235_ib_add_comm (-w) w,
        _root_.AxiomaticCircuits.shared_881_i_add_right_neg w]
  have hSubTel : ∀ (x y z : Int), (x + z) - (y + z) = x - y := fun x y z => by
    rw [@Int.sub_eq_add_neg (x + z) (y + z), _root_.AxiomaticCircuits.shared_781_zi_neg_add y z,
        _root_.AxiomaticCircuits.shared_235_ib_add_comm (-y) (-z),
        _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc x z (-z + -y),
        ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc z (-z) (-y),
        _root_.AxiomaticCircuits.shared_881_i_add_right_neg z,
        _root_.AxiomaticCircuits.shared_149_i_zero_add (-y), ← @Int.sub_eq_add_neg x y]
  have hIntLtShift : ∀ (x y z : Int), (x < y) ↔ (x + z < y + z) := fun x y z => by
    change Int.NonNeg (y - (x + 1)) ↔ Int.NonNeg ((y + z) - ((x + z) + 1))
    have h1 : (x + z) + 1 = (x + 1) + z := by
      rw [_root_.AxiomaticCircuits.shared_472_fl_int_add_assoc x z 1,
          _root_.AxiomaticCircuits.shared_235_ib_add_comm z 1,
          ← _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc x 1 z]
    rw [h1, hSubTel y (x + 1) z]
  have hNatIntLt : ∀ (u v : Nat), (Int.ofNat u < Int.ofNat v) ↔ (u < v) := fun u v => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases Nat.lt_or_ge u v with
      | inl hlt => exact hlt
      | inr hge =>
        have hEq : v + ((u - v) + 1) = u + 1 := by
          rw [← Nat.add_assoc v (u - v) 1, hAddSub v u hge]
        have hSubPos : (u + 1) - v = (u - v) + 1 := by
          rw [← hEq]; exact hAddSubL v ((u - v) + 1)
        change Int.NonNeg (Int.subNatNat v (u + 1)) at h
        unfold Int.subNatNat at h
        rw [hSubPos] at h
        cases h
    · have hEq := hAddSub (u + 1) v h
      change Int.NonNeg (Int.ofNat v - Int.ofNat (u + 1))
      have hCastV : Int.ofNat v = Int.ofNat (v - (u + 1)) + Int.ofNat (u + 1) := by
        have h0 : Int.ofNat ((u + 1) + (v - (u + 1))) = Int.ofNat v := congrArg Int.ofNat hEq
        rw [Nat.add_comm (u + 1) (v - (u + 1))] at h0
        exact h0.symm
      rw [hCastV, @Int.sub_eq_add_neg,
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc,
          _root_.AxiomaticCircuits.shared_881_i_add_right_neg,
          _root_.AxiomaticCircuits.shared_68_ib_add_zero]
      exact Int.NonNeg.mk (v - (u + 1))
  have hPow2Pos : ∀ m : Nat, 0 < 2 ^ m := by
    intro m; induction m with
    | zero => exact Nat.succ_pos 0
    | succ m0 ih =>
      change 0 < 2 ^ m0 * 2
      rw [Nat.mul_two]
      exact Nat.lt_trans ih (Nat.lt_add_of_pos_right ih)
  have hBiasParam : ∀ (H M : Nat) (fSign : Nat → Int),
      0 < H → H + H = M →
      (∀ x : Nat, x < H → fSign x = Int.ofNat x) →
      (∀ x : Nat, ¬ (x < H) → fSign x = Int.ofNat x - Int.ofNat M) →
      ∀ (x : Nat), x < M → Int.ofNat ((x + H) % M) = fSign x + Int.ofNat H := by
    intro H M fSign hHPos hHM hPosCase hNegCase x hx
    have hMPos : 0 < M := by
      rw [← hHM]
      exact Nat.lt_trans hHPos (Nat.lt_add_of_pos_right hHPos)
    cases Nat.lt_or_ge x H with
    | inl hLt =>
      have hSign : fSign x = Int.ofNat x := hPosCase x hLt
      have hSumLt : x + H < M := by rw [← hHM]; exact Nat.add_lt_add_right hLt H
      rw [Nat.mod_eq_of_lt hSumLt, hSign]; rfl
    | inr hGe =>
      have hNotLt : ¬ (x < H) := Nat.not_lt_of_ge hGe
      have hSign : fSign x = Int.ofNat x - Int.ofNat M := hNegCase x hNotLt
      have hEq : H + (x - H) = x := hAddSub H x hGe
      have hSumEq : x + H = M + (x - H) := by
        have h0 : (H + (x - H)) + H = x + H := congrArg (fun t => t + H) hEq
        rw [← h0, Nat.add_assoc H (x - H) H, Nat.add_comm (x - H) H,
            ← Nat.add_assoc H H (x - H), hHM]
      have hRemLt : x - H < M := by
        have h1 : H + (x - H) < H + H := by rw [hEq, hHM]; exact hx
        have hHLtM : H < M := by rw [← hHM]; exact Nat.lt_add_of_pos_right hHPos
        exact Nat.lt_trans (hCancelLt H (x - H) H h1) hHLtM
      have hMod : (x + H) % M = x - H := by
        rw [hSumEq, Nat.mod_eq, if_pos ⟨hMPos, Nat.le_add_right M (x - H)⟩,
            hAddSubL M (x - H), Nat.mod_eq_of_lt hRemLt]
      rw [hMod, hSign]
      have hxCast : Int.ofNat x = Int.ofNat (x - H) + Int.ofNat H := by
        have h0 : Int.ofNat (H + (x - H)) = Int.ofNat x := congrArg Int.ofNat hEq
        rw [Nat.add_comm H (x - H)] at h0
        exact h0.symm
      have hmCast : Int.ofNat M = Int.ofNat H + Int.ofNat H := (congrArg Int.ofNat hHM).symm
      have hCast : (Int.ofNat x - Int.ofNat M) + Int.ofNat H = Int.ofNat (x - H) := by
        rw [hxCast, hmCast, hSubTel (Int.ofNat (x - H)) (Int.ofNat H) (Int.ofNat H),
            @Int.sub_eq_add_neg (Int.ofNat (x - H)) (Int.ofNat H),
            _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc,
            hAddLeftNeg (Int.ofNat H),
            _root_.AxiomaticCircuits.shared_68_ib_add_zero]
      exact hCast.symm
  have hHM32 : 2 ^ 31 + 2 ^ 31 = 2 ^ 32 := (Nat.mul_two (2 ^ 31)).symm
  have hBias : ∀ (x : Nat), x < 2 ^ 32 →
      Int.ofNat ((x + 2 ^ 31) % 2 ^ 32) = rv32iToSigned32 x + Int.ofNat (2 ^ 31) :=
    hBiasParam (2 ^ 31) (2 ^ 32) rv32iToSigned32 (hPow2Pos 31) hHM32
      (fun _ hLt => if_pos hLt) (fun _ hNotLt => if_neg hNotLt)
  unfold rv32iSignedLt32
  exact (hIntLtShift (rv32iToSigned32 a) (rv32iToSigned32 b) (Int.ofNat (2 ^ 31))).trans
    (by rw [← hBias a ha, ← hBias b hb]; exact hNatIntLt ((a + 2 ^ 31) % 2 ^ 32) ((b + 2 ^ 31) % 2 ^ 32))

end AxiomaticCircuits.VerifiedFoundry

namespace AxiomaticCircuits

/-- VLSI Liberty 2×2 NLDM bilinear basis partition of unity and unit-square weight bounds:
    weights sum identically to `1` on `F²` and satisfy `0 ≤ w_ij ≤ 1` on `[0, 1] × [0, 1]`. -/
theorem syncSta_nldm_weights_nonneg_and_partition_of_unity {F : Type _} [OrderedField F] (u v : F) :
    syncSta_nldmW00 u v + syncSta_nldmW01 u v +
      syncSta_nldmW10 u v + syncSta_nldmW11 u v = (1 : F) ∧
    ((0 : F) ≤ u → u ≤ 1 → (0 : F) ≤ v → v ≤ 1 →
      ((0 : F) ≤ syncSta_nldmW00 u v ∧ syncSta_nldmW00 u v ≤ 1) ∧
      ((0 : F) ≤ syncSta_nldmW01 u v ∧ syncSta_nldmW01 u v ≤ 1) ∧
      ((0 : F) ≤ syncSta_nldmW10 u v ∧ syncSta_nldmW10 u v ≤ 1) ∧
      ((0 : F) ≤ syncSta_nldmW11 u v ∧ syncSta_nldmW11 u v ≤ 1)) := by
  have h_sum : syncSta_nldmW00 u v + syncSta_nldmW01 u v +
      syncSta_nldmW10 u v + syncSta_nldmW11 u v = (1 : F) := by
    unfold syncSta_nldmW00 syncSta_nldmW01 syncSta_nldmW10 syncSta_nldmW11
    rw [← NonOrderedField.bilinear_four_term_identity (1 - u) u (1 - v) v,
        _root_.AxiomaticCircuits.ord_sub_add_cancel 1 u,
        _root_.AxiomaticCircuits.ord_sub_add_cancel 1 v, one_mul]
  refine ⟨h_sum, fun hu0 hu1 hv0 hv1 => ?_⟩
  have h_sub : ∀ {a b : F}, a ≤ b → (0 : F) ≤ b - a := fun {a b} hab =>
    ((le_iff_lt_or_eq a b).mp hab).elim (fun l => (le_iff_lt_or_eq 0 _).mpr (Or.inl (sub_pos_of_lt l)))
      (fun e => (le_iff_lt_or_eq 0 _).mpr (Or.inr (by rw [e, sub_self])))
  have h_le : ∀ {a b : F}, (0 : F) ≤ b - a → a ≤ b := fun {a b} hsub =>
    ((le_iff_lt_or_eq 0 (b - a)).mp hsub).elim (fun l => (le_iff_lt_or_eq a b).mpr (Or.inl (lt_of_sub_pos l)))
      (fun e => (le_iff_lt_or_eq a b).mpr (Or.inr ((sub_eq_zero_iff.mp e.symm).symm)))
  have h_trans : ∀ {a b c : F}, a ≤ b → b ≤ c → a ≤ c := fun {a b c} hab hbc =>
    h_le (sub_add_sub_cancel c b a ▸ add_nonneg (h_sub hbc) (h_sub hab))
  have h_le_one : ∀ {x r : F}, x + r = 1 → (0 : F) ≤ r → x ≤ 1 := fun {x r} hxr hr =>
    h_le (by rw [← hxr, add_comm x r, add_sub_cancel]; exact hr)
  have h_prod : ∀ {a b : F}, (0 : F) ≤ a → a ≤ 1 → (0 : F) ≤ b → b ≤ 1 →
      (0 : F) ≤ a * b ∧ a * b ≤ 1 := fun {a b} ha0 ha1 hb0 hb1 =>
    ⟨mul_nonneg ha0 hb0, h_trans (by
      have hm := ord_mul_le_mul_of_nonneg_left hb1 ha0; rw [mul_one] at hm; exact hm) ha1⟩
  have h1u_le : 1 - u ≤ 1 := h_le_one (_root_.AxiomaticCircuits.ord_sub_add_cancel 1 u) hu0
  have h1v_le : 1 - v ≤ 1 := h_le_one (_root_.AxiomaticCircuits.ord_sub_add_cancel 1 v) hv0
  exact ⟨h_prod (h_sub hu1) h1u_le (h_sub hv1) h1v_le, h_prod (h_sub hu1) h1u_le hv0 hv1,
         h_prod hu0 hu1 (h_sub hv1) h1v_le, h_prod hu0 hu1 hv0 hv1⟩

/-- VLSI Liberty 2×2 NLDM bilinear corner convex-hull enclosure and 2D monotonicity:
    corners in `[dLo, dHi]` enclose `(u, v) ∈ [0, 1]²`, and nonnegative slopes yield monotonicity. -/
theorem syncSta_nldmBilinear_corner_convex_enclosure_and_monotonicity
    {F : Type _} [OrderedField F] (T : syncSta_NldmTable2x2 F) (dLo dHi u v : F)
    (hLo00 : dLo ≤ T.d00) (hLo01 : dLo ≤ T.d01) (hLo10 : dLo ≤ T.d10) (hLo11 : dLo ≤ T.d11)
    (hHi00 : T.d00 ≤ dHi) (hHi01 : T.d01 ≤ dHi) (hHi10 : T.d10 ≤ dHi) (hHi11 : T.d11 ≤ dHi)
    (hu0 : (0 : F) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : F) ≤ v) (hv1 : v ≤ 1) :
    dLo ≤ syncSta_nldmBilinear T u v ∧ syncSta_nldmBilinear T u v ≤ dHi ∧
    ((0 : F) ≤ T.d10 - T.d00 → (0 : F) ≤ T.d11 - T.d01 →
     (0 : F) ≤ T.d01 - T.d00 → (0 : F) ≤ T.d11 - T.d10 →
     ∀ u' v' : F, u ≤ u' → u' ≤ 1 → v ≤ v' → v' ≤ 1 →
       syncSta_nldmBilinear T u v ≤ syncSta_nldmBilinear T u' v') := by
  have h_sub : ∀ {a b : F}, a ≤ b → (0 : F) ≤ b - a := fun {a b} hab =>
    ((le_iff_lt_or_eq a b).mp hab).elim (fun l => (le_iff_lt_or_eq 0 _).mpr (Or.inl (sub_pos_of_lt l)))
      (fun e => (le_iff_lt_or_eq 0 _).mpr (Or.inr (by rw [e, sub_self])))
  have h_le : ∀ {a b : F}, (0 : F) ≤ b - a → a ≤ b := fun {a b} hsub =>
    ((le_iff_lt_or_eq 0 (b - a)).mp hsub).elim (fun l => (le_iff_lt_or_eq a b).mpr (Or.inl (lt_of_sub_pos l)))
      (fun e => (le_iff_lt_or_eq a b).mpr (Or.inr ((sub_eq_zero_iff.mp e.symm).symm)))
  have h_trans : ∀ {a b c : F}, a ≤ b → b ≤ c → a ≤ c := fun {a b c} hab hbc =>
    h_le (sub_add_sub_cancel c b a ▸ add_nonneg (h_sub hbc) (h_sub hab))
  have h_add : ∀ {a b c d : F}, a ≤ b → c ≤ d → a + c ≤ b + d := fun {a b c d} h1 h2 =>
    h_le (sub_add_sub_comm b a d c ▸ add_nonneg (h_sub h1) (h_sub h2))
  have hw := syncSta_nldm_weights_nonneg_and_partition_of_unity u v
  have hb := hw.2 hu0 hu1 hv0 hv1
  have hLo : dLo ≤ syncSta_nldmBilinear T u v := by
    have h := h_add (h_add (h_add (ord_mul_le_mul_of_nonneg_left hLo00 hb.1.1)
      (ord_mul_le_mul_of_nonneg_left hLo01 hb.2.1.1))
      (ord_mul_le_mul_of_nonneg_left hLo10 hb.2.2.1.1)) (ord_mul_le_mul_of_nonneg_left hLo11 hb.2.2.2.1)
    rw [← add_mul, ← add_mul, ← add_mul, hw.1, one_mul] at h; exact h
  have hHi : syncSta_nldmBilinear T u v ≤ dHi := by
    have h := h_add (h_add (h_add (ord_mul_le_mul_of_nonneg_left hHi00 hb.1.1)
      (ord_mul_le_mul_of_nonneg_left hHi01 hb.2.1.1))
      (ord_mul_le_mul_of_nonneg_left hHi10 hb.2.2.1.1)) (ord_mul_le_mul_of_nonneg_left hHi11 hb.2.2.2.1)
    rw [← add_mul, ← add_mul, ← add_mul, hw.1, one_mul] at h; exact h
  refine ⟨hLo, hHi, fun hs10 hs11_01 hs01 hs11_10 u' v' huu' hu'1 hvv' _ => ?_⟩
  have h_lerp : ∀ {x x' a b : F}, x ≤ x' → (0 : F) ≤ b - a →
      (1 - x) * a + x * b ≤ (1 - x') * a + x' * b := fun {x x' a b} hxx' hba => by
    have h_id : ∀ t : F, (1 - t) * a + t * b = a + (b - a) * t := fun t => by
      rw [sub_mul, one_mul, sub_eq_add_neg a, add_assoc, add_comm (-(t * a)) (t * b),
          ← sub_eq_add_neg, ← mul_sub, mul_comm t (b - a)]
    rw [h_id x, h_id x']; exact h_add (le_refl a) (ord_mul_le_mul_of_nonneg_left hxx' hba)
  have h_row : ∀ x y : F, syncSta_nldmBilinear T x y =
      (1 - x) * syncSta_nldmRow0 T y + x * syncSta_nldmRow1 T y := fun x y => by
    unfold syncSta_nldmBilinear syncSta_nldmRow0 syncSta_nldmRow1
      syncSta_nldmW00 syncSta_nldmW01 syncSta_nldmW10 syncSta_nldmW11
    rw [mul_add (1 - x), mul_add x, ← mul_assoc (1 - x), ← mul_assoc (1 - x),
        ← mul_assoc x, ← mul_assoc x, ← add_assoc]
  have h_col : ∀ x y : F, syncSta_nldmBilinear T x y =
      (1 - y) * syncSta_nldmCol0 T x + y * syncSta_nldmCol1 T x := fun x y => by
    unfold syncSta_nldmBilinear syncSta_nldmCol0 syncSta_nldmCol1
      syncSta_nldmW00 syncSta_nldmW01 syncSta_nldmW10 syncSta_nldmW11
    rw [add_assoc (((1 - x) * (1 - y)) * T.d00 + ((1 - x) * y) * T.d01),
        add_add_add_comm, mul_comm (1 - x) (1 - y), mul_comm x (1 - y),
        mul_comm (1 - x) y, mul_comm x y, mul_assoc (1 - y), mul_assoc (1 - y),
        mul_assoc y, mul_assoc y, ← mul_add, ← mul_add]
  have h_u : syncSta_nldmBilinear T u v ≤ syncSta_nldmBilinear T u' v := by
    rw [h_row u v, h_row u' v]
    exact h_lerp huu' (h_sub (h_add (ord_mul_le_mul_of_nonneg_left (h_le hs10) (h_sub hv1))
                                    (ord_mul_le_mul_of_nonneg_left (h_le hs11_01) hv0)))
  have h_v : syncSta_nldmBilinear T u' v ≤ syncSta_nldmBilinear T u' v' := by
    rw [h_col u' v, h_col u' v']
    exact h_lerp hvv' (h_sub (h_add (ord_mul_le_mul_of_nonneg_left (h_le hs01) (h_sub hu'1))
                                    (ord_mul_le_mul_of_nonneg_left (h_le hs11_10) (h_trans hu0 huu'))))
  exact h_trans h_u h_v

end AxiomaticCircuits
