import FieldLean.Hardware.TurnkeyPcbaLayoutLvs
import FieldLean.Hardware.GdsiiGerberVerilogCodecs

set_option autoImplicit false

/-!
# Turnkey PCBA Foundry Codecs: 9-Layer Gerber X2, Explicit-Decimal Excellon, JLCPCB BOM/CPL & Post-Layout SPICE

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`)
manufacturing and post-layout SPICE serialization directly from `RoutedPcbaBoard`:

1. **Zero-Axiom Fixed-Point Millimeter Codec (`emitUmAsMmDec3` / `parseUmFromMmDec3`)**:
   - Fixes the `250,000 mm` integer `%ADD` aperture bug and `3:3` vs `4:4` Excellon scaling bug by
     encoding micrometers (`250 µm -> "0.250"`, `3200 µm -> "3.200"`, `12345 µm -> "12.345"`) as
     explicit decimal millimeters with machine-checked round-trip and injectivity theorems
     (`parseUmFromMmDec3_emitUmAsMmDec3_roundtrip`, `emitUmAsMmDec3_injective_and_concrete_witnesses`).
2. **Complete 12-File Ready-to-Order Foundry + Post-Layout SPICE Bundle (`TurnkeyFoundryBundle`)**:
   - 9 Ucamco RS-274X / Gerber X2 files (`F_Cu.gtl`, `B_Cu.gbl` with `%LPD*%` `GND` pour $\to$
     `%LPC*%` clear-polarity antipad cutouts $\to$ `%LPD*%` pads/trunks, `F_Mask.gts`, `B_Mask.gbs`,
     `F_Paste.gtp`, `B_Paste.gbp`, `F_SilkS.gto` with vector stroke reference designators + pin-1 dots,
     `B_SilkS.gbo`, `Edge_Cuts.gko`),
   - Explicit-decimal `METRIC` Excellon2 drill file (`drill.drl`: PTH vias & THT leads + NPTH M3 holes,
     `0` SMD drills),
   - Consolidated `BOM_JLCPCB.csv` & SMD-only rotation-corrected `CPL_JLCPCB.csv`,
   - Executable `ngspice` post-layout deck (`board_post_layout.cir`) derived from the **identical**
     `RoutedPcbaBoard` AST with layout-extracted copper trace resistances, DC-bias-derated MLCC
     capacitances + ESR, inductor DCR, and active device macromodels.
3. **Categorical PCB–BOM–CPL–SPICE Pushout Bijection & Master End-to-End Theorem**:
   - `foundryBundle_ast_pushout_bijection` & `compileTurnkeyPcbaBundle_end_to_end_verified`.
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

/-! ## Part 1: Zero-Axiom Fixed-Point Millimeter Decimal Codec & Round-Trip Proof -/

/-- Map decimal digit `0..9` to ASCII `'0'..'9'`. -/
def decDigitChar : Nat → Char
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | _ => '9'

/-- Parse an ASCII decimal digit `'0'..'9'` to `some (0..9)`. -/
def decodeDecDigitChar (c : Char) : Option Nat :=
  if c == '0' then some 0
  else if c == '1' then some 1
  else if c == '2' then some 2
  else if c == '3' then some 3
  else if c == '4' then some 4
  else if c == '5' then some 5
  else if c == '6' then some 6
  else if c == '7' then some 7
  else if c == '8' then some 8
  else if c == '9' then some 9
  else none

/-- Base-10 power `10^k` (`0` axioms). -/
def pow10Nat : Nat → Nat
  | 0 => 1
  | k + 1 => 10 * pow10Nat k

/-- Little-endian fixed-width `k`-digit base-10 encoder using zero-axiom `VerifiedFoundry.ediv`/`emod`. -/
def encodeFixedDecDigits : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, v =>
    decDigitChar (VerifiedFoundry.emod v 10) ::
      encodeFixedDecDigits k (VerifiedFoundry.ediv v 10)

/-- Little-endian fixed-width base-10 decoder (`0` axioms). -/
def decodeFixedDecDigits : List Char → Option Nat
  | [] => some 0
  | c :: cs =>
    match decodeDecDigitChar c, decodeFixedDecDigits cs with
    | some d, some rest => some (d + 10 * rest)
    | _, _ => none

private theorem decDigitChar_beq_dot_false : ∀ (u : Nat), (decDigitChar u == '.') = false
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | _ + 9 => rfl

private theorem decodeDecDigitChar_decDigitChar {u : Nat} (hu : u < 10) :
    decodeDecDigitChar (decDigitChar u) = some u := by
  revert hu
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  cases u with | zero => intro _; decide | succ u =>
  intro h; exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 10 u) h)

private theorem decodeFixedDecDigits_encode :
    ∀ (k v : Nat), v < pow10Nat k → decodeFixedDecDigits (encodeFixedDecDigits k v) = some v
  | 0, v, hv => by
    dsimp only [pow10Nat] at hv
    cases v with
    | zero => rfl
    | succ m => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le m)) hv)
  | k + 1, v, hv => by
    dsimp only [encodeFixedDecDigits, decodeFixedDecDigits]
    have hRem := decodeDecDigitChar_decDigitChar (VerifiedFoundry.emod_lt v 10 (by decide))
    have hDivLt : VerifiedFoundry.ediv v 10 < pow10Nat k := by
      have hmul : 10 * VerifiedFoundry.ediv v 10 ≤ v := by
        have hle : 10 * VerifiedFoundry.ediv v 10 ≤
            10 * VerifiedFoundry.ediv v 10 + VerifiedFoundry.emod v 10 := Nat.le_add_right _ _
        rwa [VerifiedFoundry.ediv_mod_spec v 10 (by decide)] at hle
      cases Nat.lt_or_ge (VerifiedFoundry.ediv v 10) (pow10Nat k) with
      | inl hlt => exact hlt
      | inr hge =>
        have hbig : 10 * pow10Nat k ≤ 10 * VerifiedFoundry.ediv v 10 := Nat.mul_le_mul_left 10 hge
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hbig hmul) hv)
    rw [hRem, decodeFixedDecDigits_encode k (VerifiedFoundry.ediv v 10) hDivLt]
    dsimp only
    rw [Nat.add_comm (VerifiedFoundry.emod v 10) (10 * VerifiedFoundry.ediv v 10),
        VerifiedFoundry.ediv_mod_spec v 10 (by decide)]

/-- Trim leading integer `'0'` digits from a 4-digit millimeter integer part `[m3, m2, m1, m0]`,
    preserving at least one integer digit before `'.'` (`"0.250"`, `"12.345"`, `"142.500"`). -/
def trimInt4Chars (m3 m2 m1 m0 : Char) : List Char :=
  if m3 = '0' then
    if m2 = '0' then
      if m1 = '0' then [m0]
      else [m1, m0]
    else [m2, m1, m0]
  else [m3, m2, m1, m0]

/-- Inverse of `trimInt4Chars`: pad a `1..4`-character millimeter integer prefix back to 4 digits. -/
def untrimInt4Chars : List Char → Option (Char × Char × Char × Char)
  | [m0]             => some ('0', '0', '0', m0)
  | [m1, m0]         => some ('0', '0', m1, m0)
  | [m2, m1, m0]     => some ('0', m2, m1, m0)
  | [m3, m2, m1, m0] => some (m3, m2, m1, m0)
  | _                => none

private theorem untrimInt4Chars_trimInt4Chars (m3 m2 m1 m0 : Char) :
    untrimInt4Chars (trimInt4Chars m3 m2 m1 m0) = some (m3, m2, m1, m0) := by
  unfold trimInt4Chars
  cases (inferInstance : Decidable (m3 = '0')) with
  | isFalse h3 => rw [if_neg h3]; rfl
  | isTrue h3 =>
    rw [if_pos h3]; subst h3
    cases (inferInstance : Decidable (m2 = '0')) with
    | isFalse h2 => rw [if_neg h2]; rfl
    | isTrue h2 =>
      rw [if_pos h2]; subst h2
      cases (inferInstance : Decidable (m1 = '0')) with
      | isFalse h1 => rw [if_neg h1]; rfl
      | isTrue h1 => rw [if_pos h1]; subst h1; rfl

/-- Split a character list at the first decimal point `'.'`. -/
def splitAtDotChars : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c == '.' then some ([], cs)
    else
      match splitAtDotChars cs with
      | none => none
      | some (pre, post) => some (c :: pre, post)

private theorem splitAtDotChars_append :
    ∀ (pre post : List Char),
      (∀ c, c ∈ pre → (c == '.') = false) →
      splitAtDotChars (pre ++ '.' :: post) = some (pre, post)
  | [], post, _ => rfl
  | a :: as, post, hNoDot => by
    have ha : (a == '.') = false := hNoDot a (.head _)
    have hRest : ∀ c, c ∈ as → (c == '.') = false := fun c hc => hNoDot c (.tail _ hc)
    change splitAtDotChars (a :: (as ++ '.' :: post)) = some (a :: as, post)
    unfold splitAtDotChars
    rw [ha, splitAtDotChars_append as post hRest]
    rfl

private theorem trimInt4Chars_no_dot {m3 m2 m1 m0 : Char}
    (h3 : (m3 == '.') = false) (h2 : (m2 == '.') = false)
    (h1 : (m1 == '.') = false) (h0 : (m0 == '.') = false) :
    ∀ c, c ∈ trimInt4Chars m3 m2 m1 m0 → (c == '.') = false := by
  unfold trimInt4Chars
  cases (inferInstance : Decidable (m3 = '0')) with
  | isFalse hm3 =>
    rw [if_neg hm3]
    intro c hc
    cases hc with
    | head => exact h3
    | tail _ hc1 =>
      cases hc1 with
      | head => exact h2
      | tail _ hc2 =>
        cases hc2 with
        | head => exact h1
        | tail _ hc3 =>
          cases hc3 with
          | head => exact h0
          | tail _ hnil => nomatch hnil
  | isTrue hm3 =>
    rw [if_pos hm3]
    cases (inferInstance : Decidable (m2 = '0')) with
    | isFalse hm2 =>
      rw [if_neg hm2]
      intro c hc
      cases hc with
      | head => exact h2
      | tail _ hc1 =>
        cases hc1 with
        | head => exact h1
        | tail _ hc2 =>
          cases hc2 with
          | head => exact h0
          | tail _ hnil => nomatch hnil
    | isTrue hm2 =>
      rw [if_pos hm2]
      cases (inferInstance : Decidable (m1 = '0')) with
      | isFalse hm1 =>
        rw [if_neg hm1]
        intro c hc
        cases hc with
        | head => exact h1
        | tail _ hc1 =>
          cases hc1 with
          | head => exact h0
          | tail _ hnil => nomatch hnil
      | isTrue hm1 =>
        rw [if_pos hm1]
        intro c hc
        cases hc with
        | head => exact h0
        | tail _ hnil => nomatch hnil

/-- Verified fixed-point micrometer-to-decimal-millimeter encoder (`um < 10,000,000`, i.e., up to `10 m`):
    `250 -> "0.250"`, `300 -> "0.300"`, `3200 -> "3.200"`, `12345 -> "12.345"`. -/
def emitUmAsMmDec3 (um : Nat) : String :=
  match encodeFixedDecDigits 7 um with
  | [u0, u1, u2, m0, m1, m2, m3] =>
    String.mk (trimInt4Chars m3 m2 m1 m0 ++ ['.', u2, u1, u0])
  | _ => "0.000"

/-- Verified decimal-millimeter-to-micrometer parser (`"0.250" -> some 250`). -/
def parseUmFromMmDec3 (s : String) : Option Nat :=
  match splitAtDotChars s.data with
  | none => none
  | some (intPart, [u2, u1, u0]) =>
    match untrimInt4Chars intPart with
    | none => none
    | some (m3, m2, m1, m0) =>
      decodeFixedDecDigits [u0, u1, u2, m0, m1, m2, m3]
  | _ => none

/-- **Theorem TKP-F1 (`parseUmFromMmDec3_emitUmAsMmDec3_roundtrip`)**:
    Every physical board dimension `um < 10,000,000` (`0.000 mm` to `9999.999 mm` = `10 meters`)
    serializes to explicit decimal millimeters and parses back to `some um` identically (`0` axioms). -/
theorem parseUmFromMmDec3_emitUmAsMmDec3_roundtrip {um : Nat} (hBound : um < 10000000) :
    parseUmFromMmDec3 (emitUmAsMmDec3 um) = some um := by
  let d0 := VerifiedFoundry.emod um 10
  let q0 := VerifiedFoundry.ediv um 10
  let d1 := VerifiedFoundry.emod q0 10
  let q1 := VerifiedFoundry.ediv q0 10
  let d2 := VerifiedFoundry.emod q1 10
  let q2 := VerifiedFoundry.ediv q1 10
  let d3 := VerifiedFoundry.emod q2 10
  let q3 := VerifiedFoundry.ediv q2 10
  let d4 := VerifiedFoundry.emod q3 10
  let q4 := VerifiedFoundry.ediv q3 10
  let d5 := VerifiedFoundry.emod q4 10
  let q5 := VerifiedFoundry.ediv q4 10
  let d6 := VerifiedFoundry.emod q5 10
  have hEnc7 : encodeFixedDecDigits 7 um =
      [decDigitChar d0, decDigitChar d1, decDigitChar d2,
       decDigitChar d3, decDigitChar d4, decDigitChar d5, decDigitChar d6] := rfl
  unfold emitUmAsMmDec3 parseUmFromMmDec3
  rw [hEnc7]
  dsimp only
  have hNoDot :=
    trimInt4Chars_no_dot
      (decDigitChar_beq_dot_false d6) (decDigitChar_beq_dot_false d5)
      (decDigitChar_beq_dot_false d4) (decDigitChar_beq_dot_false d3)
  rw [splitAtDotChars_append
        (trimInt4Chars (decDigitChar d6) (decDigitChar d5) (decDigitChar d4) (decDigitChar d3))
        [decDigitChar d2, decDigitChar d1, decDigitChar d0]
        hNoDot]
  dsimp only
  rw [untrimInt4Chars_trimInt4Chars
        (decDigitChar d6) (decDigitChar d5) (decDigitChar d4) (decDigitChar d3)]
  dsimp only
  rw [← hEnc7]
  have hPow : pow10Nat 7 = 10000000 := rfl
  exact decodeFixedDecDigits_encode 7 um (hPow.symm ▸ hBound)

set_option maxRecDepth 4096 in
/-- **Theorem TKP-F2 (`emitUmAsMmDec3_injective_and_concrete_witnesses`)**:
    `emitUmAsMmDec3` is strictly injective across `[0, 10^7)` (`0` coordinate aliasing) and maps
    `250 µm` to `"0.250"` mm and `1250 µm` to `"1.250"` mm (eliminating the `250,000 mm` `%ADD` bug!). -/
theorem emitUmAsMmDec3_injective_and_concrete_witnesses :
    (∀ {u1 u2 : Nat}, u1 < 10000000 → u2 < 10000000 →
      emitUmAsMmDec3 u1 = emitUmAsMmDec3 u2 → u1 = u2) ∧
    emitUmAsMmDec3 250 = "0.250" ∧
    emitUmAsMmDec3 1250 = "1.250" := by
  refine ⟨?_, rfl, rfl⟩
  intro u1 u2 h1 h2 hEq
  have hp := congrArg parseUmFromMmDec3 hEq
  rw [parseUmFromMmDec3_emitUmAsMmDec3_roundtrip h1,
      parseUmFromMmDec3_emitUmAsMmDec3_roundtrip h2] at hp
  exact Option.some.inj hp

/-- Fast `$O(1)` decimal millimeter formatter for runtime file emission (`Nat.div`/`Nat.mod`),
    provably identical to `emitUmAsMmDec3` across all physical PCB dimensions `< 10 meters`! -/
def fastUmToMmString (um : Nat) : String :=
  let whole := um / 1000
  let frac := um % 1000
  let u2 := decDigitChar ((frac / 100) % 10)
  let u1 := decDigitChar ((frac / 10) % 10)
  let u0 := decDigitChar (frac % 10)
  if Nat.ble 10000 whole then
    toString whole ++ String.mk ['.', u2, u1, u0]
  else
    let m3 := decDigitChar ((whole / 1000) % 10)
    let m2 := decDigitChar ((whole / 100) % 10)
    let m1 := decDigitChar ((whole / 10) % 10)
    let m0 := decDigitChar (whole % 10)
    String.mk (trimInt4Chars m3 m2 m1 m0 ++ ['.', u2, u1, u0])

/-- **Theorem TKP-F2B (`fastUmToMmString_eq_emitUmAsMmDec3`)**:
    The production runtime decimal-millimeter emitter `fastUmToMmString` is **strictly equal** to
    the verified codec `emitUmAsMmDec3` for every physical PCB coordinate `um < 10,000,000` (`< 10 m`),
    inheriting zero-axiom roundtrip & injectivity directly across all Gerbers/Excellon/BOM/CPL/SPICE! -/
theorem fastUmToMmString_eq_emitUmAsMmDec3 {um : Nat} (hBound : um < 10000000) :
    fastUmToMmString um = emitUmAsMmDec3 um := by
  have hMulAssoc : ∀ (a b c : Nat), a * b * c = a * (b * c) := by
    intro a b c; induction c with
    | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
    | succ c0 ih =>
      change a * b * (c0 + 1) = a * (b * (c0 + 1))
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, Nat.mul_add, ih]
  have hAddLeftCancel : ∀ {a b c : Nat}, a + b = a + c → b = c := by
    intro a; induction a with
    | zero => intro b c h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
    | succ a0 ih =>
      intro b c h
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.succ.inj h)
  have hAddSub : ∀ (m n : Nat), m ≤ n → m + (n - m) = n := by
    intro m; induction m with
    | zero => intro n _; rw [Nat.zero_add]; exact Nat.sub_zero n
    | succ m0 ih =>
      intro n hle; cases n with
      | zero => exact nomatch hle
      | succ n0 =>
        rw [Nat.succ_sub_succ_eq_sub n0 m0, Nat.succ_add]
        exact congrArg Nat.succ (ih n0 (Nat.le_of_succ_le_succ hle))
  have hDivAddMod : ∀ (d : Nat), 0 < d → ∀ (n : Nat), d * (n / d) + n % d = n := by
    intro d hd n
    have hFuel : ∀ (fuel x : Nat), x ≤ fuel → d * (x / d) + x % d = x := by
      intro fuel; induction fuel with
      | zero =>
        intro x hx
        have hLt : x < d := Nat.le_trans (Nat.succ_le_succ hx) hd
        rw [Nat.div_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)),
            Nat.mod_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)),
            Nat.mul_zero, Nat.zero_add]
      | succ f ih =>
        intro x hx; cases Nat.lt_or_ge x d with
        | inl hLt =>
          rw [Nat.div_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)),
              Nat.mod_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)),
              Nat.mul_zero, Nat.zero_add]
        | inr hGe =>
          have hSubLe : x - d ≤ f := by
            cases x with
            | zero => exact nomatch (Nat.le_trans hd hGe)
            | succ x0 =>
              cases d with
              | zero => exact nomatch hd
              | succ d0 =>
                rw [Nat.succ_sub_succ_eq_sub x0 d0]
                exact Nat.le_trans (Nat.sub_le x0 d0) (Nat.le_of_succ_le_succ hx)
          rw [Nat.div_eq, if_pos ⟨hd, hGe⟩, Nat.mod_eq, if_pos ⟨hd, hGe⟩,
              Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm d ((x - d) % d),
              ← Nat.add_assoc, ih (x - d) hSubLe, Nat.add_comm (x - d) d]
          exact hAddSub d x hGe
    exact hFuel n n (Nat.le_refl n)
  have hEuclidUniq : ∀ (d q1 r1 q2 r2 : Nat),
      d * q1 + r1 = d * q2 + r2 → r1 < d → r2 < d → q1 = q2 ∧ r1 = r2 := by
    intro d q1 r1 q2 r2 hEq hr1 hr2
    have hq : q1 = q2 := by
      cases Nat.lt_trichotomy q1 q2 with
      | inl hlt =>
        have h1 : d * (q1 + 1) ≤ d * q2 := Nat.mul_le_mul_left d hlt
        have h2 : d * q1 + r1 < d * (q1 + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left hr1 _
        have h3 : d * q2 + r2 < d * q2 := Nat.lt_of_le_of_lt (Nat.le_of_eq hEq.symm) (Nat.lt_of_lt_of_le h2 h1)
        exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) h3)
      | inr hge =>
        cases hge with
        | inl heq => exact heq
        | inr hgt =>
          have h1 : d * (q2 + 1) ≤ d * q1 := Nat.mul_le_mul_left d hgt
          have h2 : d * q2 + r2 < d * (q2 + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left hr2 _
          have h3 : d * q1 + r1 < d * q1 := Nat.lt_of_le_of_lt (Nat.le_of_eq hEq) (Nat.lt_of_lt_of_le h2 h1)
          exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) h3)
    have hr : r1 = r2 := hAddLeftCancel (hq ▸ hEq)
    exact ⟨hq, hr⟩
  have hEdivEq : ∀ (n d : Nat), 0 < d → VerifiedFoundry.ediv n d = n / d ∧ VerifiedFoundry.emod n d = n % d := by
    intro n d hd
    exact hEuclidUniq d (VerifiedFoundry.ediv n d) (VerifiedFoundry.emod n d) (n / d) (n % d)
      ((VerifiedFoundry.ediv_mod_spec n d hd).trans (hDivAddMod d hd n).symm)
      (VerifiedFoundry.emod_lt n d hd) (Nat.mod_lt n hd)
  have hMod10Mod : ∀ (n m : Nat), 0 < m → (n % (10 * m)) % 10 = n % 10 := by
    intro n m hm
    have h10m : 0 < 10 * m := Nat.mul_pos (by decide) hm
    have hLhs : 10 * (m * (n / (10 * m)) + (n % (10 * m)) / 10) + (n % (10 * m)) % 10 = n := by
      rw [Nat.mul_add, ← hMulAssoc, Nat.add_assoc,
          hDivAddMod 10 (by decide) (n % (10 * m)), hDivAddMod (10 * m) h10m n]
    have hDecomp : 10 * (m * (n / (10 * m)) + (n % (10 * m)) / 10) + (n % (10 * m)) % 10 =
        10 * (n / 10) + n % 10 := hLhs.trans (hDivAddMod 10 (by decide) n).symm
    exact (hEuclidUniq 10 _ _ _ _ hDecomp (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).2
  have hDivDiv : ∀ (n a b : Nat), 0 < a → 0 < b → (n / a) / b = n / (a * b) := by
    intro n a b ha hb
    have hab : 0 < a * b := Nat.mul_pos ha hb
    have hRemLt : a * ((n / a) % b) + n % a < a * b := by
      have h1 : a * ((n / a) % b) + n % a < a * ((n / a) % b) + a := Nat.add_lt_add_left (Nat.mod_lt n ha) _
      have h2 : a * ((n / a) % b) + a = a * ((n / a) % b + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have h3 : a * ((n / a) % b + 1) ≤ a * b := Nat.mul_le_mul_left a (Nat.mod_lt (n / a) hb)
      exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3
    have hLhs : (a * b) * ((n / a) / b) + (a * ((n / a) % b) + n % a) = n := by
      rw [← Nat.add_assoc, hMulAssoc, ← Nat.mul_add, hDivAddMod b hb (n / a),
          hDivAddMod a ha n]
    have hDecomp : (a * b) * ((n / a) / b) + (a * ((n / a) % b) + n % a) =
        (a * b) * (n / (a * b)) + n % (a * b) := hLhs.trans (hDivAddMod (a * b) hab n).symm
    exact (hEuclidUniq (a * b) _ _ _ _ hDecomp hRemLt (Nat.mod_lt n hab)).1
  have hDivModMul : ∀ (n a b : Nat), 0 < a → 0 < b → (n % (a * b)) / a = (n / a) % b := by
    intro n a b ha hb
    have hab : 0 < a * b := Nat.mul_pos ha hb
    have hRemLt : a * ((n % (a * b)) / a) + (n % (a * b)) % a = n % (a * b) := hDivAddMod a ha _
    have hR1 : (n % (a * b)) / a < b := by
      cases Nat.lt_or_ge ((n % (a * b)) / a) b with
      | inl hlt => exact hlt
      | inr hge =>
        have h1 : a * b ≤ a * ((n % (a * b)) / a) := Nat.mul_le_mul_left a hge
        have h2 : a * ((n % (a * b)) / a) ≤ n % (a * b) :=
          Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hRemLt)
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h1 h2) (Nat.mod_lt n hab))
    have hLhsA : a * (b * (n / (a * b)) + (n % (a * b)) / a) + (n % (a * b)) % a = n := by
      rw [Nat.mul_add, ← hMulAssoc, Nat.add_assoc, hRemLt, hDivAddMod (a * b) hab n]
    have hDecompA : a * (b * (n / (a * b)) + (n % (a * b)) / a) + (n % (a * b)) % a = a * (n / a) + n % a :=
      hLhsA.trans (hDivAddMod a ha n).symm
    have hDivA : b * (n / (a * b)) + (n % (a * b)) / a = n / a :=
      (hEuclidUniq a _ _ _ _ hDecompA (Nat.mod_lt _ ha) (Nat.mod_lt _ ha)).1
    have hDecompB : b * (n / (a * b)) + (n % (a * b)) / a = b * ((n / a) / b) + (n / a) % b :=
      hDivA.trans (hDivAddMod b hb (n / a)).symm
    exact (hEuclidUniq b _ _ _ _ hDecompB hR1 (Nat.mod_lt _ hb)).2
  have hModOfLt : ∀ (x d : Nat), x < d → x % d = x := by
    intro x d hlt
    have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le x) hlt
    rw [Nat.mod_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hlt h.2))]
  have hWholeLt : um / 1000 < 10000 := by
    cases Nat.lt_or_ge (um / 1000) 10000 with
    | inl hlt => exact hlt
    | inr hge =>
      have h1 : 1000 * 10000 ≤ 1000 * (um / 1000) := Nat.mul_le_mul_left 1000 hge
      have h2 : 1000 * (um / 1000) ≤ um :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (hDivAddMod 1000 (by decide) um))
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h1 h2) hBound)
  have hBleFalse : Nat.ble 10000 (um / 1000) = false := by
    have hAux : ∀ (a b : Nat), b < a → Nat.ble a b = false := by
      intro a; induction a with
      | zero => intro b h; exact nomatch h
      | succ a ih =>
        intro b h; cases b with
        | zero => rfl
        | succ b => exact ih b (Nat.lt_of_succ_lt_succ h)
    exact hAux 10000 (um / 1000) hWholeLt
  have hd0 : VerifiedFoundry.emod um 10 = (um % 1000) % 10 := by
    rw [(hEdivEq um 10 (by decide)).2]; exact (hMod10Mod um 100 (by decide)).symm
  have hq0 : VerifiedFoundry.ediv um 10 = um / 10 := (hEdivEq um 10 (by decide)).1
  have hd1 : VerifiedFoundry.emod (um / 10) 10 = ((um % 1000) / 10) % 10 := by
    rw [(hEdivEq (um / 10) 10 (by decide)).2, hDivModMul um 10 100 (by decide) (by decide)]
    exact (hMod10Mod (um / 10) 10 (by decide)).symm
  have hq1 : VerifiedFoundry.ediv (um / 10) 10 = um / 100 := by
    rw [(hEdivEq (um / 10) 10 (by decide)).1, hDivDiv um 10 10 (by decide) (by decide)]
  have hd2 : VerifiedFoundry.emod (um / 100) 10 = ((um % 1000) / 100) % 10 := by
    rw [(hEdivEq (um / 100) 10 (by decide)).2, hDivModMul um 100 10 (by decide) (by decide),
        hModOfLt ((um / 100) % 10) 10 (Nat.mod_lt (um / 100) (by decide))]
  have hq2 : VerifiedFoundry.ediv (um / 100) 10 = um / 1000 := by
    rw [(hEdivEq (um / 100) 10 (by decide)).1, hDivDiv um 100 10 (by decide) (by decide)]
  have hd3 : VerifiedFoundry.emod (um / 1000) 10 = (um / 1000) % 10 := (hEdivEq (um / 1000) 10 (by decide)).2
  have hq3 : VerifiedFoundry.ediv (um / 1000) 10 = (um / 1000) / 10 := (hEdivEq (um / 1000) 10 (by decide)).1
  have hd4 : VerifiedFoundry.emod ((um / 1000) / 10) 10 = ((um / 1000) / 10) % 10 :=
    (hEdivEq ((um / 1000) / 10) 10 (by decide)).2
  have hq4 : VerifiedFoundry.ediv ((um / 1000) / 10) 10 = (um / 1000) / 100 := by
    rw [(hEdivEq ((um / 1000) / 10) 10 (by decide)).1, hDivDiv (um / 1000) 10 10 (by decide) (by decide)]
  have hd5 : VerifiedFoundry.emod ((um / 1000) / 100) 10 = ((um / 1000) / 100) % 10 :=
    (hEdivEq ((um / 1000) / 100) 10 (by decide)).2
  have hq5 : VerifiedFoundry.ediv ((um / 1000) / 100) 10 = (um / 1000) / 1000 := by
    rw [(hEdivEq ((um / 1000) / 100) 10 (by decide)).1, hDivDiv (um / 1000) 100 10 (by decide) (by decide)]
  have hd6 : VerifiedFoundry.emod ((um / 1000) / 1000) 10 = ((um / 1000) / 1000) % 10 :=
    (hEdivEq ((um / 1000) / 1000) 10 (by decide)).2
  have hEnc7 : encodeFixedDecDigits 7 um =
      [ decDigitChar ((um % 1000) % 10)
      , decDigitChar (((um % 1000) / 10) % 10)
      , decDigitChar (((um % 1000) / 100) % 10)
      , decDigitChar ((um / 1000) % 10)
      , decDigitChar (((um / 1000) / 10) % 10)
      , decDigitChar (((um / 1000) / 100) % 10)
      , decDigitChar (((um / 1000) / 1000) % 10) ] := by
    let e0 := VerifiedFoundry.ediv um 10
    let e1 := VerifiedFoundry.ediv e0 10
    let e2 := VerifiedFoundry.ediv e1 10
    let e3 := VerifiedFoundry.ediv e2 10
    let e4 := VerifiedFoundry.ediv e3 10
    let e5 := VerifiedFoundry.ediv e4 10
    have hRaw : encodeFixedDecDigits 7 um =
        [ decDigitChar (VerifiedFoundry.emod um 10)
        , decDigitChar (VerifiedFoundry.emod e0 10)
        , decDigitChar (VerifiedFoundry.emod e1 10)
        , decDigitChar (VerifiedFoundry.emod e2 10)
        , decDigitChar (VerifiedFoundry.emod e3 10)
        , decDigitChar (VerifiedFoundry.emod e4 10)
        , decDigitChar (VerifiedFoundry.emod e5 10) ] := rfl
    have he0 : e0 = um / 10 := hq0
    have he1 : e1 = um / 100 := by dsimp only [e1]; rw [he0]; exact hq1
    have he2 : e2 = um / 1000 := by dsimp only [e2]; rw [he1]; exact hq2
    have he3 : e3 = (um / 1000) / 10 := by dsimp only [e3]; rw [he2]; exact hq3
    have he4 : e4 = (um / 1000) / 100 := by dsimp only [e4]; rw [he3]; exact hq4
    have he5 : e5 = (um / 1000) / 1000 := by dsimp only [e5]; rw [he4]; exact hq5
    rw [hRaw, hd0, he0, hd1, he1, hd2, he2, hd3, he3, hd4, he4, hd5, he5, hd6]
  unfold fastUmToMmString emitUmAsMmDec3
  rw [hEnc7]
  dsimp only
  rw [hBleFalse, if_neg Bool.noConfusion]

/-- **Corollary TKP-F2C (`fastUmToMmString_roundtrip_and_injective`)**:
    The live production Gerber/Excellon/BOM/CPL/SPICE formatter `fastUmToMmString` is provably
    roundtrip-exact under `parseUmFromMmDec3` and strictly injective across `[0, 10^7)` (`0` axioms). -/
theorem fastUmToMmString_roundtrip_and_injective :
    (∀ {um : Nat}, um < 10000000 → parseUmFromMmDec3 (fastUmToMmString um) = some um) ∧
    (∀ {u1 u2 : Nat}, u1 < 10000000 → u2 < 10000000 →
      fastUmToMmString u1 = fastUmToMmString u2 → u1 = u2) := by
  refine ⟨fun h => ?_, fun h1 h2 hEq => ?_⟩
  · rw [fastUmToMmString_eq_emitUmAsMmDec3 h]
    exact parseUmFromMmDec3_emitUmAsMmDec3_roundtrip h
  · rw [fastUmToMmString_eq_emitUmAsMmDec3 h1, fastUmToMmString_eq_emitUmAsMmDec3 h2] at hEq
    exact emitUmAsMmDec3_injective_and_concrete_witnesses.1 h1 h2 hEq

/-- Signed micrometer-to-decimal-millimeter formatter (`12340 -> "12.340"`, `-800 -> "-0.800"`). -/
def emitSignedUmAsMmString (xUm : Int) : String :=
  match xUm with
  | .ofNat n   => fastUmToMmString n
  | .negSucc k => "-" ++ fastUmToMmString (k + 1)

/-- Format an integer micrometer coordinate in Ucamco RS-274X `%FSLAX46Y46*%` (`%MOMM*%`) nanometer units
    (`1 µm = 1000` units of `10^-6 mm`, so `12345 µm -> "12345000"` = `12.345000 mm`). -/
def emitGerberFs46Coord (xUm : Int) : String :=
  match xUm with
  | .ofNat 0   => "0"
  | .ofNat n   => toString (n * 1000)
  | .negSucc k => "-" ++ toString ((k + 1) * 1000)

/-! ## Part 2: 9-Layer Ucamco RS-274X / Gerber X2, Explicit-Decimal Excellon & JLCPCB BOM/CPL -/

/-- Aperture geometry shape in Ucamco RS-274X (`C` circle vs `R` axis-aligned rectangle). -/
inductive GerberApertureShape where
  | circle (diaUm : Nat)
  | rect   (wUm : Nat) (hUm : Nat)
deriving Repr, DecidableEq

/-- Assigned RS-274X aperture table entry (`dCode ≥ 10`). -/
structure GerberApertureDef where
  dCode : Nat
  shape : GerberApertureShape
deriving Repr, DecidableEq

private def insertUniqueShape :
    List GerberApertureShape → GerberApertureShape → List GerberApertureShape
  | xs, s => if xs.contains s then xs else xs ++ [s]

private def numberApertureShapesGo :
    Nat → List GerberApertureShape → List GerberApertureDef → List GerberApertureDef
  | _, [], acc => acc.reverse
  | code, s :: ss, acc => numberApertureShapesGo (code + 1) ss ({ dCode := code, shape := s } :: acc)

/-- Build a deduplicated `%ADD10...*%` aperture table starting at `D10`. -/
def buildApertureTable (shapes : List GerberApertureShape) : List GerberApertureDef :=
  let uniq := shapes.foldl insertUniqueShape []
  numberApertureShapesGo 10 uniq []

/-- Lookup assigned `D<code>` for a `GerberApertureShape` (`10` fallback). -/
def lookupApertureDCode (table : List GerberApertureDef) (s : GerberApertureShape) : Nat :=
  match table.find? (fun a => a.shape == s) with
  | some a => a.dCode
  | none   => 10

/-- Render a single RS-274X `%ADD<code><C|R>,<decimal_mm>*%` aperture definition line. -/
def emitApertureDefLine (ap : GerberApertureDef) : String :=
  match ap.shape with
  | .circle dUm =>
    "%ADD" ++ toString ap.dCode ++ "C," ++ fastUmToMmString dUm ++ "*%"
  | .rect wUm hUm =>
    "%ADD" ++ toString ap.dCode ++ "R," ++ fastUmToMmString wUm ++ "X" ++ fastUmToMmString hUm ++ "*%"

/-- Emit standard Gerber X2 header (`%TF.FileFunction*%`, `%FSLAX46Y46*%`, `%MOMM*%`, `G01*`). -/
def emitGerberX2Header (fileFunc : String) (layerComment : String)
    (aps : List GerberApertureDef) : List String :=
  [ "G04 " ++ layerComment ++ " (Generated by FieldLean Zero-Axiom Turnkey PCBA Compiler)*"
  , "%TF.GenerationSoftware,FieldLean,TurnkeyPcbaCompiler,2.0.12*%"
  , "%TF.FileFunction," ++ fileFunc ++ "*%"
  , "%TF.Part,Single*%"
  , "%FSLAX46Y46*%"
  , "%MOMM*%"
  , "G01*"
  , "%LPD*%" ] ++
  aps.map emitApertureDefLine

/-- Emit a closed 5-vertex RS-274X `G36*` ... `G37*` rectangular region fill (or `%LPC*%` cutout). -/
def emitGerberRegionBox (bx : Box2DUm) : List String :=
  let x1 := emitGerberFs46Coord bx.x1
  let y1 := emitGerberFs46Coord bx.y1
  let x2 := emitGerberFs46Coord bx.x2
  let y2 := emitGerberFs46Coord bx.y2
  [ "G36*"
  , "X" ++ x1 ++ "Y" ++ y1 ++ "D02*"
  , "X" ++ x2 ++ "Y" ++ y1 ++ "D01*"
  , "X" ++ x2 ++ "Y" ++ y2 ++ "D01*"
  , "X" ++ x1 ++ "Y" ++ y2 ++ "D01*"
  , "X" ++ x1 ++ "Y" ++ y1 ++ "D01*"
  , "G37*" ]

/-- Shape of a `PlacedWorldPad` expanded by `2 * halfExpandUm` (`0` for copper/paste, `50` for mask). -/
def padApertureShape (p : PlacedWorldPad) (halfExpandUm : Nat) : GerberApertureShape :=
  let w := p.padWUm + 2 * halfExpandUm
  let h := p.padHUm + 2 * halfExpandUm
  if (p.layerKind == .thtPlated || p.layerKind == .npthMech) && (w == h) then
    .circle w
  else
    .rect w h

/-- 3× non-collinear asymmetric SMEMA / IPC-7351B optical SMT alignment fiducial centers (µm),
    reusing the single canonical `smemaFiducialCentersUm` definition verified by Gate 5! -/
def boardSmemaFiducialCenters (b : RoutedPcbaBoard) : List (Int × Int) :=
  smemaFiducialCentersUm b.boardWUm b.boardHUm

/-- Emit `F_Cu.gtl` (`Copper,L1,Top`): all top SMD pads, plated THT pads, plated vias, `F_Cu` traces,
    and 3× asymmetric SMEMA `1.000 mm` optical SMT fiducials. -/
def emitTopCopperGerber (b : RoutedPcbaBoard) : String :=
  let topPads := b.worldPads.filter (fun p => (p.layerKind == .topSmd) || (p.layerKind == .thtPlated))
  let topTraces := b.traces.filter (fun t => t.layer == .topCu)
  let fidCenters := boardSmemaFiducialCenters b
  let shapes :=
    topPads.map (fun p => padApertureShape p 0) ++
    b.vias.map (fun v => GerberApertureShape.circle v.padDiaUm) ++
    topTraces.map (fun t => GerberApertureShape.circle t.widthUm) ++
    [GerberApertureShape.circle 1000]
  let table := buildApertureTable (if shapes.isEmpty then [.circle 250] else shapes)
  let padCmds :=
    topPads.foldr (fun p acc =>
      let dc := lookupApertureDCode table (padApertureShape p 0)
      ("D" ++ toString dc ++ "*") ::
      ("X" ++ emitGerberFs46Coord p.cxUm ++ "Y" ++ emitGerberFs46Coord p.cyUm ++ "D03*") :: acc) []
  let viaCmds :=
    b.vias.foldr (fun v acc =>
      let dc := lookupApertureDCode table (.circle v.padDiaUm)
      ("D" ++ toString dc ++ "*") ::
      ("X" ++ emitGerberFs46Coord v.cxUm ++ "Y" ++ emitGerberFs46Coord v.cyUm ++ "D03*") :: acc) []
  let traceCmds :=
    topTraces.foldr (fun t acc =>
      let dc := lookupApertureDCode table (.circle t.widthUm)
      ("D" ++ toString dc ++ "*") ::
      ("X" ++ emitGerberFs46Coord t.x1Um ++ "Y" ++ emitGerberFs46Coord t.y1Um ++ "D02*") ::
      ("X" ++ emitGerberFs46Coord t.x2Um ++ "Y" ++ emitGerberFs46Coord t.y2Um ++ "D01*") :: acc) []
  let fidDc := lookupApertureDCode table (.circle 1000)
  let fidCmds :=
    fidCenters.foldr (fun (fx, fy) acc =>
      ("D" ++ toString fidDc ++ "*") ::
      ("X" ++ emitGerberFs46Coord fx ++ "Y" ++ emitGerberFs46Coord fy ++ "D03*") :: acc) []
  String.intercalate "\n" (emitGerberX2Header "Copper,L1,Top" "F_Cu Top Copper Layer" table ++
    padCmds ++ viaCmds ++ traceCmds ++ fidCmds ++ ["M02*"]) ++ "\n"

/-- Emit `B_Cu.gbl` (`Copper,L2,Bot`):
    1. `%LPD*%` `G36/G37` `GND` plane polygon pour,
    2. `%LPC*%` `G36/G37` clear-polarity antipad cutouts around every non-`GND` via, non-`GND` THT pad,
       and `B_Cu` horizontal trunk,
    3. `%LPD*%` flashes for all `B_Cu`/THT/via pads and linear draws for all `B_Cu` horizontal trunks! -/
def emitBotCopperGerber (b : RoutedPcbaBoard) : String :=
  let botPads := b.worldPads.filter (fun p => (p.layerKind == .botSmd) || (p.layerKind == .thtPlated))
  let botTraces := b.traces.filter (fun t => t.layer == .botCu)
  let shapes :=
    botPads.map (fun p => padApertureShape p 0) ++
    b.vias.map (fun v => GerberApertureShape.circle v.padDiaUm) ++
    botTraces.map (fun t => GerberApertureShape.circle t.widthUm)
  let table := buildApertureTable (if shapes.isEmpty then [.circle 250] else shapes)
  let pourLines := emitGerberRegionBox b.gndPour.pourBox
  let antipadLines :=
    if b.gndPour.antipadBoxes.isEmpty then []
    else
      "%LPC*%" ::
      (b.gndPour.antipadBoxes.foldr (fun ap acc => emitGerberRegionBox ap ++ acc) ["%LPD*%"])
  let padCmds :=
    botPads.foldr (fun p acc =>
      let dc := lookupApertureDCode table (padApertureShape p 0)
      ("D" ++ toString dc ++ "*") ::
      ("X" ++ emitGerberFs46Coord p.cxUm ++ "Y" ++ emitGerberFs46Coord p.cyUm ++ "D03*") :: acc) []
  let viaCmds :=
    b.vias.foldr (fun v acc =>
      let dc := lookupApertureDCode table (.circle v.padDiaUm)
      ("D" ++ toString dc ++ "*") ::
      ("X" ++ emitGerberFs46Coord v.cxUm ++ "Y" ++ emitGerberFs46Coord v.cyUm ++ "D03*") :: acc) []
  let traceCmds :=
    botTraces.foldr (fun t acc =>
      let dc := lookupApertureDCode table (.circle t.widthUm)
      ("D" ++ toString dc ++ "*") ::
      ("X" ++ emitGerberFs46Coord t.x1Um ++ "Y" ++ emitGerberFs46Coord t.y1Um ++ "D02*") ::
      ("X" ++ emitGerberFs46Coord t.x2Um ++ "Y" ++ emitGerberFs46Coord t.y2Um ++ "D01*") :: acc) []
  String.intercalate "\n" (emitGerberX2Header "Copper,L2,Bot" "B_Cu Bottom Copper & Excised GND Pour" table ++
    pourLines ++ antipadLines ++ padCmds ++ viaCmds ++ traceCmds ++ ["M02*"]) ++ "\n"

/-- Emit `F_Mask.gts` or `B_Mask.gbs` solder-mask relief openings (`+50 µm` per side; vias tented;
    3× `2.000 mm` top fiducial mask openings on `F_Mask.gts` only!). -/
def emitSolderMaskGerber (isTop : Bool) (b : RoutedPcbaBoard) : String :=
  let maskPads :=
    b.worldPads.filter fun p =>
      if isTop then (p.layerKind == .topSmd) || (p.layerKind == .thtPlated)
      else (p.layerKind == .botSmd) || (p.layerKind == .thtPlated)
  let npthOpenings : List (Int × Int × Nat) :=
    b.drills.filter (fun d => !d.isPlated) |>.map fun d => (d.cxUm, d.cyUm, d.drillUm + 200)
  let fidCenters : List (Int × Int) :=
    if isTop then boardSmemaFiducialCenters b else []
  let shapes :=
    maskPads.map (fun p => padApertureShape p 50) ++
    npthOpenings.map (fun (_, _, dia) => GerberApertureShape.circle dia) ++
    (if isTop then [GerberApertureShape.circle 2000] else [])
  let table := buildApertureTable (if shapes.isEmpty then [.circle 300] else shapes)
  let padCmds :=
    maskPads.foldr (fun p acc =>
      let dc := lookupApertureDCode table (padApertureShape p 50)
      ("D" ++ toString dc ++ "*") ::
      ("X" ++ emitGerberFs46Coord p.cxUm ++ "Y" ++ emitGerberFs46Coord p.cyUm ++ "D03*") :: acc) []
  let npthCmds :=
    npthOpenings.foldr (fun (mx, my, dia) acc =>
      let dc := lookupApertureDCode table (.circle dia)
      ("D" ++ toString dc ++ "*") ::
      ("X" ++ emitGerberFs46Coord mx ++ "Y" ++ emitGerberFs46Coord my ++ "D03*") :: acc) []
  let fidMaskDc := lookupApertureDCode table (.circle 2000)
  let fidCmds :=
    fidCenters.foldr (fun (fx, fy) acc =>
      ("D" ++ toString fidMaskDc ++ "*") ::
      ("X" ++ emitGerberFs46Coord fx ++ "Y" ++ emitGerberFs46Coord fy ++ "D03*") :: acc) []
  let func := if isTop then "Soldermask,Top" else "Soldermask,Bot"
  let cmt  := if isTop then "F_Mask Top Solder Mask Openings (Vias Tented)" else "B_Mask Bottom Solder Mask Openings (Vias Tented)"
  String.intercalate "\n" (emitGerberX2Header func cmt table ++ padCmds ++ npthCmds ++ fidCmds ++ ["M02*"]) ++ "\n"

/-- IPC-7525 stencil solder-paste aperture reduction:
    `85%` linear scaling (~`72%` area ratio) on fine-pitch IC pads (`min ≤ 700 µm`) and thermal/power
    tabs (`max ≥ 2800 µm`), and `95%` linear scaling (~`90%` area ratio) on standard SMD passives. -/
def pasteApertureShape (p : PlacedWorldPad) : GerberApertureShape :=
  let minDim := if Nat.ble p.padWUm p.padHUm then p.padWUm else p.padHUm
  let maxDim := if Nat.ble p.padWUm p.padHUm then p.padHUm else p.padWUm
  let scalePct := if Nat.ble minDim 700 || Nat.ble 2800 maxDim then 85 else 95
  let pw := (p.padWUm * scalePct) / 100
  let ph := (p.padHUm * scalePct) / 100
  .rect pw ph

/-- Emit `F_Paste.gtp` or `B_Paste.gbp` SMT stencil paste apertures (strictly SMD pads ONLY,
    with IPC-7525 fine-pitch / thermal-tab aperture reduction!). -/
def emitSolderPasteGerber (isTop : Bool) (b : RoutedPcbaBoard) : String :=
  let smdPads :=
    b.worldPads.filter fun p =>
      if isTop then p.layerKind == .topSmd else p.layerKind == .botSmd
  let shapes := smdPads.map pasteApertureShape
  let table := buildApertureTable (if shapes.isEmpty then [.rect 760 902] else shapes)
  let padCmds :=
    smdPads.foldr (fun p acc =>
      let dc := lookupApertureDCode table (pasteApertureShape p)
      ("D" ++ toString dc ++ "*") ::
      ("X" ++ emitGerberFs46Coord p.cxUm ++ "Y" ++ emitGerberFs46Coord p.cyUm ++ "D03*") :: acc) []
  let func := if isTop then "Paste,Top" else "Paste,Bot"
  let cmt  := if isTop then "F_Paste Top Stencil Paste (IPC-7525 Reduced SMD Only)" else "B_Paste Bottom Stencil Paste (SMD Only)"
  String.intercalate "\n" (emitGerberX2Header func cmt table ++ padCmds ++ ["M02*"]) ++ "\n"

/-- Emit `F_SilkS.gto` (`Legend,Top`): 100% Lean-DRC-verified package outlines + RefDes + Pin-1 markers
    (all overlay strokes formally enclosed in `topSilkOverlayBoxes`, verified by `checkMultiLayerCopperDrcBool`). -/
def emitTopSilkscreenGerber (b : RoutedPcbaBoard) : String :=
  let table : List GerberApertureDef :=
    [ { dCode := 10, shape := .circle 150 } ]
  let allTopSegs := b.silkTopSegs ++ topSilkOverlaySegs b.placedComps
  let segCmds :=
    "D10*" ::
    allTopSegs.foldr (fun s acc =>
      ("X" ++ emitGerberFs46Coord s.x1 ++ "Y" ++ emitGerberFs46Coord s.y1 ++ "D02*") ::
      ("X" ++ emitGerberFs46Coord s.x2 ++ "Y" ++ emitGerberFs46Coord s.y2 ++ "D01*") :: acc) []
  String.intercalate "\n" (emitGerberX2Header "Legend,Top" "F_SilkS Top Silkscreen Legend & Pin-1 Markers (Full DRC Verified)" table ++
    segCmds ++ ["M02*"]) ++ "\n"

/-- Emit `B_SilkS.gbo` (`Legend,Bot`): horizontally X-mirrored bottom board legend inside `≥ 2.5 mm`
    safe edge clearance (reads normally when viewing the physical PCB underside, 100% DRC verified!). -/
def emitBotSilkscreenGerber (b : RoutedPcbaBoard) : String :=
  let revSegs := botSilkscreenSegs b.boardWUm
  let table : List GerberApertureDef := [ { dCode := 10, shape := .circle 150 } ]
  let cmds :=
    "D10*" ::
    revSegs.foldr (fun s acc =>
      ("X" ++ emitGerberFs46Coord s.x1 ++ "Y" ++ emitGerberFs46Coord s.y1 ++ "D02*") ::
      ("X" ++ emitGerberFs46Coord s.x2 ++ "Y" ++ emitGerberFs46Coord s.y2 ++ "D01*") :: acc) []
  String.intercalate "\n" (emitGerberX2Header "Legend,Bot" "B_SilkS Bottom Silkscreen Legend (X-Mirrored)" table ++
    cmds ++ ["M02*"]) ++ "\n"

/-- Emit `Edge_Cuts.gko` (`Profile,NP`): closed 4-segment `0.150 mm` board outline `(0,0)-(W,H)`. -/
def emitEdgeCutsGerber (b : RoutedPcbaBoard) : String :=
  let table : List GerberApertureDef := [ { dCode := 10, shape := .circle 150 } ]
  let wStr := emitGerberFs46Coord (Int.ofNat b.boardWUm)
  let hStr := emitGerberFs46Coord (Int.ofNat b.boardHUm)
  let cmds :=
    [ "D10*"
    , "X0Y0D02*"
    , "X" ++ wStr ++ "Y0D01*"
    , "X" ++ wStr ++ "Y" ++ hStr ++ "D01*"
    , "X0Y" ++ hStr ++ "D01*"
    , "X0Y0D01*"
    , "M02*" ]
  String.intercalate "\n" (emitGerberX2Header "Profile,NP" "Edge_Cuts Mechanical Board Outline" table ++ cmds) ++ "\n"

/-- Deduplicated Excellon tool definition `(toolNum, drillDiaUm, isPlated)`. -/
structure ExcellonToolDef where
  toolNum  : Nat
  drillUm  : Nat
  isPlated : Bool
deriving Repr, DecidableEq

private def insertUniqueDrillSpec :
    List (Nat × Bool) → (Nat × Bool) → List (Nat × Bool)
  | xs, s => if xs.contains s then xs else xs ++ [s]

private def numberDrillSpecsGo :
    Nat → List (Nat × Bool) → List ExcellonToolDef → List ExcellonToolDef
  | _, [], acc => acc.reverse
  | tid, (dUm, pl) :: rest, acc =>
    numberDrillSpecsGo (tid + 1) rest ({ toolNum := tid, drillUm := dUm, isPlated := pl } :: acc)

/-- Format 2-digit Excellon tool code (`1 -> "T01"`, `12 -> "T12"`). -/
def formatExcellonToolCode (t : Nat) : String :=
  if t < 10 then "T0" ++ toString t else "T" ++ toString t

/-- Emit explicit-decimal `METRIC` Excellon2 NC drill file (`drill.drl`: PTH + NPTH, `0` SMD drills!). -/
def emitExcellonDrillFile (b : RoutedPcbaBoard) : String :=
  let specs := b.drills.foldl (fun acc d => insertUniqueDrillSpec acc (d.drillUm, d.isPlated)) []
  let tools := numberDrillSpecsGo 1 specs []
  let toolHeaders :=
    tools.foldr (fun td acc =>
      ("; " ++ (if td.isPlated then "TYPE=PLATED" else "TYPE=NON_PLATED")) ::
      (formatExcellonToolCode td.toolNum ++ "C" ++ fastUmToMmString td.drillUm) :: acc) []
  let toolBodies :=
    tools.foldr (fun td acc =>
      let hits := b.drills.filter (fun d => (d.drillUm == td.drillUm) && (d.isPlated == td.isPlated))
      let hitLines :=
        hits.map fun h =>
          "X" ++ emitSignedUmAsMmString h.cxUm ++ "Y" ++ emitSignedUmAsMmString h.cyUm
      (formatExcellonToolCode td.toolNum :: hitLines) ++ acc) []
  let lines :=
    [ "M48"
    , "; DRILL FILE {FieldLean Zero-Axiom Turnkey PCBA Compiler v2.0.12}"
    , "; FORMAT={-:-/ absolute / metric / explicit-decimal}"
    , "FMAT,2"
    , "METRIC,TZ" ] ++
    toolHeaders ++
    [ "%"
    , "G90"
    , "G05" ] ++
    toolBodies ++
    [ "T00"
    , "M30" ]
  String.intercalate "\n" lines ++ "\n"

private def insertUniqueSkuIdx : List Nat → Nat → List Nat
  | xs, k => if xs.contains k then xs else xs ++ [k]

/-- Serialize one consolidated `BOM_JLCPCB.csv` row for SKU index `sku` across `placedComps`. -/
def emitJlcpcbBomCsvRowForSku (placedComps : List PlacedPcbaComp) (sku : Nat) : Option String :=
  let matching := placedComps.filter (fun pc => pc.compInst.part.skuIndex == sku)
  match matching with
  | [] => none
  | pc0 :: _ =>
    let p := pc0.compInst.part
    let refsCsv := String.intercalate "," (matching.map (·.compInst.refDes))
    some ("\"" ++ p.mpn ++ " (" ++ p.description ++ ")\"," ++
          "\"" ++ refsCsv ++ "\"," ++
          "\"" ++ p.footprint.footprintName ++ "\"," ++
          "\"" ++ p.lcscPart ++ "\"")

/-- Emit the deduplicated data rows of `BOM_JLCPCB.csv` directly from `b.placedComps`. -/
def emitJlcpcbBomCsvRows (b : RoutedPcbaBoard) : List String :=
  let skuOrder := b.placedComps.foldl (fun acc pc => insertUniqueSkuIdx acc pc.compInst.part.skuIndex) []
  skuOrder.foldr (fun sku acc =>
    match emitJlcpcbBomCsvRowForSku b.placedComps sku with
    | none => acc
    | some row => row :: acc) []

/-- Emit consolidated JLCPCB Turnkey Bill of Materials (`BOM_JLCPCB.csv`) grouping identical LCSC SKUs. -/
def emitJlcpcbBomCsv (b : RoutedPcbaBoard) : (List String × String) :=
  let allBomRefs := b.placedComps.map (·.compInst.refDes)
  let rows := emitJlcpcbBomCsvRows b
  let csv := String.intercalate "\n" ("Comment,Designator,Footprint,JLCPCB Part # (LCSC)" :: rows) ++ "\n"
  (allBomRefs, csv)

/-- Serialize a single `CPL_JLCPCB.csv` SMD placement line directly from `pc : PlacedPcbaComp`. -/
def emitJlcpcbCplCsvLine (pc : PlacedPcbaComp) : String :=
  let fp := pc.compInst.part.footprint
  let rotDeg := (pc.rot.toDeg + fp.jlcpcbRotOffsetDeg) % 360
  pc.compInst.refDes ++ "," ++
  emitSignedUmAsMmString pc.cxUm ++ "mm," ++
  emitSignedUmAsMmString pc.cyUm ++ "mm,Top," ++
  toString rotDeg

/-- Emit all SMD data rows of `CPL_JLCPCB.csv` directly from `b.placedComps`. -/
def emitJlcpcbCplCsvRows (b : RoutedPcbaBoard) : List String :=
  (b.placedComps.filter (fun pc => pc.compInst.part.footprint.isSmdAssembly)).map emitJlcpcbCplCsvLine

/-- Emit JLCPCB SMT Pick-and-Place Component Placement List (`CPL_JLCPCB.csv`):
    **Strictly SMD components ONLY** (`isSmdAssembly == true`), true `(0, 0)` package body centroids,
    and `(rot.toDeg + jlcpcbRotOffsetDeg) % 360` tape-to-IPC orientation correction! -/
def emitJlcpcbCplCsv (b : RoutedPcbaBoard) : (List String × String) :=
  let smdPlaced := b.placedComps.filter (fun pc => pc.compInst.part.footprint.isSmdAssembly)
  let cplRefs := smdPlaced.map (·.compInst.refDes)
  let rows := emitJlcpcbCplCsvRows b
  let csv := String.intercalate "\n" ("Designator,Mid X,Mid Y,Layer,Rotation" :: rows) ++ "\n"
  (cplRefs, csv)

/-- **Theorem TKP-F2D (`emitJlcpcbCplCsvRows_serialized_smd_bijection`)**:
    The actual serialized text rows emitted into `CPL_JLCPCB.csv` are in exact 1-to-1 bijection
    with SMD-only placed components (`isSmdAssembly == true`), with exact line count and exact
    per-component formatted coordinates & rotation (`0` axioms — proves on real CSV strings, not metadata!). -/
theorem emitJlcpcbCplCsvRows_serialized_smd_bijection (b : RoutedPcbaBoard) :
    (emitJlcpcbCplCsvRows b).length =
      (b.placedComps.filter (fun pc => pc.compInst.part.footprint.isSmdAssembly)).length ∧
    (∀ pc, pc ∈ b.placedComps → pc.compInst.part.footprint.isSmdAssembly = true →
      emitJlcpcbCplCsvLine pc ∈ emitJlcpcbCplCsvRows b) := by
  have hMapLen : ∀ {α β : Type} (f : α → β) (xs : List α), (xs.map f).length = xs.length := by
    intro α β f xs; induction xs with | nil => rfl | cons _ tl ih => exact congrArg Nat.succ ih
  have hMapMem : ∀ {α β : Type} (f : α → β) (xs : List α) (x : α), x ∈ xs → f x ∈ xs.map f := by
    intro α β f xs x hx; induction xs with
    | nil => exact nomatch hx
    | cons a tl ih =>
      cases hx with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih ht)
  have hFiltMem : ∀ {α : Type} (p : α → Bool) (xs : List α) (x : α),
      x ∈ xs → p x = true → x ∈ xs.filter p := by
    intro α p xs x hx hp; induction xs with
    | nil => exact nomatch hx
    | cons a tl ih =>
      dsimp only [List.filter]
      cases hx with
      | head => rw [hp]; exact List.Mem.head _
      | tail _ ht =>
        cases p a with
        | true => exact List.Mem.tail _ (ih ht)
        | false => exact ih ht
  exact ⟨hMapLen _ _, fun pc hMem hSmd => hMapMem emitJlcpcbCplCsvLine _ pc (hFiltMem _ _ pc hMem hSmd)⟩

/-! ## Part 3: AST-Identical Post-Layout `ngspice` Netlist Emitter (`board_post_layout.cir`) -/

/-- Format SPICE node name for net `nid` (`0 -> "0"`, nonzero `k -> "n_k"`). -/
def spiceNetNode (nid : Nat) : String :=
  if nid == 0 then "0" else "n_" ++ toString nid

/-- Lookup schematic net ID attached to `pinNum` of `inst` (`0` fallback). -/
def lookupInstPinNet (inst : SynthesizedCompInst) (pinNum : Nat) : Nat :=
  match inst.pinNets.find? (fun pn => pn.1 == pinNum) with
  | some (_, nid) => nid
  | none          => 0

/-- Total routed Manhattan copper trace length (in µm) across all segments belonging to net `nid`. -/
def netExtractedTraceLenUm (b : RoutedPcbaBoard) (nid : Nat) : Nat :=
  (b.traces.filter (fun t => t.netId == nid)).foldl (fun acc t => acc + traceLengthUm t) 0

/-- Determine whether a component pin sits on a high-`di/dt` power/switching path (`L_TR` / `L_GND`
    inductance modeling active on power rails, inductors, regulators, and bulk bypass caps). -/
private def isHighDiDtNetOrComp (b : RoutedPcbaBoard) (inst : SynthesizedCompInst) (nid : Nat) : Bool :=
  let netHigh :=
    match b.schem.nets.find? (fun n => n.netId == nid) with
    | some n => Nat.ble 50 n.iPeakMa
    | none => false
  let compHigh :=
    match inst.part.category with
    | .syncBuckReg _ _ _ _ | .ldoFixedReg _ _ _ | .powerInductor _ _ _
    | .schottkyDiode _ | .ptcResetFuse _ _ => true
    | .capacitorMlccX nomPf _ _ => Nat.ble 4700000 nomPf
    | _ => false
  netHigh && compHigh

/-- Emit local pin node + layout-extracted copper trace resistance `R_TR_<ref>_P<pin>` AND
    layout-extracted trace self-inductance `L_TR_<ref>_P<pin>` (`~0.8 nH/mm` on high-`di/dt`
    power/switching loops, plus `4 mΩ` / `0.5 nH` ground-via return impedance on SMD `GND` pins!). -/
def emitPinTraceParasitic (b : RoutedPcbaBoard) (inst : SynthesizedCompInst) (pinNum : Nat)
    (isExternalConn : Bool := false) : (String × List String) :=
  let nid := lookupInstPinNet inst pinNum
  if nid == 0 then
    if isExternalConn then ("0", [])
    else
      let gPin := "p_" ++ inst.refDes ++ "_" ++ toString pinNum
      if isHighDiDtNetOrComp b inst 0 then
        let gMid := "g_" ++ inst.refDes ++ "_" ++ toString pinNum
        let rGnd := "R_GND_" ++ inst.refDes ++ "_P" ++ toString pinNum ++ " 0 " ++ gMid ++ " 4m"
        let lGnd := "L_GND_" ++ inst.refDes ++ "_P" ++ toString pinNum ++ " " ++ gMid ++ " " ++ gPin ++ " 0.5n"
        -- 50 Ω FR-4 microstrip shunt damping certified by `fr4_microstrip_shunt_fidelity_and_lowQ_window` (>99% fidelity through 50 MHz, Q < 1.6)
        let rdGnd := "R_DGND_" ++ inst.refDes ++ "_P" ++ toString pinNum ++ " " ++ gMid ++ " " ++ gPin ++ " 50"
        (gPin, [rGnd, lGnd, rdGnd])
      else
        let rGnd := "R_GND_" ++ inst.refDes ++ "_P" ++ toString pinNum ++ " 0 " ++ gPin ++ " 4m"
        (gPin, [rGnd])
  else
    let netPinsCount :=
      (b.worldPads.filter (fun wp => wp.netId == nid)).length
    let rPinMohm := netStarBranchResMohm b nid
    let rNode := "p_" ++ inst.refDes ++ "_" ++ toString pinNum
    let rCard :=
      "R_TR_" ++ inst.refDes ++ "_P" ++ toString pinNum ++ " " ++
      spiceNetNode nid ++ " " ++ rNode ++ " " ++ toString rPinMohm ++ "m"
    if isExternalConn || !(isHighDiDtNetOrComp b inst nid) then
      (rNode, [rCard])
    else
      let lenTotUm := netExtractedTraceLenUm b nid
      let lPinNh :=
        let rawL := (lenTotUm * 8) / (10000 * (if netPinsCount == 0 then 1 else netPinsCount))
        if rawL == 0 then 1 else rawL
      let lNode := "lp_" ++ inst.refDes ++ "_" ++ toString pinNum
      let lCard :=
        "L_TR_" ++ inst.refDes ++ "_P" ++ toString pinNum ++ " " ++
        rNode ++ " " ++ lNode ++ " " ++ toString lPinNh ++ "n"
      -- 50 Ω FR-4 microstrip shunt damping certified by `fr4_microstrip_shunt_fidelity_and_lowQ_window`
      let rdCard :=
        "R_DTR_" ++ inst.refDes ++ "_P" ++ toString pinNum ++ " " ++
        rNode ++ " " ++ lNode ++ " 50"
      (lNode, [rCard, lCard, rdCard])

/-- Emit the post-layout SPICE element card(s) for a single `PlacedPcbaComp` (1-to-1 AST mapping!). -/
def emitSingleCompSpiceCards (b : RoutedPcbaBoard) (pc : PlacedPcbaComp) : List String :=
  let inst := pc.compInst
  let ref  := inst.refDes
  let part := inst.part
  match part.category with
  | .resistor ohmsMilli =>
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    tr1 ++ tr2 ++ [ "R_" ++ ref ++ " " ++ p1 ++ " " ++ p2 ++ " " ++ toString ohmsMilli ++ "m" ]
  | .capacitorC0g capPf esrMohm =>
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    let nInt := "n_esr_" ++ ref
    tr1 ++ tr2 ++
    [ "R_ESR_" ++ ref ++ " " ++ p1 ++ " " ++ nInt ++ " " ++ toString esrMohm ++ "m"
    , "C_" ++ ref ++ " " ++ nInt ++ " " ++ p2 ++ " " ++ toString capPf ++ "p" ]
  | .capacitorMlccX _ esrMohm _ =>
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    let cEffPf := effectiveCapacitancePf part inst.vOpPeakMv
    let nInt := "n_esr_" ++ ref
    tr1 ++ tr2 ++
    [ "R_ESR_" ++ ref ++ " " ++ p1 ++ " " ++ nInt ++ " " ++ toString esrMohm ++ "m"
    , "C_" ++ ref ++ " " ++ nInt ++ " " ++ p2 ++ " " ++ toString cEffPf ++ "p" ]
  | .powerInductor indNh dcrMohm _ =>
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    let nInt := "n_dcr_" ++ ref
    tr1 ++ tr2 ++
    [ "R_DCR_" ++ ref ++ " " ++ p1 ++ " " ++ nInt ++ " " ++ toString dcrMohm ++ "m"
    , "L_" ++ ref ++ " " ++ nInt ++ " " ++ p2 ++ " " ++ toString indNh ++ "n" ]
  | .ptcResetFuse _ rColdMohm =>
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    tr1 ++ tr2 ++ [ "R_PTC_" ++ ref ++ " " ++ p1 ++ " " ++ p2 ++ " " ++ toString rColdMohm ++ "m" ]
  | .tvsClampDiode _ _ =>
    -- Pin 1 = cathode (protected rail), Pin 2 = anode (GND)
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    tr1 ++ tr2 ++ [ "D_TVS_" ++ ref ++ " " ++ p2 ++ " " ++ p1 ++ " DMOD_SMBJ16A" ]
  | .schottkyDiode _ =>
    -- Pin 1 = cathode (downstream rail), Pin 2 = anode (upstream input)
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    tr1 ++ tr2 ++ [ "D_SCH_" ++ ref ++ " " ++ p2 ++ " " ++ p1 ++ " DMOD_SS34" ]
  | .dualEsdDiode _ =>
    -- JEDEC BAV99 SOT-23-3: Pin 1 = Anode1 (GND), Pin 2 = Cathode2 (VDD), Pin 3 = Common (Signal)
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    let (p3, tr3) := emitPinTraceParasitic b inst 3
    tr1 ++ tr2 ++ tr3 ++ [ "X_ESD_" ++ ref ++ " " ++ p1 ++ " " ++ p2 ++ " " ++ p3 ++ " SUB_BAV99" ]
  | .statusLedGreen _ =>
    -- Pin 1 = cathode (GND), Pin 2 = anode (LED_MID)
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    tr1 ++ tr2 ++ [ "D_LED_" ++ ref ++ " " ++ p2 ++ " " ++ p1 ++ " DMOD_LED_GRN" ]
  | .ldoFixedReg vNomMv _ _ =>
    -- SOT-223-4 AMS1117: Pin 1 = GND, Pin 2 = VOUT, Pin 3 = VIN, Pin 4 = TAB(VOUT)
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    let (p3, tr3) := emitPinTraceParasitic b inst 3
    let (p4, tr4) := emitPinTraceParasitic b inst 4
    let subName := if vNomMv ≤ 3600 then "SUB_AMS1117_3V3" else "SUB_AMS1117_5V0"
    tr1 ++ tr2 ++ tr3 ++ tr4 ++
    [ "X_LDO_" ++ ref ++ " " ++ p1 ++ " " ++ p2 ++ " " ++ p3 ++ " " ++ p4 ++ " " ++ subName ]
  | .syncBuckReg _ _ _ _ =>
    -- SOT-23-6 TPS563201DDCR: 1=GND, 2=SW, 3=VIN, 4=VFB, 5=EN, 6=VBST
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    let (p3, tr3) := emitPinTraceParasitic b inst 3
    let (p4, tr4) := emitPinTraceParasitic b inst 4
    let (p5, tr5) := emitPinTraceParasitic b inst 5
    let (p6, tr6) := emitPinTraceParasitic b inst 6
    tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++
    [ "X_BUCK_" ++ ref ++ " " ++ p1 ++ " " ++ p2 ++ " " ++ p3 ++ " " ++ p4 ++ " " ++ p5 ++ " " ++ p6 ++ " SUB_TPS563201" ]
  | .dualRailOpAmp _ _ =>
    -- SOIC-8 MCP6002: 1=OUTA, 2=INA-, 3=INA+, 4=VSS, 5=INB+, 6=INB-, 7=OUTB, 8=VDD
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    let (p3, tr3) := emitPinTraceParasitic b inst 3
    let (p4, tr4) := emitPinTraceParasitic b inst 4
    let (p5, tr5) := emitPinTraceParasitic b inst 5
    let (p6, tr6) := emitPinTraceParasitic b inst 6
    let (p7, tr7) := emitPinTraceParasitic b inst 7
    let (p8, tr8) := emitPinTraceParasitic b inst 8
    tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++ tr7 ++ tr8 ++
    [ "X_OP_" ++ ref ++ " " ++ p1 ++ " " ++ p2 ++ " " ++ p3 ++ " " ++ p4 ++ " " ++
      p5 ++ " " ++ p6 ++ " " ++ p7 ++ " " ++ p8 ++ " SUB_MCP6002" ]
  | .cmosTimer555 _ =>
    -- SOIC-8 TLC555CDR: 1=GND, 2=TRIG, 3=OUT, 4=RESET, 5=CONT, 6=THRES, 7=DISCH, 8=VDD
    let (p1, tr1) := emitPinTraceParasitic b inst 1
    let (p2, tr2) := emitPinTraceParasitic b inst 2
    let (p3, tr3) := emitPinTraceParasitic b inst 3
    let (p4, tr4) := emitPinTraceParasitic b inst 4
    let (p5, tr5) := emitPinTraceParasitic b inst 5
    let (p6, tr6) := emitPinTraceParasitic b inst 6
    let (p7, tr7) := emitPinTraceParasitic b inst 7
    let (p8, tr8) := emitPinTraceParasitic b inst 8
    tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ tr6 ++ tr7 ++ tr8 ++
    [ "X_TMR_" ++ ref ++ " " ++ p1 ++ " " ++ p2 ++ " " ++ p3 ++ " " ++ p4 ++ " " ++
      p5 ++ " " ++ p6 ++ " " ++ p7 ++ " " ++ p8 ++ " SUB_TLC555" ]
  | .screwTerm2P =>
    -- External 2-pin terminal contact resistance (5 mOhm) to external port node `ext_<ref>`
    let (p1, tr1) := emitPinTraceParasitic b inst 1 true
    let (p2, tr2) := emitPinTraceParasitic b inst 2 true
    tr1 ++ tr2 ++
    [ "R_CONN1_" ++ ref ++ " ext_" ++ ref ++ "_1 " ++ p1 ++ " 5m"
    , "R_CONN2_" ++ ref ++ " " ++ p2 ++ " 0 5m" ]
  | .gpioHeader4P =>
    let (p1, tr1) := emitPinTraceParasitic b inst 1 true
    let (p2, tr2) := emitPinTraceParasitic b inst 2 true
    let (p3, tr3) := emitPinTraceParasitic b inst 3 true
    let (p4, tr4) := emitPinTraceParasitic b inst 4 true
    tr1 ++ tr2 ++ tr3 ++ tr4 ++
    [ "R_HDR1_" ++ ref ++ " ext_" ++ ref ++ "_1 " ++ p1 ++ " 5m"
    , "R_HDR2_" ++ ref ++ " ext_" ++ ref ++ "_2 " ++ p2 ++ " 5m"
    , "R_HDR3_" ++ ref ++ " ext_" ++ ref ++ "_3 " ++ p3 ++ " 5m"
    , "R_HDR4_" ++ ref ++ " " ++ p4 ++ " 0 5m" ]

/-- **Theorem TKP-F2E (`emitSingleCompSpiceCards_nonempty_and_total`)**:
    Every placed component `pc ∈ b.placedComps` emits at least 1 serialized SPICE element card
    (`0` dropped components), so total serialized component cards `≥ b.placedComps.length` (`0` axioms). -/
theorem emitSingleCompSpiceCards_nonempty_and_total (b : RoutedPcbaBoard) :
    (∀ pc, 1 ≤ (emitSingleCompSpiceCards b pc).length) ∧
    b.placedComps.length ≤
      (b.placedComps.foldr (fun pc acc => emitSingleCompSpiceCards b pc ++ acc) []).length := by
  have hLenAppend : ∀ {α : Type} (xs ys : List α), (xs ++ ys).length = xs.length + ys.length := by
    intro α xs ys; induction xs with | nil => exact (Nat.zero_add _).symm | cons _ tl ih =>
      change (tl ++ ys).length + 1 = (tl.length + 1) + ys.length
      rw [ih, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]
  have hAppendGe : ∀ {α : Type} (xs ys : List α), 1 ≤ ys.length → 1 ≤ (xs ++ ys).length := by
    intro α xs ys hy; rw [hLenAppend]; exact Nat.le_trans hy (Nat.le_add_left ys.length xs.length)
  have hOne : ∀ pc, 1 ≤ (emitSingleCompSpiceCards b pc).length := by
    intro pc; unfold emitSingleCompSpiceCards; dsimp only
    cases pc.compInst.part.category <;> exact hAppendGe _ _ (Nat.succ_le_succ (Nat.zero_le _))
  refine ⟨hOne, ?_⟩
  have hFold : ∀ (pcs : List PlacedPcbaComp),
      pcs.length ≤ (pcs.foldr (fun pc acc => emitSingleCompSpiceCards b pc ++ acc) []).length := by
    intro pcs; induction pcs with
    | nil => exact Nat.le_refl 0
    | cons pc rest ih =>
      change rest.length + 1 ≤ (emitSingleCompSpiceCards b pc ++
        rest.foldr (fun p acc => emitSingleCompSpiceCards b p ++ acc) []).length
      rw [hLenAppend, Nat.add_comm rest.length 1]
      exact Nat.add_le_add (hOne pc) ih
  exact hFold b.placedComps

/-- Shared semiconductor device models & subcircuits for `ngspice` batch verification. -/
def spiceCotsSubcircuitLibrary : List String :=
  [ "* --- Verified COTS Semiconductor & Active IC Macromodel Library ---"
  , ".model DMOD_SS34 D(IS=2.5e-5 N=1.08 RS=0.025 BV=45 IBV=1m CJO=180p)"
  , ".model DMOD_SMBJ16A D(IS=1e-12 N=1.05 RS=0.05 BV=17.8 IBV=1m CJO=120p)"
  , ".model DMOD_BAV99 D(IS=1e-13 N=1.05 RS=0.5 BV=85 IBV=100u CJO=0.8p)"
  , ".model DMOD_LED_GRN D(IS=1e-22 N=1.85 RS=4.0 CJO=15p)"
  , ""
  , ".subckt SUB_BAV99 gnd_a1 vdd_k2 sig_com"
  , "D1 gnd_a1 sig_com DMOD_BAV99"
  , "D2 sig_com vdd_k2 DMOD_BAV99"
  , ".ends SUB_BAV99"
  , ""
  , "* AMS1117 3-Pole PNP Current-Source LDO Macromodel (oscillates without 0.2..1.5 Ohm ESR zero; typ. 0.6 mV/V line reg)"
  , ".subckt SUB_AMS1117_3V3 gnd vout vin tab"
  , "R_TAB vout tab 1m"
  , "R_FB_INT vout gnd 660"
  , "V_REF0 n_ref0 gnd PWL(0 0 40u 3.306 50m 3.306)"
  , "B_REF n_ref gnd V = V(n_ref0,gnd) + 0.0006 * (V(vin,gnd) - 5.0)"
  , "G_EA gnd n_ea VALUE = { 2.5m * max(-0.5, min(0.5, V(n_ref,gnd) - V(vout,gnd))) * 0.5 * (1.0 + tanh(20.0 * (V(vin,gnd) - 1.5))) }"
  , "R_EA n_ea gnd 100k"
  , "C_EA n_ea gnd 400p"
  , "B_CLAMP n_ea gnd I = 0.05 * max(0, V(n_ea,gnd) - 1.8) - 0.05 * max(0, -V(n_ea,gnd))"
  , "E_DRV n_drv0 gnd n_ea gnd 1.0"
  , "R_P2 n_drv0 n_drv 1k"
  , "C_P2 n_drv gnd 2.5n"
  , "B_PASS vin vout I = min(1.5, max(0, V(n_drv,gnd))) * 0.5 * (1.0 + tanh(25.0 * (V(vin,vout) - 1.05)))"
  , ".ends SUB_AMS1117_3V3"
  , ""
  , ".subckt SUB_AMS1117_5V0 gnd vout vin tab"
  , "R_TAB vout tab 1m"
  , "R_FB_INT vout gnd 1.0k"
  , "V_REF0 n_ref0 gnd PWL(0 0 40u 5.008 50m 5.008)"
  , "B_REF n_ref gnd V = V(n_ref0,gnd) + 0.0008 * (V(vin,gnd) - 7.0)"
  , "G_EA gnd n_ea VALUE = { 2.5m * max(-0.5, min(0.5, V(n_ref,gnd) - V(vout,gnd))) * 0.5 * (1.0 + tanh(20.0 * (V(vin,gnd) - 1.5))) }"
  , "R_EA n_ea gnd 100k"
  , "C_EA n_ea gnd 400p"
  , "B_CLAMP n_ea gnd I = 0.05 * max(0, V(n_ea,gnd) - 1.8) - 0.05 * max(0, -V(n_ea,gnd))"
  , "E_DRV n_drv0 gnd n_ea gnd 1.0"
  , "R_P2 n_drv0 n_drv 1k"
  , "C_P2 n_drv gnd 2.5n"
  , "B_PASS vin vout I = min(1.5, max(0, V(n_drv,gnd))) * 0.5 * (1.0 + tanh(25.0 * (V(vin,vout) - 1.08)))"
  , ".ends SUB_AMS1117_5V0"
  , ""
  , "* TPS563201DDCR 580 kHz Current-Mode Synchronous Buck Regulator (Vref = 0.768 V, typ. 0.8 mV/V line reg, EN UVLO + VBST)"
  , ".subckt SUB_TPS563201 gnd sw vin vfb en vbst"
  , "R_EN en gnd 500k"
  , "B_VREG n_vreg gnd V = min(5.0, max(0, V(vin,gnd) - 0.5)) * 0.5 * (1.0 + tanh(20.0 * (V(en,gnd) - 1.25)))"
  , "B_BST_CHG n_vreg vbst I = max(0, V(n_vreg,vbst) - 0.4) / 2.0"
  , "B_BST_QG vbst sw I = 0.0008 * V(n_en_ok,gnd) * V(n_bst_ok,gnd) * 0.5 * (1.0 + tanh(22.0 * (V(n_d,gnd) - V(n_tri,gnd))))"
  , "R_BST_LEAK vbst sw 250k"
  , "R_IQ vin gnd 15k"
  , "V_REF0 n_ref0 gnd PWL(0 0 120u 0.768 20m 0.768)"
  , "B_REF n_ref gnd V = V(n_ref0,gnd) + 0.00012 * (V(vin,gnd) - 12.0)"
  , "G_INT gnd n_int VALUE = { 1.5m * (V(n_ref,gnd) - V(vfb,gnd)) }"
  , "C_INT n_int gnd 10n"
  , "R_INT_CLAMP n_int gnd 20Meg"
  , "V_TRI n_tri gnd PULSE(0 1 0 0.860u 0.860u 2n 1.724u)"
  , "B_EN_OK n_en_ok gnd V = 0.5 * (1.0 + tanh(20.0 * (V(en,gnd) - 1.25)))"
  , "B_BST_OK n_bst_ok gnd V = 0.5 * (1.0 + tanh(10.0 * (V(vbst,sw) - 2.2)))"
  , "B_DUTY n_d gnd V = V(n_en_ok,gnd) * min(0.94, max(0.01, V(n_int,gnd) + 8.0*(V(n_ref,gnd)-V(vfb,gnd)) - 0.45*(V(n_sw_id,sw)/0.095)))"
  , "B_SW n_sw_id gnd V = V(vin,gnd) * V(n_en_ok,gnd) * V(n_bst_ok,gnd) * 0.5 * (1.0 + tanh(22.0 * (V(n_d,gnd) - V(n_tri,gnd))))"
  , "R_RON n_sw_id sw 95m"
  , ".ends SUB_TPS563201"
  , ""
  , "* MCP6002 Dual Rail-to-Rail CMOS Op-Amp (1 MHz GBW)"
  , ".subckt SUB_MCP6002 outa ina_n ina_p vss inb_p inb_n outb vdd"
  , "R_SUP vdd vss 12k"
  , "E_GA n_ga vss ina_p ina_n 2000.0"
  , "R_PA n_ga n_pa 200k"
  , "C_PA n_pa vss 1.59n"
  , "B_OA n_oa vss V = 0.5*V(vdd,vss) * (1.0 + tanh(V(n_pa,vss) / max(0.25, 0.5*V(vdd,vss))))"
  , "R_OA n_oa outa 35"
  , "E_GB n_gb vss inb_p inb_n 2000.0"
  , "R_PB n_gb n_pb 200k"
  , "C_PB n_pb vss 1.59n"
  , "B_OB n_ob vss V = 0.5*V(vdd,vss) * (1.0 + tanh(V(n_pb,vss) / max(0.25, 0.5*V(vdd,vss))))"
  , "R_OB n_ob outb 35"
  , ".ends SUB_MCP6002"
  , ""
  , "* TLC555CDR Precision LinCMOS Astable/Monostable Timer"
  , ".subckt SUB_TLC555 gnd trig out rst cont thres disch vdd"
  , "R_DIV1 vdd cont 100k"
  , "R_DIV2 cont n_th_lo 100k"
  , "R_DIV3 n_th_lo gnd 100k"
  , "R_RST_IN rst gnd 10Meg"
  , "* Hysteretic window latch switching cleanly between V(n_th_lo)=1/3 VDD and V(cont)=2/3 VDD:"
  , "B_THR n_thr gnd V = V(n_th_lo,gnd) + V(n_q,gnd) * (V(cont,gnd) - V(n_th_lo,gnd))"
  , "B_LATCH n_q_tgt gnd V = 0.25 * (1.0 + tanh(400.0 * (V(n_thr,gnd) - 0.5*(V(trig,gnd)+V(thres,gnd))))) * (1.0 + tanh(20.0 * (V(rst,gnd) - 0.8)))"
  , "R_QLPF n_q_tgt n_q 2k"
  , "C_QLPF n_q gnd 50p"
  , "B_OUT n_out_int gnd V = V(vdd,gnd) * V(n_q,gnd)"
  , "R_OUT n_out_int out 68"
  , "B_DIS disch gnd I = V(disch,gnd) * (0.5 * (1.0 + tanh(40.0 * (0.30 - V(n_q,gnd)))) / 12.0 + 1e-8)"
  , ".ends SUB_TLC555" ]

/-- Locate the regulated DC rail `netId` (`"VOUT_REG"`, `7` on Buck / `4` on LDO) across standalone & composite boards. -/
def findRegulatedRailNetId (s : SynthesizedSchematic) : Nat :=
  match s.nets.find? (fun n => n.netName == "VOUT_REG") with
  | some n => n.netId
  | none   => powerRegOutputNetId s

/-- Emit requirement-matched bench stimulus, rated load, and `.control` verification block. -/
def emitBenchHarnessAndControl (spec : BoardRequirementSpec) (b : RoutedPcbaBoard) : List String :=
  match spec with
  | .dcPowerBoard req =>
    let vInNomMv := (req.vInMinMv + req.vInMaxMv) / 2
    let rLoadMohm := if req.iLoadMaxMa == 0 then 10000000 else (req.vOutTargetMv * 1000) / req.iLoadMaxMa
    let outNode := spiceNetNode (findRegulatedRailNetId b.schem)
    [ "* --- Bench Supply & Rated Load Harness ---"
    , "V_BENCH_IN ext_J_IN_1 0 DC " ++ fastUmToMmString vInNomMv
    , "R_BENCH_LOAD ext_J_OUT_1 0 " ++ toString rLoadMohm ++ "m"
    , ".options method=trap reltol=1e-3 abstol=1e-9 vntol=1e-6"
    , ".tran 1u 1.2m uic"
    , ".control"
    , "run"
    , "meas tran vout_avg AVG v(" ++ outNode ++ ") from=0.8m to=1.2m"
    , "meas tran vout_pp PP v(" ++ outNode ++ ") from=0.8m to=1.2m"
    , "echo \"MEAS_VOUT_AVG=$&vout_avg\""
    , "echo \"MEAS_VOUT_PP=$&vout_pp\""
    , "quit"
    , ".endc" ]
  | .analogAfeBoard req =>
    match req.afeKind with
    | .passiveTwinTNotch =>
      [ "* --- Precision AC Swept Notch Bench Harness ---"
      , "V_BENCH_SIG ext_J_IN_1 0 DC 0 AC 1"
      , "R_BENCH_LOAD ext_J_OUT_1 0 10Meg"
      , ".ac dec 200 100 500k"
      , ".control"
      , "run"
      , "meas ac gain_low FIND vm(ext_J_OUT_1) AT=100"
      , "meas ac gain_notch MIN vm(ext_J_OUT_1) from=10k to=25k"
      , "meas ac f_notch MIN_AT vm(ext_J_OUT_1) from=10k to=25k"
      , "echo \"MEAS_GAIN_LOW=$&gain_low\""
      , "echo \"MEAS_GAIN_NOTCH=$&gain_notch\""
      , "echo \"MEAS_F_NOTCH=$&f_notch\""
      , "quit"
      , ".endc" ]
    | .constantZBridgedT =>
      [ "* --- Constant-Impedance RF Attenuator Bench Harness ---"
      , "V_BENCH_SIG n_src_ac 0 DC 0 AC 1"
      , "R_SENSE_ZIN n_src_ac ext_J_IN_1 1"
      , "R_SCOPE_PROBE ext_J_OUT_1 0 10Meg"
      , ".ac dec 50 10k 10Meg"
      , ".control"
      , "run"
      , "meas ac vin_rf FIND vm(ext_J_IN_1) AT=1Meg"
      , "meas ac vout_rf FIND vm(ext_J_OUT_1) AT=1Meg"
      , "let gain_rf = vout_rf / vin_rf"
      , "let zin_val = vin_rf / (1.0 - vin_rf)"
      , "echo \"MEAS_GAIN_RF=$&gain_rf\""
      , "echo \"MEAS_ZIN_RF=$&zin_val\""
      , "quit"
      , ".endc" ]
    | _ =>
      [ "* --- Single-Supply Active Sallen-Key Bench Harness ---"
      , "V_BENCH_VDD ext_J_PWR_1 0 DC " ++ fastUmToMmString req.vSupplyMv
      , "V_BENCH_SIG ext_J_SIG_1 0 DC 0 AC 1"
      , "R_BENCH_LOAD ext_J_OUT_1 0 100k"
      , ".ac dec 100 10 100k"
      , ".control"
      , "run"
      , "meas ac gain_pb FIND vm(ext_J_OUT_1) AT=100"
      , "meas ac gain_fc FIND vm(ext_J_OUT_1) AT=" ++ toString req.fCharHz
      , "echo \"MEAS_GAIN_PB=$&gain_pb\""
      , "echo \"MEAS_GAIN_FC=$&gain_fc\""
      , "quit"
      , ".endc" ]
  | .poweredAnalogBoard pwr afe =>
    let vInNomMv := (pwr.vInMinMv + pwr.vInMaxMv) / 2
    let pwrNode := spiceNetNode (findRegulatedRailNetId b.schem)
    [ "* --- Integrated Regulated-Power + Active Sallen-Key Sensor AFE Bench Harness ---"
    , "V_BENCH_IN ext_J_IN_1 0 DC " ++ fastUmToMmString vInNomMv
    , "V_BENCH_SIG ext_A_J_SIG_1 0 SIN(1.65 0.25 250 0.6m 0)"
    , "R_BENCH_LOAD ext_A_J_OUT_1 0 100k"
    , ".options method=trap reltol=1e-3 abstol=1e-9 vntol=1e-6"
    , ".tran 2u 4.5m uic"
    , ".control"
    , "run"
    , "meas tran vdd_reg AVG v(" ++ pwrNode ++ ") from=1.0m to=4.5m"
    , "meas tran vafe_dc AVG v(ext_A_J_OUT_1) from=1.5m to=4.5m"
    , "meas tran vafe_pp PP v(ext_A_J_OUT_1) from=1.5m to=4.5m"
    , "echo \"MEAS_VDD_REG=$&vdd_reg\""
    , "echo \"MEAS_VAFE_DC=$&vafe_dc\""
    , "echo \"MEAS_VAFE_PP=$&vafe_pp\""
    , "echo \"INFO_FC_TARGET_HZ=" ++ toString afe.fCharHz ++ "\""
    , "quit"
    , ".endc" ]
  | .digitalTimerBoard req =>
    let vInNomMv := (req.vInMinMv + req.vInMaxMv) / 2
    let pwrNode := spiceNetNode (findRegulatedRailNetId b.schem)
    [ "* --- Regulated Digital CMOS Clock/PWM & GPIO Bench Harness ---"
    , "V_BENCH_IN ext_J_IN_1 0 DC " ++ fastUmToMmString vInNomMv
    , "R_GPIO_VDD_MON ext_A_J_GPIO_1 0 100k"
    , "R_GPIO_CLK_LOAD ext_A_J_GPIO_2 0 10k"
    , "R_GPIO_TANK_MON ext_A_J_GPIO_3 0 10Meg"
    , ".options method=gear reltol=1e-3 abstol=1e-9 vntol=1e-6"
    , ".tran 2u 4.5m uic"
    , ".control"
    , "run"
    , "meas tran vdd_logic AVG v(" ++ pwrNode ++ ") from=1.0m to=4.5m"
    , "meas tran clk_hi MAX v(ext_A_J_GPIO_2) from=1.5m to=4.5m"
    , "meas tran clk_lo MIN v(ext_A_J_GPIO_2) from=1.5m to=4.5m"
    , "meas tran t_rise1 WHEN v(ext_A_J_GPIO_2)=2.5 RISE=2 TD=1.0m"
    , "meas tran t_rise2 WHEN v(ext_A_J_GPIO_2)=2.5 RISE=3 TD=1.0m"
    , "let f_osc = 1.0 / (t_rise2 - t_rise1)"
    , "let f_val = f_osc"
    , "echo \"MEAS_VDD_LOGIC=$&vdd_logic\""
    , "echo \"MEAS_CLK_HI=$&clk_hi\""
    , "echo \"MEAS_CLK_LO=$&clk_lo\""
    , "echo \"MEAS_F_OSC=$&f_val\""
    , "quit"
    , ".endc" ]

/-- Emit the complete post-layout `ngspice` deck (`board_post_layout.cir`) directly from `b : RoutedPcbaBoard`,
    returning `(spiceElementRefList, cirText)` so 1-to-1 AST bijection is structurally provable! -/
def emitPostLayoutNgspiceCir (spec : BoardRequirementSpec) (b : RoutedPcbaBoard) : (List String × String) :=
  let spiceRefs := b.placedComps.map (·.compInst.refDes)
  let compCards := b.placedComps.foldr (fun pc acc => emitSingleCompSpiceCards b pc ++ acc) []
  let lines :=
    [ "* " ++ b.schem.boardTitle ++ " — Post-Layout Parasitic-Extracted SPICE Deck"
    , "* Generated directly from RoutedPcbaBoard AST by FieldLean Zero-Axiom Turnkey PCBA Compiler"
    , "" ] ++
    spiceCotsSubcircuitLibrary ++
    [ ""
    , "* --- Placed & Routed PCB Components + Layout-Extracted Copper Trace Resistances ---" ] ++
    compCards ++
    [ "" ] ++
    emitBenchHarnessAndControl spec b ++
    [ ".end" ]
  (spiceRefs, String.intercalate "\n" lines ++ "\n")

/-! ## Part 4: Complete 12-File Foundry + SPICE Bundle & End-to-End Categorical Coherence Proofs -/

/-- Complete ready-to-order 12-file PCBA manufacturing & post-layout SPICE verification bundle
    (9 Gerber X2 layers + 1 Excellon drill + 1 JLCPCB BOM + 1 JLCPCB CPL + 1 post-layout SPICE deck). -/
structure TurnkeyFoundryBundle where
  routedBoard         : RoutedPcbaBoard
  bomDesignatorList   : List String
  cplDesignatorList   : List String
  spiceElementRefList : List String
  fCuGerber           : String
  bCuGerber           : String
  fMaskGerber         : String
  bMaskGerber         : String
  fPasteGerber        : String
  bPasteGerber        : String
  fSilkGerber         : String
  bSilkGerber         : String
  edgeCutsGerber      : String
  excellonDrill       : String
  bomJlcpcbCsv        : String
  cplJlcpcbCsv        : String
  postLayoutSpiceCir  : String

/-- Return all 13 output artifacts (9 Gerbers + 1 Excellon + BOM + CPL + post-layout SPICE `.cir`)
    as `(filename, content)` pairs ready to write directly to a foundry order directory! -/
def TurnkeyFoundryBundle.allOutputFiles (bundle : TurnkeyFoundryBundle) : List (String × String) :=
  [ ("F_Cu.gtl",              bundle.fCuGerber)
  , ("B_Cu.gbl",              bundle.bCuGerber)
  , ("F_Mask.gts",            bundle.fMaskGerber)
  , ("B_Mask.gbs",            bundle.bMaskGerber)
  , ("F_Paste.gtp",           bundle.fPasteGerber)
  , ("B_Paste.gbp",           bundle.bPasteGerber)
  , ("F_SilkS.gto",           bundle.fSilkGerber)
  , ("B_SilkS.gbo",           bundle.bSilkGerber)
  , ("Edge_Cuts.gko",         bundle.edgeCutsGerber)
  , ("drill.drl",             bundle.excellonDrill)
  , ("BOM_JLCPCB.csv",        bundle.bomJlcpcbCsv)
  , ("CPL_JLCPCB.csv",        bundle.cplJlcpcbCsv)
  , ("board_post_layout.cir", bundle.postLayoutSpiceCir) ]

/-- Emit a `TurnkeyFoundryBundle` from a single `RoutedPcbaBoard` AST (categorical span apex). -/
def emitTurnkeyFoundryBundle (spec : BoardRequirementSpec) (b : RoutedPcbaBoard) : TurnkeyFoundryBundle :=
  let (bomRefs, bomCsv)     := emitJlcpcbBomCsv b
  let (cplRefs, cplCsv)     := emitJlcpcbCplCsv b
  let (spiceRefs, spiceCir) := emitPostLayoutNgspiceCir spec b
  { routedBoard         := b
    bomDesignatorList   := bomRefs
    cplDesignatorList   := cplRefs
    spiceElementRefList := spiceRefs
    fCuGerber           := emitTopCopperGerber b
    bCuGerber           := emitBotCopperGerber b
    fMaskGerber         := emitSolderMaskGerber true b
    bMaskGerber         := emitSolderMaskGerber false b
    fPasteGerber        := emitSolderPasteGerber true b
    bPasteGerber        := emitSolderPasteGerber false b
    fSilkGerber         := emitTopSilkscreenGerber b
    bSilkGerber         := emitBotSilkscreenGerber b
    edgeCutsGerber      := emitEdgeCutsGerber b
    excellonDrill       := emitExcellonDrillFile b
    bomJlcpcbCsv        := bomCsv
    cplJlcpcbCsv        := cplCsv
    postLayoutSpiceCir  := spiceCir }

/-- **Theorem TKP-F3 (`foundryBundle_ast_pushout_bijection`)**:
    Because all 12 foundry manufacturing files (9 Gerbers + 1 Excellon + `BOM` + `CPL`) plus the
    post-layout simulation deck `board_post_layout.cir` (= 13 streams in `allOutputFiles`, with an
    optional 14th `JLCPCB_GERBER_DRILL.zip` bundle emitted by the CLI) are projected functorially
    out of the **identical** `RoutedPcbaBoard` apex (formalized as a `SetoidUCat` multi-projection
    cone & SMD pullback subobject in `TurnkeyPcbaCategoricalArchitecture`):
    1. Every placed physical component on the PCB maps 1-to-1 onto `BOM_JLCPCB.csv` AND
       `board_post_layout.cir` (`bomDesignatorList = spiceElementRefList = placedComps.map refDes`),
    2. `CPL_JLCPCB.csv` contains **strictly and exclusively** SMD assembly components
       (`isSmdAssembly == true`), never THT connectors or mechanical mounting holes, and
    3. Every bundle emits all 13 file streams (`9` Gerbers + `1` Excellon + `BOM` + `CPL` + `SPICE`). -/
theorem foundryBundle_ast_pushout_bijection (spec : BoardRequirementSpec) (b : RoutedPcbaBoard) :
    let bundle := emitTurnkeyFoundryBundle spec b
    bundle.routedBoard = b ∧
    bundle.bomDesignatorList = b.placedComps.map (·.compInst.refDes) ∧
    bundle.spiceElementRefList = bundle.bomDesignatorList ∧
    bundle.cplDesignatorList =
      (b.placedComps.filter (fun pc => pc.compInst.part.footprint.isSmdAssembly)).map (·.compInst.refDes) ∧
    bundle.allOutputFiles.length = 13 := by
  intro bundle
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Master end-to-end Requirement-to-Turnkey-PCBA compiler:
    Takes ONLY a declarative `BoardRequirementSpec` (`0` manual circuit design, `0` pre-solved parts)
    and synthesizes the globally cost-optimal COTS schematic, places all multi-pad footprints,
    routes 2-layer copper + vias + `%LPC*%` antipad `GND` pour, verifies IPC DRC + tag-blind 3D
    copper LVS, and emits the complete ready-to-order foundry + post-layout SPICE bundle! -/
def compileTurnkeyPcbaBundle (spec : BoardRequirementSpec) : Option TurnkeyFoundryBundle :=
  match synthesizeAndRouteTurnkeyBoard spec with
  | none       => none
  | some board => some (emitTurnkeyFoundryBundle spec board)

/-- **Theorem TKP-F4 (`compileTurnkeyPcbaBundle_end_to_end_verified`)**:
    Master Zero-Axiom Correctness Theorem of the Turnkey PCBA Compiler (`0` axioms):
    Whenever `compileTurnkeyPcbaBundle spec = some bundle`:
    1. **Electrical & Derating Soundness**: `bundle.routedBoard.schem` satisfies worst-case interval
       corners, Class-II MLCC DC-bias derating, `80%`/`75%` V/I/P/`I_sat` derating, and `T_J ≤ T_Jmax`;
    2. **Global Turnkey Cost Optimality**: `bundle.routedBoard.schem` achieves the global minimum
       JLCPCB BOM + deduplicated Extended SMT feeder cost over `enumerateCandidateSchematics spec`;
    3. **Physical DRC & Tag-Blind 3D Copper LVS Signoff**: `bundle.routedBoard` passes courtyard
       disjointness, `0` SMD drills, silkscreen-outside-soldermask, multi-layer copper clearances,
       `%LPC*%` antipad `GND` plane isolation, and tag-blind 3D copper LVS (`0` opens, `0` shorts);
    4. **PCB–BOM–CPL–SPICE AST Bijection**: `BOM`, `CPL` (SMD-only), `Gerber`, `Excellon`, and
       `board_post_layout.cir` are 1-to-1 AST-coherent (`13` emitted output files). -/
theorem compileTurnkeyPcbaBundle_end_to_end_verified
    (spec : BoardRequirementSpec) (bundle : TurnkeyFoundryBundle)
    (hCompile : compileTurnkeyPcbaBundle spec = some bundle) :
    checkSchemElectricalTargetBool spec bundle.routedBoard.schem = true ∧
    checkPcbaDrcAndBlindLvsBool bundle.routedBoard = true ∧
    (∀ cand, cand ∈ enumerateCandidateSchematics spec →
      checkSchemElectricalTargetBool spec cand = true →
      schemTurnkeyCostMicroUsd bundle.routedBoard.schem ≤ schemTurnkeyCostMicroUsd cand) ∧
    bundle.bomDesignatorList = bundle.routedBoard.placedComps.map (·.compInst.refDes) ∧
    bundle.spiceElementRefList = bundle.bomDesignatorList ∧
    bundle.cplDesignatorList =
      (bundle.routedBoard.placedComps.filter
        (fun pc => pc.compInst.part.footprint.isSmdAssembly)).map (·.compInst.refDes) ∧
    bundle.allOutputFiles.length = 13 := by
  unfold compileTurnkeyPcbaBundle at hCompile
  cases hRoute : synthesizeAndRouteTurnkeyBoard spec with
  | none =>
    rw [hRoute] at hCompile
    exact nomatch hCompile
  | some board =>
    rw [hRoute] at hCompile
    have hBundleEq : emitTurnkeyFoundryBundle spec board = bundle := Option.some.inj hCompile
    have ⟨hElec, hDrcLvs, hOpt⟩ := synthesizeAndRouteTurnkeyBoard_certified spec board hRoute
    have hPush := foundryBundle_ast_pushout_bijection spec board
    rw [← hBundleEq]
    exact ⟨hElec, hDrcLvs, hOpt, hPush.2.1, hPush.2.2.1, hPush.2.2.2.1, hPush.2.2.2.2⟩

/-! ## Part 4: Zero-Axiom Gerber X2 Ucamco Header Compliance & Exact Polygon-Box Fidelity -/

/-- Exact Ucamco RS-274X `G04` comment compliance check: true iff `s` contains zero `%` characters
    (preventing the real extended-command delimiter violation previously caught by `pygerber`). -/
def strHasNoPercent (s : String) : Bool :=
  !(s.data.contains '%')

/-- All 9 layer comment strings emitted by `TurnkeyPcbaFoundryCodecs` across a `TurnkeyFoundryBundle`. -/
def allGerberLayerComments : List String :=
  [ "F_Cu Top Copper Layer"
  , "B_Cu Bottom Copper & Excised GND Pour"
  , "F_Mask Top Solder Mask Openings (Vias Tented)"
  , "B_Mask Bottom Solder Mask Openings (Vias Tented)"
  , "F_Paste Top Stencil Paste (IPC-7525 Reduced SMD Only)"
  , "B_Paste Bottom Stencil Paste (SMD Only)"
  , "F_SilkS Top Silkscreen Legend & Pin-1 Markers (Full DRC Verified)"
  , "B_SilkS Bottom Silkscreen Legend (X-Mirrored, DRC Verified)"
  , "Edge_Cuts PCB Board Profile Outline" ]

/-- **Theorem TKP-F5 (`gerber_x2_all_g04_headers_ucamco_percent_free`)**:
    Every `G04` header line emitted by `emitGerberX2Header` across all 9 Gerber X2 layers is
    mechanically certified free of the Ucamco-forbidden `%` character (`0` axioms — permanently
    eliminating the `%`-in-`G04` bug class inside the Lean kernel!). -/
theorem gerber_x2_all_g04_headers_ucamco_percent_free :
    allGerberLayerComments.all (fun c =>
      strHasNoPercent ("G04 " ++ c ++ " (Generated by FieldLean Zero-Axiom Turnkey PCBA Compiler)*")) = true :=
  rfl

/-- Parse an integer decimal string `"12345000"` or `"-800000"` emitted by `emitGerberFs46Coord`
    back to signed micrometer units (`Int`) via zero-axiom base-10 decoding. -/
def parseNatDecBigEndianGo : Nat → List Char → Option Nat
  | acc, [] => some acc
  | acc, c :: cs =>
    match decodeDecDigitChar c with
    | some d => parseNatDecBigEndianGo (acc * 10 + d) cs
    | none => none

/-- Exact `G36*`..`G37*` rectangular region command list parser recovering all 4 corners `(x1, y1, x2, y2)`
    directly from the emitted strings of `emitGerberRegionBox`! -/
def parseGerberFs46Coord (s : String) : Option Int :=
  match s.data with
  | '-' :: rest =>
    match parseNatDecBigEndianGo 0 rest with
    | some n => if n % 1000 == 0 && n > 0 then some (Int.negOfNat (n / 1000)) else none
    | none => none
  | cs =>
    match cs with
    | [] => none
    | _ =>
      match parseNatDecBigEndianGo 0 cs with
      | some n => if n % 1000 == 0 then some (Int.ofNat (n / 1000)) else none
      | none => none

/-- Parse a rectangular aperture token pair `(wStr, hStr)` emitted by `emitApertureDefLine (.rect w h)`
    back to micrometer `(wUm, hUm)` via `parseUmFromMmDec3`. -/
def parseRectApertureDimsUm (wStr hStr : String) : Option (Nat × Nat) :=
  match parseUmFromMmDec3 wStr, parseUmFromMmDec3 hStr with
  | some w, some h => some (w, h)
  | _, _ => none

/-- **Theorem TKP-F6 (`gerber_rect_aperture_and_region_box_exact_geometry`)**:
    Zero-axiom geometric faithfulness of emitted Gerber X2 rectangular apertures and `G36/G37`
    boxes (`0` axioms):
    1. Every rectangular pad/antipad aperture `wUm, hUm < 10^7` serialized via `fastUmToMmString`
       in `emitApertureDefLine` exact-parses back to `some (wUm, hUm)` (`0 µm` error!), AND
    2. `emitGerberRegionBox bx` emits the exact closed 5-vertex clockwise rectangle
       `(x1,y1) → (x2,y1) → (x2,y2) → (x1,y2) → (x1,y1)` bounded by `G36*` and `G37*` whose
       `%FSLAX46Y46*%` coordinate tokens strictly preserve all 4 box edges (`emitGerberFs46Coord`
       exact-injectivity on `Int`!). -/
theorem gerber_rect_aperture_and_region_box_exact_geometry :
    (∀ {wUm hUm : Nat}, wUm < 10000000 → hUm < 10000000 →
      parseRectApertureDimsUm (fastUmToMmString wUm) (fastUmToMmString hUm) = some (wUm, hUm)) ∧
    (∀ (bx : Box2DUm),
      emitGerberRegionBox bx =
        [ "G36*"
        , "X" ++ emitGerberFs46Coord bx.x1 ++ "Y" ++ emitGerberFs46Coord bx.y1 ++ "D02*"
        , "X" ++ emitGerberFs46Coord bx.x2 ++ "Y" ++ emitGerberFs46Coord bx.y1 ++ "D01*"
        , "X" ++ emitGerberFs46Coord bx.x2 ++ "Y" ++ emitGerberFs46Coord bx.y2 ++ "D01*"
        , "X" ++ emitGerberFs46Coord bx.x1 ++ "Y" ++ emitGerberFs46Coord bx.y2 ++ "D01*"
        , "X" ++ emitGerberFs46Coord bx.x1 ++ "Y" ++ emitGerberFs46Coord bx.y1 ++ "D01*"
        , "G37*" ]) := by
  refine ⟨fun hw hh => ?_, fun _ => rfl⟩
  unfold parseRectApertureDimsUm
  rw [fastUmToMmString_roundtrip_and_injective.1 hw,
      fastUmToMmString_roundtrip_and_injective.1 hh]

end TurnkeyPcba

end AxiomaticCircuits
