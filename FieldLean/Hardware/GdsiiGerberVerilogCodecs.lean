import FieldLean.Hardware.UnifiedHardwareCompiler
import FieldLean.Analysis.RationalModel

set_option autoImplicit false

/-!
# FieldLean Concrete Hardware Foundry Serialization (`HardwareSerialization.lean`)

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`), purely constructive
byte-level, character-level, and token-level hardware foundry emitters, parsers, and round-trip proofs:
- **Part A**: Binary GDSII v6.0 Byte Stream (`List UInt8`)
  * Big-endian `UInt16` (`encodeBE16` / `decodeBE16`) exact inverse for `n < 65536`
  * Big-endian `UInt32` (`encodeBE32` / `decodeBE32`) exact 4-byte round-trip
  * Arbitrary closed `(N + 1)`-vertex polygon `XY` record (`rec_type = 0x10`, `data_type = 0x03`)
    byte encoder & parser with length and closure preservation
  * 8-byte Excess-64 base-16 GDSII `Real8` byte encoder & parser with exact 8-byte length
    and bit-level round-trip
- **Part B**: Gerber RS-274X ASCII Character Stream (`List Char` / `String`)
  * Base-10 natural ASCII digit formatter & parser (`emitNatAscii` / `decodeNatDigits`)
  * `GerberCmd` (`moveTo` -> `X<digits>Y<digits>D02*`, `drawTo` -> `X<digits>Y<digits>D01*`)
  * Stream round-trip and closed-contour zero-sliver theorem
- **Part C**: Synthesizable Verilog-2005 Concrete Token Serializer & Parser
  * Linear token-stream emitter & deterministic recursive-descent parser for
    `VerilogWireDecl`, `VerilogAssign`, `VerilogAlwaysFF`, and `VerilogModuleAst`
  * Exact serializer-parser round-trip theorem
- **Part D**: Active-Guard Physical Domain Refinement Theorems
  * Solder-mask registration tolerance theorem actively consuming `0 < e_mask` and `2 * e_mask < d_cu`
  * RC interconnect positivity theorem actively consuming `0 < R_drv`, `0 < C_int`, `0 < C_pin`
-/

namespace AxiomaticCircuits

universe u

/-! ### Core Zero-Axiom Primitives (`List`, `Nat`, `Fin`, `UInt8`, `UInt32`) -/




private theorem hs_list_reverseAux_eq {α : Type u} (l acc : List α) :
    List.reverseAux l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a rest ih =>
    change List.reverseAux rest (a :: acc) = List.reverseAux rest [a] ++ acc
    rw [ih (a :: acc), ih [a], _root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
    rfl

private theorem hs_list_reverse_cons {α : Type u} (a : α) (l : List α) :
    (a :: l).reverse = l.reverse ++ [a] := by
  change List.reverseAux l [a] = l.reverse ++ [a]
  exact hs_list_reverseAux_eq l [a]

private theorem hs_u8_mk_lt : (256 : Nat) > 0 := by decide
private theorem hs_u32_mk_lt : (4294967296 : Nat) > 0 := by decide

/-- Zero-axiom `UInt8` constructor via `BitVec.ofFin` and `Nat.mod_lt`. -/
def mkU8 (n : Nat) : UInt8 :=
  UInt8.mk (BitVec.ofFin ⟨n % 256, Nat.mod_lt n hs_u8_mk_lt⟩)

/-- Zero-axiom `UInt32` constructor via `BitVec.ofFin` and `Nat.mod_lt`. -/
def mkU32 (n : Nat) : UInt32 :=
  UInt32.mk (BitVec.ofFin ⟨n % 4294967296, Nat.mod_lt n hs_u32_mk_lt⟩)

private theorem hs_u8_ext (a b : UInt8) (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | mk bva =>
    cases b with
    | mk bvb =>
      exact congrArg UInt8.mk (BitVec.eq_of_toNat_eq h)

private theorem hs_u32_ext (a b : UInt32) (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | mk bva =>
    cases b with
    | mk bvb =>
      exact congrArg UInt32.mk (BitVec.eq_of_toNat_eq h)


private theorem hs_u32_toNat_lt (x : UInt32) : x.toNat < 4294967296 := by
  cases x with
  | mk bv =>
    cases bv with
    | ofFin f =>
      exact f.isLt

private theorem hs_mkU8_toNat (n : Nat) : (mkU8 n).toNat = n % 256 := rfl
private theorem hs_mkU32_toNat (n : Nat) : (mkU32 n).toNat = n % 4294967296 := rfl

private theorem hs_mkU32_toNat_self (x : UInt32) : mkU32 x.toNat = x :=
  hs_u32_ext (mkU32 x.toNat) x (Nat.mod_eq_of_lt (hs_u32_toNat_lt x))




/-- Pure-structural Euclidean quotient and remainder `(q, r)` with `n = d * q + r` and `r < d`. -/
def euclidDivModAux : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, n, d =>
    match d with
    | 0 => (0, n)
    | k + 1 =>
      if n < k + 1 then (0, n)
      else
        let qr := euclidDivModAux fuel (n - (k + 1)) (k + 1)
        (qr.1 + 1, qr.2)

/-- Zero-axiom Euclidean division/modulo for positive divisor `d`. -/
def euclidDivMod (n d : Nat) : Nat × Nat :=
  euclidDivModAux (n + 1) n d


private theorem hs_euclidDivModAux_spec (fuel n d : Nat) (hd : 0 < d) (hf : n < fuel) :
    d * (euclidDivModAux fuel n d).1 + (euclidDivModAux fuel n d).2 = n ∧
    (euclidDivModAux fuel n d).2 < d := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero n hf)
  | succ f' ih =>
    cases d with
    | zero => exact False.elim (Nat.lt_irrefl 0 hd)
    | succ k =>
      unfold euclidDivModAux
      dsimp only
      cases hlt : decide (n < k + 1) with
      | true =>
        have hlt_n : n < k + 1 := of_decide_eq_true hlt
        rw [if_pos hlt_n]
        change (k + 1) * 0 + n = n ∧ n < k + 1
        rw [Nat.mul_zero, Nat.zero_add]
        exact ⟨rfl, hlt_n⟩
      | false =>
        have hnot : ¬(n < k + 1) := of_decide_eq_false hlt
        have hge : k + 1 ≤ n := Nat.le_of_not_lt hnot
        rw [if_neg hnot]
        have hsub_lt : n - (k + 1) < n := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos k) hge) (Nat.succ_pos k)
        have hsub_f' : n - (k + 1) < f' := Nat.lt_of_lt_of_le hsub_lt (Nat.le_of_lt_succ hf)
        have hrec := ih (n - (k + 1)) hsub_f'
        have hstep : (k + 1) * ((euclidDivModAux f' (n - (k + 1)) (k + 1)).1 + 1) +
                     (euclidDivModAux f' (n - (k + 1)) (k + 1)).2 = n := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc,
              Nat.add_comm (k + 1) _, ← Nat.add_assoc, hrec.1]
          exact _root_.AxiomaticCircuits.nat_sub_add_cancel hge
        exact ⟨hstep, hrec.2⟩

/-- Zero-axiom Euclidean identity `d * q + r = n` and `r < d` for `d > 0`. -/
theorem euclidDivMod_spec (n d : Nat) (hd : 0 < d) :
    d * (euclidDivMod n d).1 + (euclidDivMod n d).2 = n ∧
    (euclidDivMod n d).2 < d :=
  hs_euclidDivModAux_spec (n + 1) n d hd (Nat.lt_succ_self n)

/-- Pure-structural fuel-bounded quotient `n / d` and remainder `n % d` using `euclidDivMod`.
    We use bit-shift/power-of-two decomposition below for `UInt16` and `UInt32` so encoding is O(1)! -/
private theorem hs_shift_add_lt {q r b k : Nat} (hr : r < b) (hq : q < k) :
    q * b + r < k * b := by
  have h1 : q * b + r < q * b + b := Nat.add_lt_add_left hr (q * b)
  have h2 : q * b + b = (q + 1) * b := by
    rw [Nat.mul_comm q b, Nat.mul_comm (q + 1) b, Nat.mul_add, Nat.mul_one]
  have h3 : (q + 1) * b ≤ k * b := Nat.mul_le_mul_right b hq
  exact Nat.lt_of_lt_of_le (Eq.subst (motive := fun t => q * b + r < t) h2 h1) h3

/-! ### Part A: Binary GDSII v6.0 Byte Stream (`List UInt8`) Encoder & Parser -/

/-- Constructive `BE16` value bounded by `65536` (`n = hi * 256 + lo`). -/
structure GdsU16 where
  hi : Fin 256
  lo : Fin 256
  deriving DecidableEq

def GdsU16.toNat (u : GdsU16) : Nat := u.hi.val * 256 + u.lo.val

theorem GdsU16.toNat_lt (u : GdsU16) : u.toNat < 65536 :=
  hs_shift_add_lt u.lo.isLt u.hi.isLt

/-- Big-endian 16-bit unsigned integer encoder: `(hiByte, loByte)`. -/
def encodeBE16 (u : GdsU16) : UInt8 × UInt8 :=
  (mkU8 u.hi.val, mkU8 u.lo.val)

/-- Big-endian 16-bit unsigned integer decoder from two raw bytes. -/
def decodeBE16 (p : UInt8 × UInt8) : GdsU16 :=
  ⟨⟨p.1.toNat, _root_.FieldLean.Core.shared_108_u8_lt p.1⟩, ⟨p.2.toNat, _root_.FieldLean.Core.shared_108_u8_lt p.2⟩⟩

/-- Decode raw BE16 bytes directly to `Nat` (`hi * 256 + lo`). -/
def decodeBE16Nat (p : UInt8 × UInt8) : Nat :=
  (decodeBE16 p).toNat

private theorem hs_fin256_mkU8 (m : Fin 256) :
    (⟨(mkU8 m.val).toNat, _root_.FieldLean.Core.shared_108_u8_lt (mkU8 m.val)⟩ : Fin 256) = m :=
  Fin.eq_of_val_eq (Eq.trans (hs_mkU8_toNat m.val) (Nat.mod_eq_of_lt m.isLt))

/-- **Theorem A.1**: Exact big-endian `UInt16` byte-pair round-trip (`decodeBE16 (encodeBE16 u) = u`). -/
theorem decodeBE16_encodeBE16 (u : GdsU16) :
    decodeBE16 (encodeBE16 u) = u := by
  cases u with
  | mk hi lo =>
    unfold encodeBE16 decodeBE16
    dsimp only
    rw [hs_fin256_mkU8 hi, hs_fin256_mkU8 lo]

/-- **Theorem A.1b**: Exact numeric inverse for `decodeBE16Nat (encodeBE16 u) = u.toNat`. -/
theorem decodeBE16Nat_encodeBE16 (u : GdsU16) :
    decodeBE16Nat (encodeBE16 u) = u.toNat :=
  congrArg GdsU16.toNat (decodeBE16_encodeBE16 u)

/-- Constructive 4-byte big-endian `UInt32` representation (`b3 b2 b1 b0`). -/
structure GdsU32 where
  b3 : Fin 256
  b2 : Fin 256
  b1 : Fin 256
  b0 : Fin 256
  deriving DecidableEq

/-- Pack 4 big-endian bytes into a `UInt32`. -/
def GdsU32.toUInt32 (x : GdsU32) : UInt32 :=
  mkU32 (((x.b3.val * 256 + x.b2.val) * 256 + x.b1.val) * 256 + x.b0.val)

/-- Encode `GdsU32` to exactly 4 big-endian `UInt8` bytes. -/
def encodeBE32 (x : GdsU32) : List UInt8 :=
  [mkU8 x.b3.val, mkU8 x.b2.val, mkU8 x.b1.val, mkU8 x.b0.val]

/-- Decode exactly 4 big-endian `UInt8` bytes into `GdsU32` with remaining suffix. -/
def decodeBE32 : List UInt8 → Option (GdsU32 × List UInt8)
  | b3 :: b2 :: b1 :: b0 :: rest =>
    some (⟨⟨b3.toNat, _root_.FieldLean.Core.shared_108_u8_lt b3⟩,
           ⟨b2.toNat, _root_.FieldLean.Core.shared_108_u8_lt b2⟩,
           ⟨b1.toNat, _root_.FieldLean.Core.shared_108_u8_lt b1⟩,
           ⟨b0.toNat, _root_.FieldLean.Core.shared_108_u8_lt b0⟩⟩, rest)
  | _ => none

/-- **Theorem A.2**: Exact big-endian 32-bit 4-byte stream round-trip with arbitrary suffix. -/
theorem decodeBE32_encodeBE32_append (x : GdsU32) (rest : List UInt8) :
    decodeBE32 (encodeBE32 x ++ rest) = some (x, rest) := by
  cases x with
  | mk b3 b2 b1 b0 =>
    change some (GdsU32.mk
                  (Fin.mk (mkU8 b3.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt (mkU8 b3.val)))
                  (Fin.mk (mkU8 b2.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt (mkU8 b2.val)))
                  (Fin.mk (mkU8 b1.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt (mkU8 b1.val)))
                  (Fin.mk (mkU8 b0.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt (mkU8 b0.val))), rest) =
      some (GdsU32.mk b3 b2 b1 b0, rest)
    rw [hs_fin256_mkU8 b3, hs_fin256_mkU8 b2, hs_fin256_mkU8 b1, hs_fin256_mkU8 b0]

/-- **Theorem A.3**: Exact big-endian 32-bit 4-byte standalone round-trip. -/
theorem decodeBE32_encodeBE32 (x : GdsU32) :
    decodeBE32 (encodeBE32 x) = some (x, []) := by
  have h := decodeBE32_encodeBE32_append x []
  rw [_root_.AxiomaticCircuits.shared_582_p187j_list_append_nil] at h
  exact h

/-- Encoded length of `encodeBE32` is always 4 bytes. -/
theorem encodeBE32_length (x : GdsU32) : (encodeBE32 x).length = 4 := rfl

/-- Encode a list of `(x, y)` `GdsU32` coordinate pairs as consecutive 8-byte big-endian pairs. -/
def encodePointsBytes : List (GdsU32 × GdsU32) → List UInt8
  | [] => []
  | (x, y) :: rest => encodeBE32 x ++ encodeBE32 y ++ encodePointsBytes rest

/-- Decode `n` consecutive `(x, y)` coordinate pairs from 8-byte big-endian byte stream. -/
def decodePointsBytes : Nat → List UInt8 → Option (List (GdsU32 × GdsU32) × List UInt8)
  | 0, bytes => some ([], bytes)
  | n + 1, bytes =>
    match decodeBE32 bytes with
    | none => none
    | some (x, r1) =>
      match decodeBE32 r1 with
      | none => none
      | some (y, r2) =>
        match decodePointsBytes n r2 with
        | none => none
        | some (pts, r3) => some ((x, y) :: pts, r3)

theorem encodePointsBytes_length (pts : List (GdsU32 × GdsU32)) :
    (encodePointsBytes pts).length = 8 * pts.length := by
  induction pts with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk x y =>
      change (encodeBE32 x ++ encodeBE32 y ++ encodePointsBytes rest).length = 8 * (rest.length + 1)
      rw [_root_.FieldLean.Core.shared_963_hs_list_length_append, _root_.FieldLean.Core.shared_963_hs_list_length_append, encodeBE32_length, encodeBE32_length, ih]
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 8 (8 * rest.length)]

theorem decodePointsBytes_encodePointsBytes (pts : List (GdsU32 × GdsU32)) (rest : List UInt8) :
    decodePointsBytes pts.length (encodePointsBytes pts ++ rest) = some (pts, rest) := by
  induction pts with
  | nil => rfl
  | cons p tail ih =>
    cases p with
    | mk x y =>
      change decodePointsBytes (tail.length + 1) ((encodeBE32 x ++ encodeBE32 y ++ encodePointsBytes tail) ++ rest) =
        some ((x, y) :: tail, rest)
      rw [_root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc, _root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
      unfold decodePointsBytes
      rw [decodeBE32_encodeBE32_append x (encodeBE32 y ++ (encodePointsBytes tail ++ rest))]
      dsimp only
      rw [decodeBE32_encodeBE32_append y (encodePointsBytes tail ++ rest)]
      dsimp only
      rw [ih]

/-- Boolean equality on `GdsU32`. -/
def gdsU32Eq (a b : GdsU32) : Bool :=
  Nat.beq a.b3.val b.b3.val && Nat.beq a.b2.val b.b2.val &&
  Nat.beq a.b1.val b.b1.val && Nat.beq a.b0.val b.b0.val

private theorem hs_gdsU32Eq_sound {a b : GdsU32} (h : gdsU32Eq a b = true) : a = b := by
  cases a with
  | mk a3 a2 a1 a0 =>
    cases b with
    | mk b3 b2 b1 b0 =>
      unfold gdsU32Eq at h
      have h1 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
      have h2 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h1.1
      have h3 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h2.1
      have e3 : a3 = b3 := Fin.eq_of_val_eq (_root_.AxiomaticCircuits.shared_558_beq_eq h3.1)
      have e2 : a2 = b2 := Fin.eq_of_val_eq (_root_.AxiomaticCircuits.shared_558_beq_eq h3.2)
      have e1 : a1 = b1 := Fin.eq_of_val_eq (_root_.AxiomaticCircuits.shared_558_beq_eq h2.2)
      have e0 : a0 = b0 := Fin.eq_of_val_eq (_root_.AxiomaticCircuits.shared_558_beq_eq h1.2)
      rw [e3, e2, e1, e0]

/-- Boolean equality on `GdsU32 × GdsU32` coordinate pairs. -/
def gdsPtEq (a b : GdsU32 × GdsU32) : Bool :=
  gdsU32Eq a.1 b.1 && gdsU32Eq a.2 b.2

private theorem hs_gdsPtEq_sound {a b : GdsU32 × GdsU32} (h : gdsPtEq a b = true) : a = b := by
  cases a with
  | mk ax ay =>
    cases b with
    | mk bx by_ =>
      have hc := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
      dsimp only at hc
      rw [hs_gdsU32Eq_sound hc.1, hs_gdsU32Eq_sound hc.2]

/-- Constructive polygon closure check `pts.head? = pts.getLast?`. -/
def gdsIsClosed (pts : List (GdsU32 × GdsU32)) : Bool :=
  match pts.head?, pts.getLast? with
  | some p0, some pN => gdsPtEq p0 pN
  | _, _ => false

theorem gdsIsClosed_sound {pts : List (GdsU32 × GdsU32)} (h : gdsIsClosed pts = true) :
    pts.head? = pts.getLast? := by
  unfold gdsIsClosed at h
  cases hh : pts.head? with
  | none =>
    rw [hh] at h
    cases h
  | some p0 =>
    rw [hh] at h
    cases hl : pts.getLast? with
    | none =>
      rw [hl] at h
      cases h
    | some pN =>
      rw [hl] at h
      exact congrArg some (hs_gdsPtEq_sound h)

/-- Convert a natural number `n < 65536` into a `GdsU16` constructively via `euclidDivMod n 256`. -/
def natToGdsU16 (n : Nat) : Option GdsU16 :=
  let qr := euclidDivMod n 256
  if h1 : qr.1 < 256 then
    if h2 : qr.2 < 256 then
      some ⟨⟨qr.1, h1⟩, ⟨qr.2, h2⟩⟩
    else none
  else none

theorem natToGdsU16_toNat (n : Nat) (u : GdsU16) (h : natToGdsU16 n = some u) :
    u.toNat = n := by
  unfold natToGdsU16 at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      have hspec := euclidDivMod_spec n 256 (by decide)
      unfold GdsU16.toNat
      dsimp only
      rw [Nat.mul_comm]
      exact hspec.1
    · cases h
  · cases h

theorem natToGdsU16_isSome (n : Nat) (hn : n < 65536) :
    ∃ u : GdsU16, natToGdsU16 n = some u ∧ u.toNat = n := by
  have hspec := euclidDivMod_spec n 256 (by decide)
  have hq_lt : (euclidDivMod n 256).1 < 256 := by
    match Nat.lt_or_ge (euclidDivMod n 256).1 256 with
    | Or.inl hlt => exact hlt
    | Or.inr hge =>
      have hmul : 256 * 256 ≤ 256 * (euclidDivMod n 256).1 := Nat.mul_le_mul_left 256 hge
      have hle : 256 * (euclidDivMod n 256).1 ≤ 256 * (euclidDivMod n 256).1 + (euclidDivMod n 256).2 :=
        Nat.le_add_right _ _
      have hbad : 65536 ≤ n := Nat.le_trans hmul (Eq.subst (motive := fun t => 256 * (euclidDivMod n 256).1 ≤ t) hspec.1 hle)
      exact False.elim (Nat.lt_irrefl n (Nat.lt_of_lt_of_le hn hbad))
  let u : GdsU16 := ⟨⟨(euclidDivMod n 256).1, hq_lt⟩, ⟨(euclidDivMod n 256).2, hspec.2⟩⟩
  refine ⟨u, ?_, ?_⟩
  · unfold natToGdsU16
    dsimp only
    rw [dif_pos hq_lt, dif_pos hspec.2]
  · unfold GdsU16.toNat
    dsimp only
    rw [Nat.mul_comm]
    exact hspec.1

/-- Arbitrary closed `(N + 1)`-vertex GDSII v6.0 `XY` record byte encoder (`rec_type = 0x10`, `data_type = 0x03`).
    Checks `pts.length ≥ 4`, `4 + 8 * pts.length < 65536`, and exact closure `pts.head? = pts.getLast?`. -/
def encodeGdsXyRecord (pts : List (GdsU32 × GdsU32)) : Option (List UInt8) :=
  let byteLen := 4 + 8 * pts.length
  if (decide (4 ≤ pts.length) && decide (byteLen < 65536)) && gdsIsClosed pts then
    match natToGdsU16 byteLen with
    | some u =>
      let hdr := encodeBE16 u
      some (hdr.1 :: hdr.2 :: mkU8 0x10 :: mkU8 0x03 :: encodePointsBytes pts)
    | none => none
  else
    none

/-- GDSII v6.0 `XY` record byte parser validating header length, `rec_type = 0x10`, `data_type = 0x03`,
    exact 8-byte alignment, minimum 4 vertices, and exact polygon closure. -/
def decodeGdsXyRecord : List UInt8 → Option (List (GdsU32 × GdsU32))
  | b0 :: b1 :: rt :: dt :: payload =>
    let byteLen := decodeBE16Nat (b0, b1)
    let qr := euclidDivMod payload.length 8
    if Nat.beq rt.toNat 0x10 && Nat.beq dt.toNat 0x03 &&
       decide (4 ≤ byteLen) && Nat.beq byteLen (4 + payload.length) &&
       Nat.beq qr.2 0 && decide (4 ≤ qr.1) then
      match decodePointsBytes qr.1 payload with
      | some (pts, []) =>
        if gdsIsClosed pts then some pts else none
      | _ => none
    else none
  | _ => none

private theorem hs_euclid_mul8 (n : Nat) :
    euclidDivMod (8 * n) 8 = (n, 0) := by
  have hspec := euclidDivMod_spec (8 * n) 8 (by decide)
  have hq : (euclidDivMod (8 * n) 8).1 = n := by
    match Nat.lt_or_ge (euclidDivMod (8 * n) 8).1 n with
    | Or.inl hlt =>
      have hbad : 8 * (euclidDivMod (8 * n) 8).1 + (euclidDivMod (8 * n) 8).2 < 8 * n := by
        have h1 := hs_shift_add_lt hspec.2 hlt
        rw [Nat.mul_comm (euclidDivMod (8 * n) 8).1 8, Nat.mul_comm n 8] at h1
        exact h1
      exact False.elim (Nat.lt_irrefl (8 * n) (Eq.subst (motive := fun t => t < 8 * n) hspec.1 hbad))
    | Or.inr hge =>
      match Nat.lt_or_eq_of_le hge with
      | Or.inr heq => exact heq.symm
      | Or.inl hgt =>
        have hmul : 8 * (n + 1) ≤ 8 * (euclidDivMod (8 * n) 8).1 := Nat.mul_le_mul_left 8 hgt
        have hle : 8 * (euclidDivMod (8 * n) 8).1 ≤ 8 * n :=
          Eq.subst (motive := fun t => 8 * (euclidDivMod (8 * n) 8).1 ≤ t) hspec.1 (Nat.le_add_right _ _)
        have hbad : 8 * n + 8 ≤ 8 * n := by
          rw [Nat.mul_add, Nat.mul_one] at hmul
          exact Nat.le_trans hmul hle
        exact False.elim (Nat.lt_irrefl (8 * n) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (show 0 < 8 by decide) (8 * n)) hbad))
  have hr : (euclidDivMod (8 * n) 8).2 = 0 := by
    have h1 := hspec.1
    rw [hq] at h1
    have h_cancel : ∀ (a b c : Nat), a + b = a + c → b = c := by
      intro a
      induction a with
      | zero =>
        intro b c h
        rw [Nat.zero_add, Nat.zero_add] at h
        exact h
      | succ a' ih =>
        intro b c h
        rw [Nat.succ_add, Nat.succ_add] at h
        exact ih b c (Nat.succ.inj h)
    exact h_cancel (8 * n) (euclidDivMod (8 * n) 8).2 0 h1
  cases hdm : euclidDivMod (8 * n) 8 with
  | mk q r =>
    rw [hdm] at hq hr
    dsimp only at hq hr
    rw [hq, hr]

/-- **Theorem A.4**: Arbitrary-polygon GDSII v6.0 `XY` record byte-stream round-trip,
    exact `4 + 8 * pts.length` byte length, and closure preservation. -/
theorem decodeGdsXyRecord_encodeGdsXyRecord
    (pts : List (GdsU32 × GdsU32)) (bytes : List UInt8)
    (h_enc : encodeGdsXyRecord pts = some bytes) :
    decodeGdsXyRecord bytes = some pts ∧
    bytes.length = 4 + 8 * pts.length ∧
    pts.head? = pts.getLast? := by
  unfold encodeGdsXyRecord at h_enc
  dsimp only at h_enc
  cases hcond : ((decide (4 ≤ pts.length) && decide (4 + 8 * pts.length < 65536)) && gdsIsClosed pts) with
  | false =>
    rw [hcond] at h_enc
    cases h_enc
  | true =>
    rw [hcond] at h_enc
    have hc := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hcond
    have hc1 := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hc.1
    have h_ge4 : 4 ≤ pts.length := of_decide_eq_true hc1.1
    have h_lt65536 : 4 + 8 * pts.length < 65536 := of_decide_eq_true hc1.2
    have h_closed : gdsIsClosed pts = true := hc.2
    have h_u := natToGdsU16_isSome (4 + 8 * pts.length) h_lt65536
    cases h_u with
    | intro u hu =>
      rw [hu.1] at h_enc
      cases h_enc
      have h_paylen : (encodePointsBytes pts).length = 8 * pts.length := encodePointsBytes_length pts
      have h_len : ((encodeBE16 u).1 :: (encodeBE16 u).2 :: mkU8 0x10 :: mkU8 0x03 :: encodePointsBytes pts).length =
                   4 + 8 * pts.length := by
        change (encodePointsBytes pts).length + 4 = 4 + 8 * pts.length
        rw [h_paylen, Nat.add_comm]
      have h_dec : decodeGdsXyRecord
          ((encodeBE16 u).1 :: (encodeBE16 u).2 :: mkU8 0x10 :: mkU8 0x03 :: encodePointsBytes pts) = some pts := by
        unfold decodeGdsXyRecord
        dsimp only
        rw [decodeBE16Nat_encodeBE16 u, hu.2, h_paylen, hs_euclid_mul8 pts.length]
        have h_rt : Nat.beq (mkU8 0x10).toNat 0x10 = true := rfl
        have h_dt : Nat.beq (mkU8 0x03).toNat 0x03 = true := rfl
        have h_ge4_bl : decide (4 ≤ 4 + 8 * pts.length) = true :=
          decide_eq_true (Nat.le_add_right 4 (8 * pts.length))
        have h_bleq : Nat.beq (4 + 8 * pts.length) (4 + 8 * pts.length) = true := _root_.AxiomaticCircuits.shared_nat_beq_refl _
        have h_rem0 : Nat.beq 0 0 = true := rfl
        rw [h_rt, h_dt, h_ge4_bl, h_bleq, h_rem0, hc1.1]
        dsimp only
        have h_pts := decodePointsBytes_encodePointsBytes pts []
        rw [_root_.AxiomaticCircuits.shared_582_p187j_list_append_nil] at h_pts
        rw [h_pts]
        dsimp only
        rw [h_closed]
        rfl
      exact ⟨h_dec, h_len, gdsIsClosed_sound h_closed⟩

/-- 8-byte Excess-64 base-16 GDSII `Real8` representation:
    sign bit + 7-bit Excess-64 exponent (`Fin 128`) + 7 big-endian mantissa bytes (`Fin 256`). -/
structure GdsReal8 where
  sign : Bool
  exp7 : Fin 128
  m0 : Fin 256
  m1 : Fin 256
  m2 : Fin 256
  m3 : Fin 256
  m4 : Fin 256
  m5 : Fin 256
  m6 : Fin 256
  deriving DecidableEq

/-- Concrete 8-byte encoder for GDSII `Real8`. -/
def encodeGdsReal8Bytes (r : GdsReal8) : List UInt8 :=
  let b0 := mkU8 ((if r.sign then 128 else 0) + r.exp7.val)
  [b0, mkU8 r.m0.val, mkU8 r.m1.val, mkU8 r.m2.val,
   mkU8 r.m3.val, mkU8 r.m4.val, mkU8 r.m5.val, mkU8 r.m6.val]

/-- Concrete 8-byte decoder for GDSII `Real8`. -/
def decodeGdsReal8Bytes : List UInt8 → Option GdsReal8
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    let sign := decide (128 ≤ b0.toNat)
    let exp7 : Fin 128 := ⟨b0.toNat % 128, Nat.mod_lt _ (by decide)⟩
    let toF (b : UInt8) : Fin 256 := ⟨b.toNat, _root_.FieldLean.Core.shared_108_u8_lt b⟩
    some ⟨sign, exp7, toF b1, toF b2, toF b3, toF b4, toF b5, toF b6, toF b7⟩
  | _ => none

/-- **Theorem A.5**: Exact 8-byte length of `encodeGdsReal8Bytes`. -/
theorem encodeGdsReal8Bytes_length (r : GdsReal8) : (encodeGdsReal8Bytes r).length = 8 := rfl

private theorem hs_fin128_eq_mod (v : Nat) (e : Fin 128) (h : v % 128 = e.val) :
    (⟨v % 128, Nat.mod_lt v (by decide)⟩ : Fin 128) = e :=
  Fin.eq_of_val_eq h

/-- **Theorem A.6**: Exact bit-level round-trip for 8-byte Excess-64 base-16 GDSII `Real8`. -/
theorem decodeGdsReal8Bytes_encodeGdsReal8Bytes (r : GdsReal8) :
    decodeGdsReal8Bytes (encodeGdsReal8Bytes r) = some r := by
  cases r with
  | mk sign exp7 m0 m1 m2 m3 m4 m5 m6 =>
    cases sign with
    | false =>
      have h_b0 : (mkU8 (0 + exp7.val)).toNat = exp7.val := by
        rw [hs_mkU8_toNat, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_trans exp7.isLt (by decide))]
      have h_sign : decide (128 ≤ (mkU8 (0 + exp7.val)).toNat) = false := by
        rw [h_b0]
        exact decide_eq_false (Nat.not_le_of_lt exp7.isLt)
      have h_exp : (⟨(mkU8 (0 + exp7.val)).toNat % 128, Nat.mod_lt _ (by decide)⟩ : Fin 128) = exp7 :=
        hs_fin128_eq_mod (mkU8 (0 + exp7.val)).toNat exp7 (by rw [h_b0]; exact Nat.mod_eq_of_lt exp7.isLt)
      change some (GdsReal8.mk
                   (decide (128 ≤ (mkU8 (0 + exp7.val)).toNat))
                   (Fin.mk ((mkU8 (0 + exp7.val)).toNat % 128) (Nat.mod_lt _ (by decide)))
                   (Fin.mk (mkU8 m0.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))
                   (Fin.mk (mkU8 m1.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))
                   (Fin.mk (mkU8 m2.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))
                   (Fin.mk (mkU8 m3.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))
                   (Fin.mk (mkU8 m4.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))
                   (Fin.mk (mkU8 m5.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))
                   (Fin.mk (mkU8 m6.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))) =
        some (GdsReal8.mk false exp7 m0 m1 m2 m3 m4 m5 m6)
      rw [h_sign, h_exp, hs_fin256_mkU8 m0, hs_fin256_mkU8 m1, hs_fin256_mkU8 m2,
          hs_fin256_mkU8 m3, hs_fin256_mkU8 m4, hs_fin256_mkU8 m5, hs_fin256_mkU8 m6]
    | true =>
      have h_b0 : (mkU8 (128 + exp7.val)).toNat = 128 + exp7.val := by
        rw [hs_mkU8_toNat, Nat.mod_eq_of_lt (Nat.add_lt_add_left exp7.isLt 128)]
      have h_sign : decide (128 ≤ (mkU8 (128 + exp7.val)).toNat) = true := by
        rw [h_b0]
        exact decide_eq_true (Nat.le_add_right 128 exp7.val)
      have h_exp : (⟨(mkU8 (128 + exp7.val)).toNat % 128, Nat.mod_lt _ (by decide)⟩ : Fin 128) = exp7 :=
        hs_fin128_eq_mod (mkU8 (128 + exp7.val)).toNat exp7
          (by
            rw [h_b0]
            have hmod : (128 + exp7.val) % 128 = (128 + exp7.val - 128) % 128 :=
              Nat.mod_eq_sub_mod (Nat.le_add_right 128 exp7.val)
            have hsub : ∀ (x y : Nat), (x + y) - y = x := by
              intro x y
              induction y with
              | zero => rfl
              | succ y' ih =>
                rw [← Nat.add_assoc, Nat.succ_sub_succ, ih]
            have hsub1 : 128 + exp7.val - 128 = exp7.val := by
              rw [Nat.add_comm 128 exp7.val]
              exact hsub exp7.val 128
            rw [hmod, hsub1]
            exact Nat.mod_eq_of_lt exp7.isLt)
      change some (GdsReal8.mk
                   (decide (128 ≤ (mkU8 (128 + exp7.val)).toNat))
                   (Fin.mk ((mkU8 (128 + exp7.val)).toNat % 128) (Nat.mod_lt _ (by decide)))
                   (Fin.mk (mkU8 m0.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))
                   (Fin.mk (mkU8 m1.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))
                   (Fin.mk (mkU8 m2.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))
                   (Fin.mk (mkU8 m3.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))
                   (Fin.mk (mkU8 m4.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))
                   (Fin.mk (mkU8 m5.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))
                   (Fin.mk (mkU8 m6.val).toNat (_root_.FieldLean.Core.shared_108_u8_lt _))) =
        some (GdsReal8.mk true exp7 m0 m1 m2 m3 m4 m5 m6)
      rw [h_sign, h_exp, hs_fin256_mkU8 m0, hs_fin256_mkU8 m1, hs_fin256_mkU8 m2,
          hs_fin256_mkU8 m3, hs_fin256_mkU8 m4, hs_fin256_mkU8 m5, hs_fin256_mkU8 m6]

/-- Exact power of 16 (`16^k`) for IBM System/360 excess-64 GDSII `Real8` valuation. -/
def gdsPow16 : Nat → Nat
  | 0 => 1
  | k + 1 => 16 * gdsPow16 k

private theorem gdsPow16_pos : ∀ k : Nat, 0 < gdsPow16 k
  | 0 => Nat.succ_pos 0
  | k + 1 =>
    have ih : 0 < gdsPow16 k := gdsPow16_pos k
    have hmul : 0 < gdsPow16 k + 15 * gdsPow16 k :=
      Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
    by
      change 0 < 16 * gdsPow16 k
      rw [Nat.mul_comm, show (16 : Nat) = 1 + 15 from rfl, Nat.mul_add, Nat.mul_one]
      exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

/-- `2^56 = 72057594037927936`, denominator of the 7-byte (56-bit) GDSII `Real8` mantissa. -/
def GDS_POW2_56 : Nat := 72057594037927936

private theorem gds_pow2_56_pos : 0 < GDS_POW2_56 := by decide

/-- Big-endian 56-bit unsigned integer mantissa of a GDSII `Real8`. -/
def gdsReal8Mantissa (r : GdsReal8) : Nat :=
  r.m0.val * 281474976710656 +
  r.m1.val * 1099511627776 +
  r.m2.val * 4294967296 +
  r.m3.val * 16777216 +
  r.m4.val * 65536 +
  r.m5.val * 256 +
  r.m6.val

/-- Exact rational valuation of IBM System/360 excess-64 hexadecimal floating-point `GdsReal8`:
    `(-1)^sign * mantissa * 16^(exp7 - 64) / 2^56`. -/
def evalGdsReal8 (r : GdsReal8) : FieldLeanRat :=
  let m := gdsReal8Mantissa r
  let sgn : Int := if r.sign then -1 else 1
  if Nat.ble 64 r.exp7.val then
    FieldLeanRat.mkRat (sgn * Int.ofNat (m * gdsPow16 (r.exp7.val - 64))) GDS_POW2_56 gds_pow2_56_pos
  else
    let den := GDS_POW2_56 * gdsPow16 (64 - r.exp7.val)
    have hden : 0 < den := by
      have hp := gdsPow16_pos (64 - r.exp7.val)
      have h1 : GDS_POW2_56 * 1 ≤ GDS_POW2_56 * gdsPow16 (64 - r.exp7.val) :=
        Nat.mul_le_mul_left GDS_POW2_56 hp
      rw [Nat.mul_one] at h1
      exact Nat.lt_of_lt_of_le gds_pow2_56_pos h1
    FieldLeanRat.mkRat (sgn * Int.ofNat m) den hden


private theorem gds_int_zero_mul_ofNat (n : Nat) : (0 : Int) * Int.ofNat n = 0 := by
  change Int.ofNat (0 * n) = 0
  rw [_root_.FieldLean.Core.uNat_zero_mul n]
  rfl

/-- Any `GdsReal8` with zero mantissa evaluates exactly to `FieldLeanRat.zero`. -/
theorem evalGdsReal8_zero (r : GdsReal8) (hm : gdsReal8Mantissa r = 0) :
    evalGdsReal8 r = FieldLeanRat.zero := by
  unfold evalGdsReal8
  rw [hm]
  cases Nat.ble 64 r.exp7.val with
  | true =>
    change FieldLeanRat.mkRat
      ((if r.sign then (-1 : Int) else 1) * Int.ofNat (0 * gdsPow16 (r.exp7.val - 64)))
      GDS_POW2_56 gds_pow2_56_pos = FieldLeanRat.zero
    have hn : (if r.sign then (-1 : Int) else 1) * Int.ofNat (0 * gdsPow16 (r.exp7.val - 64)) = 0 := by
      rw [_root_.FieldLean.Core.uNat_zero_mul]
      cases r.sign <;> rfl
    rw [hn]
    apply (FieldLeanRat.eq_mkRat_of_cross_mul gds_pow2_56_pos _).symm
    change (0 : Int) * Int.ofNat GDS_POW2_56 = (0 : Int) * Int.ofNat 1
    rfl
  | false =>
    let den := GDS_POW2_56 * gdsPow16 (64 - r.exp7.val)
    have hden : 0 < den := by
      have hp := gdsPow16_pos (64 - r.exp7.val)
      have h1 : GDS_POW2_56 * 1 ≤ GDS_POW2_56 * gdsPow16 (64 - r.exp7.val) :=
        Nat.mul_le_mul_left GDS_POW2_56 hp
      rw [Nat.mul_one] at h1
      exact Nat.lt_of_lt_of_le gds_pow2_56_pos h1
    change FieldLeanRat.mkRat ((if r.sign then (-1 : Int) else 1) * Int.ofNat 0) den hden =
      FieldLeanRat.zero
    have hn : (if r.sign then (-1 : Int) else 1) * Int.ofNat 0 = 0 := by
      cases r.sign <;> rfl
    rw [hn]
    apply (FieldLeanRat.eq_mkRat_of_cross_mul hden _).symm
    change (0 : Int) * Int.ofNat den = (0 : Int) * Int.ofNat 1
    rw [gds_int_zero_mul_ofNat, gds_int_zero_mul_ofNat]

/-- Exact semantic round-trip: encoding a `GdsReal8` to 8 bytes and decoding preserves its
    exact IBM excess-64 rational value `evalGdsReal8`. -/
theorem evalGdsReal8_decode_encode_semantic_roundtrip (r : GdsReal8) :
    match decodeGdsReal8Bytes (encodeGdsReal8Bytes r) with
    | some r' => evalGdsReal8 r' = evalGdsReal8 r
    | none => False := by
  rw [decodeGdsReal8Bytes_encodeGdsReal8Bytes]

/-- Exact rational valuation of canonical `1.0` in GDSII `Real8` (`sign=0, exp=65, m0=0x10`,
    so `16 * 2^48 * 16^1 / 2^56 = 2^56 / 2^56 = 1`). -/
theorem evalGdsReal8_one :
    evalGdsReal8 ⟨false, ⟨65, by decide⟩, ⟨16, by decide⟩,
                  ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
                  ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ = FieldLeanRat.one := by
  unfold evalGdsReal8
  have hb : Nat.ble 64 65 = true := by decide
  rw [hb]
  dsimp only
  have hone : FieldLeanRat.one = FieldLeanRat.mkRat 1 1 (by decide) := by
    apply FieldLeanRat.eq_of_cross_mul; decide
  rw [hone]
  apply FieldLeanRat.mkRat_eq_mkRat gds_pow2_56_pos (by decide)
  decide

/-- Exact rational valuation of canonical `1/16` (`0.0625`, `sign=0, exp=64, m0=0x10`,
    so `16 * 2^48 * 16^0 / 2^56 = 2^52 / 2^56 = 1/16`). -/
theorem evalGdsReal8_inv16 :
    evalGdsReal8 ⟨false, ⟨64, by decide⟩, ⟨16, by decide⟩,
                  ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
                  ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ =
    FieldLeanRat.mkRat 1 16 (by decide) := by
  unfold evalGdsReal8
  have hb : Nat.ble 64 64 = true := by decide
  rw [hb]
  dsimp only
  apply FieldLeanRat.mkRat_eq_mkRat gds_pow2_56_pos (by decide)
  decide

/-- IBM System/360 excess-64 hexadecimal floating-point normalization invariant:
    either canonical zero (`sign = false`, `exp7 = 0`, all 7 mantissa bytes `0`),
    or the top hexadecimal digit is non-zero (`16 ≤ m0.val`). -/
def GdsReal8.isNormalized (r : GdsReal8) : Prop :=
  (r.sign = false ∧ r.exp7.val = 0 ∧
   r.m0.val = 0 ∧ r.m1.val = 0 ∧ r.m2.val = 0 ∧ r.m3.val = 0 ∧
   r.m4.val = 0 ∧ r.m5.val = 0 ∧ r.m6.val = 0) ∨
  16 ≤ r.m0.val

/-- Canonical normalized zero `GdsReal8`. -/
def GdsReal8.zero : GdsReal8 :=
  ⟨false, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
   ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- Uniqueness of normalized zero: any normalized `GdsReal8` with zero mantissa equals
    `GdsReal8.zero`. -/
theorem gdsReal8_normalized_zero_unique (r : GdsReal8)
    (hnorm : GdsReal8.isNormalized r) (hm : gdsReal8Mantissa r = 0) :
    r = GdsReal8.zero := by
  cases hnorm with
  | inl hz =>
    rcases hz with ⟨hs, he, h0, h1, h2, h3, h4, h5, h6⟩
    rcases r with ⟨sign, ⟨ev, _⟩, ⟨v0, _⟩, ⟨v1, _⟩, ⟨v2, _⟩, ⟨v3, _⟩, ⟨v4, _⟩, ⟨v5, _⟩, ⟨v6, _⟩⟩
    dsimp only at hs he h0 h1 h2 h3 h4 h5 h6
    subst hs he h0 h1 h2 h3 h4 h5 h6
    rfl
  | inr hhi =>
    exfalso
    unfold gdsReal8Mantissa at hm
    have hpos : 0 < r.m0.val * 2 ^ 48 :=
      Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 16) hhi) (by decide : 0 < 2 ^ 48)
    have hge : r.m0.val * 2 ^ 48 ≤
        ((((((r.m0.val * 2 ^ 48 + r.m1.val * 2 ^ 40) + r.m2.val * 2 ^ 32) +
            r.m3.val * 2 ^ 24) + r.m4.val * 2 ^ 16) + r.m5.val * 2 ^ 8) + r.m6.val) := by
      exact Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
    rw [hm] at hge
    exact Nat.not_lt_of_ge hge hpos

/-! ### Part B: Gerber RS-274X ASCII Character Stream (`List Char` / `String`) Emitter & Parser -/

/-- Convert a digit `0..9` to its ASCII character `'0'..'9'`. -/
def digitToChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

/-- Convert an ASCII digit character `'0'..'9'` back to `Nat`. -/
def charToDigit? (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | _ => none

/-- **Theorem B.0**: Exact ASCII digit round-trip for all `d < 10`. -/
theorem charToDigit?_digitToChar (d : Nat) (hd : d < 10) :
    charToDigit? (digitToChar d) = some d := by
  match d with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl
  | n + 10 =>
    exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hd))

/-- Pure-structural least-significant-first base-10 digit encoder using zero-axiom `euclidDivMod`. -/
def encodeNatDigitsRevAux : Nat → Nat → List Char
  | 0, _ => []
  | fuel + 1, n =>
    if n < 10 then [digitToChar n]
    else
      let qr := euclidDivMod n 10
      digitToChar qr.2 :: encodeNatDigitsRevAux fuel qr.1

/-- Clean MSB-first base-10 ASCII digit list for arbitrary `n : Nat`. -/
def emitNatAscii (n : Nat) : List Char :=
  (encodeNatDigitsRevAux (n + 1) n).reverse

/-- Parse consecutive ASCII digits with an accumulator, returning value and remaining characters. -/
def decodeNatDigitsAcc : Nat → List Char → Nat × List Char
  | acc, [] => (acc, [])
  | acc, c :: rest =>
    match charToDigit? c with
    | some d => decodeNatDigitsAcc (acc * 10 + d) rest
    | none => (acc, c :: rest)

/-- Parse a non-empty run of ASCII base-10 digits. -/
def decodeNatDigits : List Char → Option (Nat × List Char)
  | [] => none
  | c :: rest =>
    match charToDigit? c with
    | some d => some (decodeNatDigitsAcc d rest)
    | none => none

private def evalDigitChars : Nat → List Char → Nat
  | acc, [] => acc
  | acc, c :: rest =>
    match charToDigit? c with
    | some d => evalDigitChars (acc * 10 + d) rest
    | none => acc

private theorem hs_all_digits_rev (fuel n : Nat) (c : Char)
    (hc : c ∈ encodeNatDigitsRevAux fuel n) :
    ∃ d, d < 10 ∧ charToDigit? c = some d := by
  induction fuel generalizing n with
  | zero => cases hc
  | succ f ih =>
    unfold encodeNatDigitsRevAux at hc
    cases hlt_b : decide (n < 10) with
    | true =>
      have hlt : n < 10 := of_decide_eq_true hlt_b
      rw [if_pos hlt] at hc
      cases hc with
      | head _ => exact ⟨n, hlt, charToDigit?_digitToChar n hlt⟩
      | tail _ hnil => cases hnil
    | false =>
      have hlt : ¬(n < 10) := of_decide_eq_false hlt_b
      rw [if_neg hlt] at hc
      cases hc with
      | head _ =>
        have hspec := euclidDivMod_spec n 10 (by decide)
        exact ⟨(euclidDivMod n 10).2, hspec.2, charToDigit?_digitToChar _ hspec.2⟩
      | tail _ htail =>
        exact ih (euclidDivMod n 10).1 htail

private theorem hs_mem_reverse {α : Type u} (a : α) (l : List α) (h : a ∈ l.reverse) : a ∈ l := by
  have aux : ∀ (xs acc : List α), a ∈ List.reverseAux xs acc → a ∈ xs ∨ a ∈ acc := by
    intro xs
    induction xs with
    | nil =>
      intro acc hm
      exact Or.inr hm
    | cons x rest ih =>
      intro acc hm
      cases ih (x :: acc) hm with
      | inl hrest => exact Or.inl (List.Mem.tail x hrest)
      | inr hacc =>
        cases hacc with
        | head _ => exact Or.inl (List.Mem.head rest)
        | tail _ ha => exact Or.inr ha
  cases aux l [] h with
  | inl hl => exact hl
  | inr hnil => cases hnil

private theorem hs_decodeAcc_eval (acc : Nat) (ds tail : List Char)
    (hds : ∀ c, c ∈ ds → ∃ d, d < 10 ∧ charToDigit? c = some d)
    (htail : ∀ c, tail.head? = some c → charToDigit? c = none) :
    decodeNatDigitsAcc acc (ds ++ tail) = (evalDigitChars acc ds, tail) := by
  induction ds generalizing acc with
  | nil =>
    cases tail with
    | nil => rfl
    | cons c rest =>
      change (match charToDigit? c with
              | some d => decodeNatDigitsAcc (acc * 10 + d) rest
              | none => (acc, c :: rest)) = (acc, c :: rest)
      rw [htail c rfl]
  | cons c rest ih =>
    have ⟨d, _, hd⟩ := hds c (List.Mem.head rest)
    change (match charToDigit? c with
            | some d => decodeNatDigitsAcc (acc * 10 + d) (rest ++ tail)
            | none => (acc, c :: (rest ++ tail))) =
           (match charToDigit? c with
            | some d => evalDigitChars (acc * 10 + d) rest
            | none => acc, tail)
    rw [hd]
    exact ih (acc * 10 + d) (fun x hx => hds x (List.Mem.tail c hx))

private theorem hs_eval_snoc (ds : List Char) (acc d : Nat)
    (hds : ∀ c, c ∈ ds → ∃ d', d' < 10 ∧ charToDigit? c = some d')
    (hd : d < 10) :
    evalDigitChars acc (ds ++ [digitToChar d]) = evalDigitChars acc ds * 10 + d := by
  induction ds generalizing acc with
  | nil =>
    change (match charToDigit? (digitToChar d) with
            | some d => evalDigitChars (acc * 10 + d) []
            | none => acc) = acc * 10 + d
    rw [charToDigit?_digitToChar d hd]
    rfl
  | cons c rest ih =>
    have ⟨dc, _, hdc⟩ := hds c (List.Mem.head rest)
    change evalDigitChars acc (c :: (rest ++ [digitToChar d])) =
           evalDigitChars acc (c :: rest) * 10 + d
    unfold evalDigitChars
    rw [hdc]
    exact ih (acc * 10 + dc) (fun x hx => hds x (List.Mem.tail c hx))

private theorem hs_eval_rev_aux (f m : Nat) (hm : m < f) :
    evalDigitChars 0 (encodeNatDigitsRevAux f m).reverse = m := by
  induction f generalizing m with
  | zero => exact False.elim (Nat.not_lt_zero m hm)
  | succ f' ih =>
    unfold encodeNatDigitsRevAux
    cases hlt_b : decide (m < 10) with
    | true =>
      have hlt : m < 10 := of_decide_eq_true hlt_b
      rw [if_pos hlt]
      change (match charToDigit? (digitToChar m) with
              | some d => evalDigitChars (0 * 10 + d) []
              | none => 0) = m
      rw [charToDigit?_digitToChar m hlt]
      change 0 * 10 + m = m
      rw [Nat.zero_mul, Nat.zero_add]
    | false =>
      have hlt : ¬(m < 10) := of_decide_eq_false hlt_b
      rw [if_neg hlt]
      have hspec := euclidDivMod_spec m 10 (by decide)
      have hq_lt_m : (euclidDivMod m 10).1 < m := by
        have hge : 10 ≤ m := Nat.le_of_not_lt hlt
        match Nat.lt_or_ge (euclidDivMod m 10).1 1 with
        | Or.inl h0 =>
          have hq0 : (euclidDivMod m 10).1 = 0 := by
            cases hq : (euclidDivMod m 10).1 with
            | zero => rfl
            | succ q' =>
              rw [hq] at h0
              exact False.elim (Nat.not_lt_zero q' (Nat.lt_of_succ_lt_succ h0))
          rw [hq0]
          exact Nat.lt_of_lt_of_le (by decide) hge
        | Or.inr hq1 =>
          have h1 : (euclidDivMod m 10).1 < 10 * (euclidDivMod m 10).1 := by
            have h1a : 1 * (euclidDivMod m 10).1 < 10 * (euclidDivMod m 10).1 :=
              Nat.mul_lt_mul_of_pos_right (by decide) (Nat.lt_of_lt_of_le (by decide) hq1)
            rw [Nat.one_mul] at h1a
            exact h1a
          have h2 : 10 * (euclidDivMod m 10).1 ≤ m :=
            Eq.subst (motive := fun t => 10 * (euclidDivMod m 10).1 ≤ t) hspec.1 (Nat.le_add_right _ _)
          exact Nat.lt_of_lt_of_le h1 h2
      have hq_lt_f' : (euclidDivMod m 10).1 < f' := Nat.lt_of_lt_of_le hq_lt_m (Nat.le_of_lt_succ hm)
      rw [hs_list_reverse_cons]
      have hmem_rev : ∀ c, c ∈ (encodeNatDigitsRevAux f' (euclidDivMod m 10).1).reverse →
          ∃ d', d' < 10 ∧ charToDigit? c = some d' :=
        fun c hc => hs_all_digits_rev f' (euclidDivMod m 10).1 c (hs_mem_reverse c _ hc)
      rw [hs_eval_snoc _ 0 (euclidDivMod m 10).2 hmem_rev hspec.2]
      rw [ih (euclidDivMod m 10).1 hq_lt_f', Nat.mul_comm]
      exact hspec.1

private theorem hs_rev_nonempty (fuel n : Nat) (hf : n < fuel) :
    ∃ c rest, (encodeNatDigitsRevAux fuel n).reverse = c :: rest := by
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_zero n hf)
  | succ f' =>
    have h_aux : ∀ (l : List Char) (d : Char), (d :: l).reverse =
        (match l.reverse with | [] => d | c :: _ => c) ::
        (match l.reverse with | [] => [] | _ :: rs => rs ++ [d]) := by
      intro l d
      rw [hs_list_reverse_cons]
      cases l.reverse with
      | nil => rfl
      | cons _ _ => rfl
    cases hlt_b : decide (n < 10) with
    | true =>
      have h_eq : encodeNatDigitsRevAux (f' + 1) n = [digitToChar n] := by
        unfold encodeNatDigitsRevAux
        exact if_pos (of_decide_eq_true hlt_b)
      exact ⟨digitToChar n, [], congrArg List.reverse h_eq⟩
    | false =>
      have h_eq : encodeNatDigitsRevAux (f' + 1) n =
                  digitToChar (euclidDivMod n 10).2 :: encodeNatDigitsRevAux f' (euclidDivMod n 10).1 := by
        unfold encodeNatDigitsRevAux
        rw [if_neg (of_decide_eq_false hlt_b)]
        dsimp only
        cases f' <;> rfl
      refine ⟨match (encodeNatDigitsRevAux f' (euclidDivMod n 10).1).reverse with
              | [] => digitToChar (euclidDivMod n 10).2
              | c :: _ => c,
              match (encodeNatDigitsRevAux f' (euclidDivMod n 10).1).reverse with
              | [] => []
              | _ :: rs => rs ++ [digitToChar (euclidDivMod n 10).2],
              Eq.trans (congrArg List.reverse h_eq) (h_aux _ _)⟩

/-- **Theorem B.1**: Constructive base-10 ASCII digit round-trip with arbitrary non-digit suffix. -/
theorem decodeNatDigits_emitNatAscii (n : Nat) (tail : List Char)
    (htail : ∀ c, tail.head? = some c → charToDigit? c = none) :
    decodeNatDigits (emitNatAscii n ++ tail) = some (n, tail) := by
  unfold emitNatAscii
  cases hs_rev_nonempty (n + 1) n (Nat.lt_succ_self n) with
  | intro c hrest =>
    cases hrest with
    | intro rest hlist =>
      have hall : ∀ ch, ch ∈ c :: rest → ∃ d, d < 10 ∧ charToDigit? ch = some d := by
        intro ch hch
        have hch' : ch ∈ (encodeNatDigitsRevAux (n + 1) n).reverse :=
          Eq.subst (motive := fun l => ch ∈ l) hlist.symm hch
        exact hs_all_digits_rev (n + 1) n ch (hs_mem_reverse ch _ hch')
      have ⟨d, _, hd⟩ := hall c (List.Mem.head rest)
      rw [hlist]
      change (match charToDigit? c with
              | some d => some (decodeNatDigitsAcc d (rest ++ tail))
              | none => none) = some (n, tail)
      rw [hd]
      have h_ok := hs_decodeAcc_eval d rest tail (fun ch hch => hall ch (List.Mem.tail c hch)) htail
      have h_ev := hs_eval_rev_aux (n + 1) n (Nat.lt_succ_self n)
      rw [hlist] at h_ev
      change (match charToDigit? c with
              | some d => evalDigitChars (0 * 10 + d) rest
              | none => 0) = n at h_ev
      rw [hd] at h_ev
      change evalDigitChars (0 * 10 + d) rest = n at h_ev
      rw [Nat.zero_mul, Nat.zero_add] at h_ev
      change some (decodeNatDigitsAcc d (rest ++ tail)) = some (n, tail)
      rw [h_ok, h_ev]

/-- Gerber RS-274X linear plotting commands: `moveTo` (`D02*`) and `drawTo` (`D01*`). -/
inductive GerberCmd where
  | moveTo (x y : Nat)
  | drawTo (x y : Nat)
  deriving DecidableEq

/-- Emit a single `GerberCmd` as an ASCII character list terminated by `*`. -/
def emitGerberCmd : GerberCmd → List Char
  | GerberCmd.moveTo x y => 'X' :: (emitNatAscii x ++ 'Y' :: (emitNatAscii y ++ ['D', '0', '2', '*']))
  | GerberCmd.drawTo x y => 'X' :: (emitNatAscii x ++ 'Y' :: (emitNatAscii y ++ ['D', '0', '1', '*']))

/-- Emit a sequence of `GerberCmd` values as a flat RS-274X ASCII character stream. -/
def emitGerberAsciiStream : List GerberCmd → List Char
  | [] => []
  | cmd :: rest => emitGerberCmd cmd ++ emitGerberAsciiStream rest

/-- Emit a sequence of `GerberCmd` values as a Lean `String`. -/
def emitGerberString (cmds : List GerberCmd) : String :=
  String.mk (emitGerberAsciiStream cmds)

/-- Parse a single `GerberCmd` from an RS-274X ASCII character stream. -/
def parseGerberCmd : List Char → Option (GerberCmd × List Char)
  | 'X' :: r0 =>
    match decodeNatDigits r0 with
    | some (x, 'Y' :: r1) =>
      match decodeNatDigits r1 with
      | some (y, 'D' :: '0' :: '2' :: '*' :: r2) => some (GerberCmd.moveTo x y, r2)
      | some (y, 'D' :: '0' :: '1' :: '*' :: r2) => some (GerberCmd.drawTo x y, r2)
      | _ => none
    | _ => none
  | _ => none

/-- Fuel-bounded recursive parser for flat RS-274X ASCII character streams. -/
def parseGerberAsciiStreamAux : Nat → List Char → Option (List GerberCmd)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, chars =>
    match parseGerberCmd chars with
    | some (cmd, rest) =>
      match parseGerberAsciiStreamAux fuel rest with
      | some cmds => some (cmd :: cmds)
      | none => none
    | none => none

def parseGerberAsciiStream (chars : List Char) : Option (List GerberCmd) :=
  parseGerberAsciiStreamAux chars.length chars

/-- **Theorem B.1b**: Single-command RS-274X ASCII round-trip with arbitrary suffix. -/
theorem parseGerberCmd_emitGerberCmd (cmd : GerberCmd) (rest : List Char) :
    parseGerberCmd (emitGerberCmd cmd ++ rest) = some (cmd, rest) := by
  cases cmd with
  | moveTo x y =>
    unfold emitGerberCmd
    change parseGerberCmd ('X' :: ((emitNatAscii x ++ 'Y' :: (emitNatAscii y ++ ['D', '0', '2', '*'])) ++ rest)) =
      some (GerberCmd.moveTo x y, rest)
    rw [_root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
    change parseGerberCmd ('X' :: (emitNatAscii x ++ ('Y' :: ((emitNatAscii y ++ ['D', '0', '2', '*']) ++ rest)))) =
      some (GerberCmd.moveTo x y, rest)
    rw [_root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
    change (match decodeNatDigits (emitNatAscii x ++ ('Y' :: (emitNatAscii y ++ ('D' :: '0' :: '2' :: '*' :: rest)))) with
            | some (x, 'Y' :: r1) =>
              match decodeNatDigits r1 with
              | some (y, 'D' :: '0' :: '2' :: '*' :: r2) => some (GerberCmd.moveTo x y, r2)
              | some (y, 'D' :: '0' :: '1' :: '*' :: r2) => some (GerberCmd.drawTo x y, r2)
              | _ => none
            | _ => none) = some (GerberCmd.moveTo x y, rest)
    rw [decodeNatDigits_emitNatAscii x ('Y' :: (emitNatAscii y ++ ('D' :: '0' :: '2' :: '*' :: rest)))
      (fun c hc => by cases hc; rfl)]
    change (match decodeNatDigits (emitNatAscii y ++ ('D' :: '0' :: '2' :: '*' :: rest)) with
            | some (y, 'D' :: '0' :: '2' :: '*' :: r2) => some (GerberCmd.moveTo x y, r2)
            | some (y, 'D' :: '0' :: '1' :: '*' :: r2) => some (GerberCmd.drawTo x y, r2)
            | _ => none) = some (GerberCmd.moveTo x y, rest)
    rw [decodeNatDigits_emitNatAscii y ('D' :: '0' :: '2' :: '*' :: rest)
      (fun c hc => by cases hc; rfl)]
    rfl
  | drawTo x y =>
    unfold emitGerberCmd
    change parseGerberCmd ('X' :: ((emitNatAscii x ++ 'Y' :: (emitNatAscii y ++ ['D', '0', '1', '*'])) ++ rest)) =
      some (GerberCmd.drawTo x y, rest)
    rw [_root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
    change parseGerberCmd ('X' :: (emitNatAscii x ++ ('Y' :: ((emitNatAscii y ++ ['D', '0', '1', '*']) ++ rest)))) =
      some (GerberCmd.drawTo x y, rest)
    rw [_root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
    change (match decodeNatDigits (emitNatAscii x ++ ('Y' :: (emitNatAscii y ++ ('D' :: '0' :: '1' :: '*' :: rest)))) with
            | some (x, 'Y' :: r1) =>
              match decodeNatDigits r1 with
              | some (y, 'D' :: '0' :: '2' :: '*' :: r2) => some (GerberCmd.moveTo x y, r2)
              | some (y, 'D' :: '0' :: '1' :: '*' :: r2) => some (GerberCmd.drawTo x y, r2)
              | _ => none
            | _ => none) = some (GerberCmd.drawTo x y, rest)
    rw [decodeNatDigits_emitNatAscii x ('Y' :: (emitNatAscii y ++ ('D' :: '0' :: '1' :: '*' :: rest)))
      (fun c hc => by cases hc; rfl)]
    change (match decodeNatDigits (emitNatAscii y ++ ('D' :: '0' :: '1' :: '*' :: rest)) with
            | some (y, 'D' :: '0' :: '2' :: '*' :: r2) => some (GerberCmd.moveTo x y, r2)
            | some (y, 'D' :: '0' :: '1' :: '*' :: r2) => some (GerberCmd.drawTo x y, r2)
            | _ => none) = some (GerberCmd.drawTo x y, rest)
    rw [decodeNatDigits_emitNatAscii y ('D' :: '0' :: '1' :: '*' :: rest)
      (fun c hc => by cases hc; rfl)]
    rfl

private theorem hs_emitGerberCmd_pos (cmd : GerberCmd) : 0 < (emitGerberCmd cmd).length := by
  cases cmd <;> exact Nat.succ_pos _

private theorem hs_parseGerberStream_aux (cmds : List GerberCmd) (fuel : Nat)
    (hf : (emitGerberAsciiStream cmds).length ≤ fuel) :
    parseGerberAsciiStreamAux fuel (emitGerberAsciiStream cmds) = some cmds := by
  induction cmds generalizing fuel with
  | nil =>
    cases fuel <;> rfl
  | cons cmd rest ih =>
    have hpos : 0 < (emitGerberCmd cmd).length := hs_emitGerberCmd_pos cmd
    have hlen : (emitGerberCmd cmd).length + (emitGerberAsciiStream rest).length ≤ fuel := by
      have heq := _root_.FieldLean.Core.shared_963_hs_list_length_append (emitGerberCmd cmd) (emitGerberAsciiStream rest)
      exact Eq.subst (motive := fun t => t ≤ fuel) heq hf
    cases fuel with
    | zero =>
      have hbad : 0 < 0 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)) hlen
      exact False.elim (Nat.lt_irrefl 0 hbad)
    | succ f' =>
      have hrest_le : (emitGerberAsciiStream rest).length ≤ f' := by
        have h1 : 1 + (emitGerberAsciiStream rest).length ≤
                  (emitGerberCmd cmd).length + (emitGerberAsciiStream rest).length :=
          Nat.add_le_add_right hpos _
        have h2 : (emitGerberAsciiStream rest).length + 1 ≤ f' + 1 := by
          rw [Nat.add_comm]
          exact Nat.le_trans h1 hlen
        exact Nat.le_of_succ_le_succ h2
      change parseGerberAsciiStreamAux (f' + 1) (emitGerberCmd cmd ++ emitGerberAsciiStream rest) =
        some (cmd :: rest)
      cases hc : (emitGerberCmd cmd ++ emitGerberAsciiStream rest) with
      | nil =>
        have hzero : (emitGerberCmd cmd ++ emitGerberAsciiStream rest).length = 0 := by rw [hc]; rfl
        rw [_root_.FieldLean.Core.shared_963_hs_list_length_append] at hzero
        exact False.elim (Nat.lt_irrefl 0 (Eq.subst (motive := fun t => 0 < t) hzero
          (Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _))))
      | cons ch chs =>
        unfold parseGerberAsciiStreamAux
        rw [← hc, parseGerberCmd_emitGerberCmd cmd (emitGerberAsciiStream rest)]
        dsimp only
        rw [ih f' hrest_le]

/-- **Theorem B.2**: Full Gerber RS-274X ASCII character-stream emitter/parser round-trip. -/
theorem parseGerberAsciiStream_emitGerberAsciiStream (cmds : List GerberCmd) :
    parseGerberAsciiStream (emitGerberAsciiStream cmds) = some cmds :=
  hs_parseGerberStream_aux cmds (emitGerberAsciiStream cmds).length (Nat.le_refl _)

/-- **Theorem B.3**: Closed-contour zero-sliver theorem: the emitted start `D02*` and
    closing `D01*` ASCII tokens for identical `(x0, y0)` decode to the exact same integer coordinate pair. -/
theorem gerber_closed_contour_zero_sliver (x0 y0 : Nat) (mid : List GerberCmd) :
    let startTok := emitGerberCmd (GerberCmd.moveTo x0 y0)
    let closeTok := emitGerberCmd (GerberCmd.drawTo x0 y0)
    parseGerberCmd startTok = some (GerberCmd.moveTo x0 y0, []) ∧
    parseGerberCmd closeTok = some (GerberCmd.drawTo x0 y0, []) ∧
    parseGerberAsciiStream (emitGerberAsciiStream (GerberCmd.moveTo x0 y0 :: mid ++ [GerberCmd.drawTo x0 y0])) =
      some (GerberCmd.moveTo x0 y0 :: mid ++ [GerberCmd.drawTo x0 y0]) := by
  have hs := parseGerberCmd_emitGerberCmd (GerberCmd.moveTo x0 y0) []
  rw [_root_.AxiomaticCircuits.shared_582_p187j_list_append_nil] at hs
  have hc := parseGerberCmd_emitGerberCmd (GerberCmd.drawTo x0 y0) []
  rw [_root_.AxiomaticCircuits.shared_582_p187j_list_append_nil] at hc
  exact ⟨hs, hc, parseGerberAsciiStream_emitGerberAsciiStream _⟩

/-! ### Part C: Synthesizable Verilog-2005 Concrete Token Serializer & Parser -/

/-- Verilog-2005 wire declaration: `wire [width] name;`. -/
structure VerilogWireDecl where
  width : Nat
  name  : String
  deriving DecidableEq

/-- Verilog-2005 continuous assignment: `assign lhs = rhs;`. -/
structure VerilogAssign where
  lhs : String
  rhs : String
  deriving DecidableEq

/-- Verilog-2005 synchronous edge-triggered flip-flop block: `always @(posedge clk) q <= d;`. -/
structure VerilogAlwaysFF where
  clk : String
  q   : String
  d   : String
  deriving DecidableEq

/-- Concrete synthesizable Verilog-2005 module AST. -/
structure VerilogModuleAst where
  name     : String
  wires    : List VerilogWireDecl
  assigns  : List VerilogAssign
  alwaysFF : List VerilogAlwaysFF
  deriving DecidableEq

/-- Concrete linear token alphabet for synthesizable Verilog-2005 RTL streams. -/
inductive VerilogToken where
  | kwModule
  | kwEndmodule
  | kwWire
  | kwAssign
  | kwAlways
  | kwPosedge
  | symAt
  | symLParen
  | symRParen
  | symLBracket
  | symRBracket
  | symEq
  | symNonBlockEq
  | symSemi
  | ident (s : String)
  | natLit (n : Nat)
  deriving DecidableEq

def emitWireTokens (w : VerilogWireDecl) : List VerilogToken :=
  [VerilogToken.kwWire, VerilogToken.symLBracket, VerilogToken.natLit w.width,
   VerilogToken.symRBracket, VerilogToken.ident w.name, VerilogToken.symSemi]

def emitAssignTokens (a : VerilogAssign) : List VerilogToken :=
  [VerilogToken.kwAssign, VerilogToken.ident a.lhs, VerilogToken.symEq,
   VerilogToken.ident a.rhs, VerilogToken.symSemi]

def emitAlwaysFFTokens (ff : VerilogAlwaysFF) : List VerilogToken :=
  [VerilogToken.kwAlways, VerilogToken.symAt, VerilogToken.symLParen,
   VerilogToken.kwPosedge, VerilogToken.ident ff.clk, VerilogToken.symRParen,
   VerilogToken.ident ff.q, VerilogToken.symNonBlockEq, VerilogToken.ident ff.d,
   VerilogToken.symSemi]

def emitWiresTokens : List VerilogWireDecl → List VerilogToken
  | [] => []
  | w :: ws => emitWireTokens w ++ emitWiresTokens ws

def emitAssignsTokens : List VerilogAssign → List VerilogToken
  | [] => []
  | a :: as => emitAssignTokens a ++ emitAssignsTokens as

def emitAlwaysFFsTokens : List VerilogAlwaysFF → List VerilogToken
  | [] => []
  | ff :: ffs => emitAlwaysFFTokens ff ++ emitAlwaysFFsTokens ffs

/-- Emit a complete `VerilogModuleAst` as a flat linear token stream. -/
def emitVerilogTokenStream (mod : VerilogModuleAst) : List VerilogToken :=
  [VerilogToken.kwModule, VerilogToken.ident mod.name, VerilogToken.symSemi] ++
  emitWiresTokens mod.wires ++
  emitAssignsTokens mod.assigns ++
  emitAlwaysFFsTokens mod.alwaysFF ++
  [VerilogToken.kwEndmodule]

/-- Deterministic recursive-descent parser for wire declarations. -/
def parseWiresTokens : List VerilogToken → List VerilogWireDecl × List VerilogToken
  | VerilogToken.kwWire :: VerilogToken.symLBracket :: VerilogToken.natLit w ::
    VerilogToken.symRBracket :: VerilogToken.ident nm :: VerilogToken.symSemi :: rest =>
      let (ws, tail) := parseWiresTokens rest
      (⟨w, nm⟩ :: ws, tail)
  | toks => ([], toks)

/-- Deterministic recursive-descent parser for continuous assignments. -/
def parseAssignsTokens : List VerilogToken → List VerilogAssign × List VerilogToken
  | VerilogToken.kwAssign :: VerilogToken.ident lhs :: VerilogToken.symEq ::
    VerilogToken.ident rhs :: VerilogToken.symSemi :: rest =>
      let (as, tail) := parseAssignsTokens rest
      (⟨lhs, rhs⟩ :: as, tail)
  | toks => ([], toks)

/-- Deterministic recursive-descent parser for synchronous `always @(posedge clk)` blocks. -/
def parseAlwaysFFsTokens : List VerilogToken → List VerilogAlwaysFF × List VerilogToken
  | VerilogToken.kwAlways :: VerilogToken.symAt :: VerilogToken.symLParen ::
    VerilogToken.kwPosedge :: VerilogToken.ident clk :: VerilogToken.symRParen ::
    VerilogToken.ident q :: VerilogToken.symNonBlockEq :: VerilogToken.ident d ::
    VerilogToken.symSemi :: rest =>
      let (ffs, tail) := parseAlwaysFFsTokens rest
      (⟨clk, q, d⟩ :: ffs, tail)
  | toks => ([], toks)

/-- Deterministic recursive-descent parser for a complete `VerilogModuleAst`. -/
def parseVerilogTokenStream : List VerilogToken → Option (VerilogModuleAst × List VerilogToken)
  | VerilogToken.kwModule :: VerilogToken.ident name :: VerilogToken.symSemi :: rest =>
    let (ws, r1) := parseWiresTokens rest
    let (as, r2) := parseAssignsTokens r1
    let (ffs, r3) := parseAlwaysFFsTokens r2
    match r3 with
    | VerilogToken.kwEndmodule :: tail => some (⟨name, ws, as, ffs⟩, tail)
    | _ => none
  | _ => none

private theorem hs_parseWires_emit (ws : List VerilogWireDecl) (rest : List VerilogToken)
    (hrest : rest.head? ≠ some VerilogToken.kwWire) :
    parseWiresTokens (emitWiresTokens ws ++ rest) = (ws, rest) := by
  induction ws with
  | nil =>
    cases rest with
    | nil => rfl
    | cons t ts =>
      cases t <;> try rfl
      exact False.elim (hrest rfl)
  | cons w tail ih =>
    cases w with
    | mk width nm =>
      change parseWiresTokens
        (VerilogToken.kwWire :: VerilogToken.symLBracket :: VerilogToken.natLit width ::
         VerilogToken.symRBracket :: VerilogToken.ident nm :: VerilogToken.symSemi ::
         (emitWiresTokens tail ++ rest)) = (⟨width, nm⟩ :: tail, rest)
      unfold parseWiresTokens
      rw [ih]

private theorem hs_parseAssigns_emit (as : List VerilogAssign) (rest : List VerilogToken)
    (hrest : rest.head? ≠ some VerilogToken.kwAssign) :
    parseAssignsTokens (emitAssignsTokens as ++ rest) = (as, rest) := by
  induction as with
  | nil =>
    cases rest with
    | nil => rfl
    | cons t ts =>
      cases t <;> try rfl
      exact False.elim (hrest rfl)
  | cons a tail ih =>
    cases a with
    | mk lhs rhs =>
      change parseAssignsTokens
        (VerilogToken.kwAssign :: VerilogToken.ident lhs :: VerilogToken.symEq ::
         VerilogToken.ident rhs :: VerilogToken.symSemi ::
         (emitAssignsTokens tail ++ rest)) = (⟨lhs, rhs⟩ :: tail, rest)
      unfold parseAssignsTokens
      rw [ih]

private theorem hs_parseAlwaysFFs_emit (ffs : List VerilogAlwaysFF) (rest : List VerilogToken)
    (hrest : rest.head? ≠ some VerilogToken.kwAlways) :
    parseAlwaysFFsTokens (emitAlwaysFFsTokens ffs ++ rest) = (ffs, rest) := by
  induction ffs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons t ts =>
      cases t <;> try rfl
      exact False.elim (hrest rfl)
  | cons ff tail ih =>
    cases ff with
    | mk clk q d =>
      change parseAlwaysFFsTokens
        (VerilogToken.kwAlways :: VerilogToken.symAt :: VerilogToken.symLParen ::
         VerilogToken.kwPosedge :: VerilogToken.ident clk :: VerilogToken.symRParen ::
         VerilogToken.ident q :: VerilogToken.symNonBlockEq :: VerilogToken.ident d ::
         VerilogToken.symSemi :: (emitAlwaysFFsTokens tail ++ rest)) = (⟨clk, q, d⟩ :: tail, rest)
      unfold parseAlwaysFFsTokens
      rw [ih]

private theorem hs_head_not_wire (as : List VerilogAssign) (ffs : List VerilogAlwaysFF) :
    (emitAssignsTokens as ++ (emitAlwaysFFsTokens ffs ++ [VerilogToken.kwEndmodule])).head? ≠
      some VerilogToken.kwWire := by
  cases as with
  | nil =>
    cases ffs with
    | nil => intro h; cases h
    | cons ff _ =>
      cases ff
      intro h; cases h
  | cons a _ =>
    cases a
    intro h; cases h

private theorem hs_head_not_assign (ffs : List VerilogAlwaysFF) :
    (emitAlwaysFFsTokens ffs ++ [VerilogToken.kwEndmodule]).head? ≠
      some VerilogToken.kwAssign := by
  cases ffs with
  | nil => intro h; cases h
  | cons ff _ =>
    cases ff
    intro h; cases h

/-- **Theorem C.1**: Exact serializer-parser round-trip for synthesizable Verilog-2005 token streams. -/
theorem parseVerilogTokenStream_emitVerilogTokenStream (mod : VerilogModuleAst) :
    parseVerilogTokenStream (emitVerilogTokenStream mod) = some (mod, []) := by
  cases mod with
  | mk name wires assigns alwaysFF =>
    unfold emitVerilogTokenStream
    rw [_root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc, _root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc, _root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
    change (match parseWiresTokens
              (emitWiresTokens wires ++ (emitAssignsTokens assigns ++
               (emitAlwaysFFsTokens alwaysFF ++ [VerilogToken.kwEndmodule]))) with
            | (ws, r1) =>
              match parseAssignsTokens r1 with
              | (as, r2) =>
                match parseAlwaysFFsTokens r2 with
                | (ffs, r3) =>
                  match r3 with
                  | VerilogToken.kwEndmodule :: tail =>
                    some (VerilogModuleAst.mk name ws as ffs, tail)
                  | _ => none) =
      some (VerilogModuleAst.mk name wires assigns alwaysFF, [])
    rw [hs_parseWires_emit wires _ (hs_head_not_wire assigns alwaysFF)]
    dsimp only
    rw [hs_parseAssigns_emit assigns _ (hs_head_not_assign alwaysFF)]
    dsimp only
    rw [hs_parseAlwaysFFs_emit alwaysFF [VerilogToken.kwEndmodule] (fun h => by cases h)]

/-! ### Part D: Active-Guard Physical Domain Refinement Theorems -/



/-- **Theorem D.1**: Active-guard solder-mask dam width refinement theorem.
    Actively consumes both `0 < e_mask` and `2 * e_mask < d_cu` to prove strictly positive
    and strictly narrower-than-copper solder-mask dam width over any `[OrderedField F]`. -/
theorem active_guard_solder_mask_dam_width_bounds
    {F : Type u} [OrderedField F]
    (x_pad1_right d_cu e_mask : F)
    (he_pos : 0 < e_mask)
    (h_dam_room : (2 : F) * e_mask < d_cu) :
    0 < pcbMask_solderMaskDamWidth x_pad1_right d_cu e_mask ∧
    pcbMask_solderMaskDamWidth x_pad1_right d_cu e_mask < d_cu := by
  have h_eq : pcbMask_solderMaskDamWidth x_pad1_right d_cu e_mask = d_cu - (2 : F) * e_mask := by
    unfold pcbMask_solderMaskDamWidth pcbMask_solderMaskOpening2Left pcbMask_solderMaskOpening1Right
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, sub_eq_add_neg]
    rw [add_assoc (x_pad1_right + d_cu) (-e_mask) (-x_pad1_right + -e_mask)]
    rw [add_comm (-x_pad1_right) (-e_mask), ← add_assoc (-e_mask) (-e_mask) (-x_pad1_right)]
    rw [add_comm (-e_mask + -e_mask) (-x_pad1_right), ← add_assoc (x_pad1_right + d_cu)]
    rw [add_assoc x_pad1_right d_cu (-x_pad1_right), add_comm d_cu (-x_pad1_right), ← add_assoc]
    rw [← add_assoc x_pad1_right (-x_pad1_right) d_cu]
    rw [add_neg_cancel, zero_add]
    have h_two_neg : -e_mask + -e_mask = -((2 : F) * e_mask) := by
      rw [← neg_add]
      congr 1
      change e_mask + e_mask = (1 + 1) * e_mask
      rw [add_mul, one_mul]
    rw [add_assoc d_cu (-e_mask) (-e_mask), h_two_neg]
  have h_two_pos : (0 : F) < 2 := by
    have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
    have h12 : (1 : F) < 1 + 1 := (fun {_dx0} [_dx1 : _] _dx2 _dx3 _dx4 => @_root_.AxiomaticCircuits.shared_306_p04_lt_add_of_pos_right _dx0 _dx1 _dx2 _dx3 _dx4) 1 1 h01
    exact OrderedField.lt_trans h01 h12
  have h_2e_pos : 0 < (2 : F) * e_mask := OrderedField.mul_pos h_two_pos he_pos
  have h_lo : 0 < d_cu - (2 : F) * e_mask := by
    have h1 := _root_.AxiomaticCircuits.shared_819_p01_add_lt_add_right h_dam_room (-((2 : F) * e_mask))
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1
    exact h1
  have h_hi : d_cu - (2 : F) * e_mask < d_cu := by
    have h1 : d_cu - (2 : F) * e_mask + (2 : F) * e_mask = d_cu := sub_add_cancel d_cu ((2 : F) * e_mask)
    have h2 : d_cu - (2 : F) * e_mask < d_cu - (2 : F) * e_mask + (2 : F) * e_mask :=
      (fun {_dx0} [_dx1 : _] _dx2 _dx3 _dx4 => @_root_.AxiomaticCircuits.shared_306_p04_lt_add_of_pos_right _dx0 _dx1 _dx2 _dx3 _dx4) (d_cu - (2 : F) * e_mask) ((2 : F) * e_mask) h_2e_pos
    exact Eq.subst (motive := fun t => d_cu - (2 : F) * e_mask < t) h1 h2
  rw [h_eq]
  exact ⟨h_lo, h_hi⟩

/-- **Theorem D.2**: Active-guard RC interconnect positivity refinement theorem.
    Actively consumes `0 < R_drv`, `0 < C_int`, and `0 < C_pin` to prove strict Elmore delay
    growth `R_drv * C_pin < R_drv * (C_int + C_pin)` and strict positivity `0 < R_drv * C_pin`. -/
theorem active_guard_rc_interconnect_strict_delay_growth
    {F : Type u} [OrderedField F]
    (R_drv C_int C_pin : F)
    (hR_pos : 0 < R_drv)
    (hC_int_pos : 0 < C_int)
    (hC_pin_pos : 0 < C_pin) :
    0 < R_drv * C_pin ∧
    R_drv * C_pin < R_drv * (C_int + C_pin) := by
  have h_pin_delay_pos : 0 < R_drv * C_pin := OrderedField.mul_pos hR_pos hC_pin_pos
  have h_int_delay_pos : 0 < R_drv * C_int := OrderedField.mul_pos hR_pos hC_int_pos
  have h_sum : R_drv * (C_int + C_pin) = R_drv * C_pin + R_drv * C_int := by
    rw [mul_add, add_comm]
  have h_lt : R_drv * C_pin < R_drv * C_pin + R_drv * C_int :=
    (fun {_dx0} [_dx1 : _] _dx2 _dx3 _dx4 => @_root_.AxiomaticCircuits.shared_306_p04_lt_add_of_pos_right _dx0 _dx1 _dx2 _dx3 _dx4) (R_drv * C_pin) (R_drv * C_int) h_int_delay_pos
  exact ⟨h_pin_delay_pos, Eq.subst (motive := fun t => R_drv * C_pin < t) h_sum.symm h_lt⟩


/-! ### Part E: Signed GDSII Two's-Complement `Int32` & Signed Gerber RS-274X Codecs (Zero-Axiom) -/

/-- Pack a `Nat` (`u < 2^32`) into a 4-byte `GdsU32` big-endian structure via `euclidDivMod`. -/
def natToGdsU32 (u : Nat) : Option GdsU32 :=
  let qr0 := euclidDivMod u 256
  let qr1 := euclidDivMod qr0.1 256
  let qr2 := euclidDivMod qr1.1 256
  if h3 : qr2.1 < 256 then
    some ⟨⟨qr2.1, h3⟩, ⟨qr2.2, (euclidDivMod_spec qr1.1 256 (by decide)).2⟩,
          ⟨qr1.2, (euclidDivMod_spec qr0.1 256 (by decide)).2⟩,
          ⟨qr0.2, (euclidDivMod_spec u 256 (by decide)).2⟩⟩
  else none

/-- Numeric value of a 4-byte big-endian `GdsU32`. -/
def GdsU32.toNat (x : GdsU32) : Nat :=
  ((x.b3.val * 256 + x.b2.val) * 256 + x.b1.val) * 256 + x.b0.val

private theorem hs_natToGdsU32_toNat (u : Nat) (x : GdsU32) (h : natToGdsU32 u = some x) :
    x.toNat = u := by
  unfold natToGdsU32 at h
  dsimp only at h
  split at h
  · cases h
    unfold GdsU32.toNat
    dsimp only
    have h0 := (euclidDivMod_spec u 256 (by decide)).1
    have h1 := (euclidDivMod_spec (euclidDivMod u 256).1 256 (by decide)).1
    have h2 := (euclidDivMod_spec (euclidDivMod (euclidDivMod u 256).1 256).1 256 (by decide)).1
    rw [Nat.mul_comm (euclidDivMod (euclidDivMod (euclidDivMod u 256).1 256).1 256).1 256, h2,
        Nat.mul_comm (euclidDivMod (euclidDivMod u 256).1 256).1 256, h1,
        Nat.mul_comm (euclidDivMod u 256).1 256, h0]
  · cases h

/-- Signed two's-complement 32-bit big-endian GDSII coordinate encoder (`z ∈ [-2^31, 2^31 - 1]`). -/
def encodeInt32BE (z : Int) : Option (List UInt8) :=
  match z with
  | Int.ofNat n =>
    if decide (n < 2147483648) then
      match natToGdsU32 n with
      | some x => some (encodeBE32 x)
      | none => none
    else none
  | Int.negSucc k =>
    if decide (k < 2147483648) then
      match natToGdsU32 (4294967295 - k) with
      | some x => some (encodeBE32 x)
      | none => none
    else none

/-- Signed two's-complement 32-bit big-endian GDSII coordinate decoder returning remaining suffix. -/
def decodeInt32BE (bytes : List UInt8) : Option (Int × List UInt8) :=
  match decodeBE32 bytes with
  | some (x, rest) =>
    let u := x.toNat
    if decide (u < 2147483648) then
      some (Int.ofNat u, rest)
    else
      some (Int.negSucc (4294967295 - u), rest)
  | none => none



private theorem hs_sub_sub_4294967295 (k : Nat) (hk : k < 2147483648) :
    4294967295 - (4294967295 - k) = k := by
  have hle : k ≤ 4294967295 := Nat.le_trans (Nat.le_of_lt hk) (by decide)
  have h_add : (4294967295 - k) + k = 4294967295 := (fun _dx0 _dx1 _dx2 => @_root_.AxiomaticCircuits.nat_sub_add_cancel _dx0 _dx1 _dx2) 4294967295 k hle
  have h_eq : (4294967295 - k) + (4294967295 - (4294967295 - k)) = (4294967295 - k) + k := by
    rw [Nat.add_comm (4294967295 - k) (4294967295 - (4294967295 - k)),
        (fun _dx0 _dx1 _dx2 => @_root_.AxiomaticCircuits.nat_sub_add_cancel _dx0 _dx1 _dx2) 4294967295 (4294967295 - k) (Nat.sub_le 4294967295 k), h_add]
  exact (fun _dx0 _dx1 _dx2 _dx3 => @_root_.AxiomaticCircuits.z_nat_add_left_cancel _dx0 _dx1 _dx2 _dx3) (4294967295 - k) (4294967295 - (4294967295 - k)) k h_eq

private theorem hs_not_lt_4294967295_sub (k : Nat) (hk : k < 2147483648) :
    ¬ (4294967295 - k < 2147483648) := by
  intro hlt
  have hle : k ≤ 4294967295 := Nat.le_trans (Nat.le_of_lt hk) (by decide)
  have h1 : (4294967295 - k) + k = 4294967295 := (fun _dx0 _dx1 _dx2 => @_root_.AxiomaticCircuits.nat_sub_add_cancel _dx0 _dx1 _dx2) 4294967295 k hle
  have h2 : (4294967295 - k) + k ≤ 2147483647 + 2147483647 :=
    Nat.add_le_add (Nat.le_of_lt_succ hlt) (Nat.le_of_lt_succ hk)
  rw [h1] at h2
  exact Nat.lt_irrefl 4294967295 (Nat.lt_of_le_of_lt h2 (by decide))

/-- **Theorem E.1 (`gds_signed_xy_coord_roundtrip`)**:
    Exact zero-axiom two's-complement 32-bit big-endian GDSII signed coordinate round-trip
    for every `z ∈ [-2^31, 2^31 - 1]` with arbitrary trailing byte suffix. -/
theorem gds_signed_xy_coord_roundtrip
    (z : Int) (bytes rest : List UInt8)
    (h_enc : encodeInt32BE z = some bytes) :
    decodeInt32BE (bytes ++ rest) = some (z, rest) ∧ bytes.length = 4 := by
  cases z with
  | ofNat n =>
    change (if decide (n < 2147483648) = true then
              match natToGdsU32 n with
              | some x => some (encodeBE32 x)
              | none => none
            else none) = some bytes at h_enc
    cases hn : decide (n < 2147483648) with
    | false =>
      rw [hn] at h_enc
      cases h_enc
    | true =>
      rw [hn] at h_enc
      cases hx : natToGdsU32 n with
      | none =>
        rw [hx] at h_enc
        cases h_enc
      | some x =>
        rw [hx] at h_enc
        cases h_enc
        have h_val : x.toNat = n := hs_natToGdsU32_toNat n x hx
        refine ⟨?_, encodeBE32_length x⟩
        unfold decodeInt32BE
        rw [decodeBE32_encodeBE32_append x rest]
        dsimp only
        rw [h_val, hn]
        rfl
  | negSucc k =>
    change (if decide (k < 2147483648) = true then
              match natToGdsU32 (4294967295 - k) with
              | some x => some (encodeBE32 x)
              | none => none
            else none) = some bytes at h_enc
    cases hk : decide (k < 2147483648) with
    | false =>
      rw [hk] at h_enc
      cases h_enc
    | true =>
      rw [hk] at h_enc
      cases hx : natToGdsU32 (4294967295 - k) with
      | none =>
        rw [hx] at h_enc
        cases h_enc
      | some x =>
        rw [hx] at h_enc
        cases h_enc
        have h_val : x.toNat = 4294967295 - k := hs_natToGdsU32_toNat (4294967295 - k) x hx
        have h_klt : k < 2147483648 := of_decide_eq_true hk
        have h_notlt : decide (4294967295 - k < 2147483648) = false :=
          decide_eq_false (hs_not_lt_4294967295_sub k h_klt)
        refine ⟨?_, encodeBE32_length x⟩
        unfold decodeInt32BE
        rw [decodeBE32_encodeBE32_append x rest]
        dsimp only
        rw [h_val, h_notlt]
        rw [hs_sub_sub_4294967295 k h_klt]
        rfl

/-- Signed Gerber RS-274X operation code: `D01` (draw), `D02` (move), `D03` (flash). -/
inductive GerberSignedOp where
  | draw
  | move
  | flash
  deriving DecidableEq

/-- Signed Gerber RS-274X coordinate command `X<±int>Y<±int>D0<1|2|3>*\n`. -/
structure GerberSignedCmd where
  x  : Int
  y  : Int
  op : GerberSignedOp
  deriving DecidableEq

/-- Emit a signed integer as explicit-sign ASCII characters (`+n` or `-(k+1)`). -/
def emitIntAscii : Int → List Char
  | Int.ofNat n   => '+' :: emitNatAscii n
  | Int.negSucc k => '-' :: emitNatAscii (k + 1)

/-- Parse an explicit-sign ASCII integer (`+n` or `-m`, strictly rejecting `"-0"`). -/
def parseIntAscii : List Char → Option (Int × List Char)
  | '+' :: r =>
    match decodeNatDigits r with
    | some (n, t) => some (Int.ofNat n, t)
    | none => none
  | '-' :: r =>
    match decodeNatDigits r with
    | some (0, _) => none
    | some (k + 1, t) => some (Int.negSucc k, t)
    | none => none
  | _ => none

/-- **Wave-3 Fix B**: `parseIntAscii` strictly rejects negative zero `"-0"`. -/
theorem parseIntAscii_rejects_neg_zero : parseIntAscii "-0".toList = none := rfl

theorem parseIntAscii_emitIntAscii (z : Int) (tail : List Char)
    (htail : ∀ c : Char, tail.head? = some c → charToDigit? c = none) :
    parseIntAscii (emitIntAscii z ++ tail) = some (z, tail) := by
  cases z with
  | ofNat n =>
    unfold emitIntAscii parseIntAscii
    dsimp only
    change (match decodeNatDigits (emitNatAscii n ++ tail) with
            | some (n, t) => some (Int.ofNat n, t)
            | none => none) = some (Int.ofNat n, tail)
    rw [decodeNatDigits_emitNatAscii n tail htail]
  | negSucc k =>
    unfold emitIntAscii parseIntAscii
    dsimp only
    change (match decodeNatDigits (emitNatAscii (k + 1) ++ tail) with
            | some (0, _) => none
            | some (k + 1, t) => some (Int.negSucc k, t)
            | none => none) = some (Int.negSucc k, tail)
    rw [decodeNatDigits_emitNatAscii (k + 1) tail htail]

/-- Emit a single signed Gerber RS-274X command `X<±x>Y<±y>D0<1|2|3>*\n`. -/
def emitSignedGerberCmd (c : GerberSignedCmd) : List Char :=
  let opCh : Char :=
    match c.op with
    | GerberSignedOp.draw  => '1'
    | GerberSignedOp.move  => '2'
    | GerberSignedOp.flash => '3'
  'X' :: (emitIntAscii c.x ++ 'Y' :: (emitIntAscii c.y ++ ['D', '0', opCh, '*', '\n']))

/-- Parse a single signed Gerber RS-274X command `X<±x>Y<±y>D0<1|2|3>*\n`. -/
def parseSignedGerberCmd : List Char → Option (GerberSignedCmd × List Char)
  | 'X' :: r0 =>
    match parseIntAscii r0 with
    | some (x, 'Y' :: r1) =>
      match parseIntAscii r1 with
      | some (y, 'D' :: '0' :: '1' :: '*' :: '\n' :: r2) => some (⟨x, y, GerberSignedOp.draw⟩, r2)
      | some (y, 'D' :: '0' :: '2' :: '*' :: '\n' :: r2) => some (⟨x, y, GerberSignedOp.move⟩, r2)
      | some (y, 'D' :: '0' :: '3' :: '*' :: '\n' :: r2) => some (⟨x, y, GerberSignedOp.flash⟩, r2)
      | _ => none
    | _ => none
  | _ => none

/-- **Theorem E.2 (`gerber_signed_rs274x_cmd_roundtrip`)**:
    Exact zero-axiom signed Gerber RS-274X `X<±int>Y<±int>D0<1|2|3>*\n` command round-trip
    with arbitrary trailing character suffix. -/
theorem gerber_signed_rs274x_cmd_roundtrip (c : GerberSignedCmd) (rest : List Char) :
    parseSignedGerberCmd (emitSignedGerberCmd c ++ rest) = some (c, rest) := by
  cases c with
  | mk x y op =>
    cases op with
    | draw =>
      unfold emitSignedGerberCmd
      change parseSignedGerberCmd ('X' :: ((emitIntAscii x ++ 'Y' :: (emitIntAscii y ++ ['D', '0', '1', '*', '\n'])) ++ rest)) =
        some (GerberSignedCmd.mk x y GerberSignedOp.draw, rest)
      rw [_root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
      change parseSignedGerberCmd ('X' :: (emitIntAscii x ++ ('Y' :: ((emitIntAscii y ++ ['D', '0', '1', '*', '\n']) ++ rest)))) =
        some (GerberSignedCmd.mk x y GerberSignedOp.draw, rest)
      rw [_root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
      change (match parseIntAscii (emitIntAscii x ++ ('Y' :: (emitIntAscii y ++ ('D' :: '0' :: '1' :: '*' :: '\n' :: rest)))) with
              | some (x, 'Y' :: r1) =>
                match parseIntAscii r1 with
                | some (y, 'D' :: '0' :: '1' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.draw, r2)
                | some (y, 'D' :: '0' :: '2' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.move, r2)
                | some (y, 'D' :: '0' :: '3' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.flash, r2)
                | _ => none
              | _ => none) = some (GerberSignedCmd.mk x y GerberSignedOp.draw, rest)
      rw [parseIntAscii_emitIntAscii x ('Y' :: (emitIntAscii y ++ ('D' :: '0' :: '1' :: '*' :: '\n' :: rest))) (fun ch hc => by cases hc; rfl)]
      change (match parseIntAscii (emitIntAscii y ++ ('D' :: '0' :: '1' :: '*' :: '\n' :: rest)) with
              | some (y, 'D' :: '0' :: '1' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.draw, r2)
              | some (y, 'D' :: '0' :: '2' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.move, r2)
              | some (y, 'D' :: '0' :: '3' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.flash, r2)
              | _ => none) = some (GerberSignedCmd.mk x y GerberSignedOp.draw, rest)
      rw [parseIntAscii_emitIntAscii y ('D' :: '0' :: '1' :: '*' :: '\n' :: rest) (fun ch hc => by cases hc; rfl)]
      rfl
    | move =>
      unfold emitSignedGerberCmd
      change parseSignedGerberCmd ('X' :: ((emitIntAscii x ++ 'Y' :: (emitIntAscii y ++ ['D', '0', '2', '*', '\n'])) ++ rest)) =
        some (GerberSignedCmd.mk x y GerberSignedOp.move, rest)
      rw [_root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
      change parseSignedGerberCmd ('X' :: (emitIntAscii x ++ ('Y' :: ((emitIntAscii y ++ ['D', '0', '2', '*', '\n']) ++ rest)))) =
        some (GerberSignedCmd.mk x y GerberSignedOp.move, rest)
      rw [_root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
      change (match parseIntAscii (emitIntAscii x ++ ('Y' :: (emitIntAscii y ++ ('D' :: '0' :: '2' :: '*' :: '\n' :: rest)))) with
              | some (x, 'Y' :: r1) =>
                match parseIntAscii r1 with
                | some (y, 'D' :: '0' :: '1' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.draw, r2)
                | some (y, 'D' :: '0' :: '2' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.move, r2)
                | some (y, 'D' :: '0' :: '3' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.flash, r2)
                | _ => none
              | _ => none) = some (GerberSignedCmd.mk x y GerberSignedOp.move, rest)
      rw [parseIntAscii_emitIntAscii x ('Y' :: (emitIntAscii y ++ ('D' :: '0' :: '2' :: '*' :: '\n' :: rest))) (fun ch hc => by cases hc; rfl)]
      change (match parseIntAscii (emitIntAscii y ++ ('D' :: '0' :: '2' :: '*' :: '\n' :: rest)) with
              | some (y, 'D' :: '0' :: '1' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.draw, r2)
              | some (y, 'D' :: '0' :: '2' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.move, r2)
              | some (y, 'D' :: '0' :: '3' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.flash, r2)
              | _ => none) = some (GerberSignedCmd.mk x y GerberSignedOp.move, rest)
      rw [parseIntAscii_emitIntAscii y ('D' :: '0' :: '2' :: '*' :: '\n' :: rest) (fun ch hc => by cases hc; rfl)]
      rfl
    | flash =>
      unfold emitSignedGerberCmd
      change parseSignedGerberCmd ('X' :: ((emitIntAscii x ++ 'Y' :: (emitIntAscii y ++ ['D', '0', '3', '*', '\n'])) ++ rest)) =
        some (GerberSignedCmd.mk x y GerberSignedOp.flash, rest)
      rw [_root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
      change parseSignedGerberCmd ('X' :: (emitIntAscii x ++ ('Y' :: ((emitIntAscii y ++ ['D', '0', '3', '*', '\n']) ++ rest)))) =
        some (GerberSignedCmd.mk x y GerberSignedOp.flash, rest)
      rw [_root_.AxiomaticCircuits.shared_216_p187j_list_append_assoc]
      change (match parseIntAscii (emitIntAscii x ++ ('Y' :: (emitIntAscii y ++ ('D' :: '0' :: '3' :: '*' :: '\n' :: rest)))) with
              | some (x, 'Y' :: r1) =>
                match parseIntAscii r1 with
                | some (y, 'D' :: '0' :: '1' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.draw, r2)
                | some (y, 'D' :: '0' :: '2' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.move, r2)
                | some (y, 'D' :: '0' :: '3' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.flash, r2)
                | _ => none
              | _ => none) = some (GerberSignedCmd.mk x y GerberSignedOp.flash, rest)
      rw [parseIntAscii_emitIntAscii x ('Y' :: (emitIntAscii y ++ ('D' :: '0' :: '3' :: '*' :: '\n' :: rest))) (fun ch hc => by cases hc; rfl)]
      change (match parseIntAscii (emitIntAscii y ++ ('D' :: '0' :: '3' :: '*' :: '\n' :: rest)) with
              | some (y, 'D' :: '0' :: '1' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.draw, r2)
              | some (y, 'D' :: '0' :: '2' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.move, r2)
              | some (y, 'D' :: '0' :: '3' :: '*' :: '\n' :: r2) => some (GerberSignedCmd.mk x y GerberSignedOp.flash, r2)
              | _ => none) = some (GerberSignedCmd.mk x y GerberSignedOp.flash, rest)
      rw [parseIntAscii_emitIntAscii y ('D' :: '0' :: '3' :: '*' :: '\n' :: rest) (fun ch hc => by cases hc; rfl)]
      rfl

end AxiomaticCircuits



namespace AxiomaticCircuits
namespace VerifiedFoundry

/-! ============================================================================
    Pure Zero-Axiom Arithmetic, Bitfield & List Helpers
    (No `propext`, no `Quot.sound`, no `Classical.choice`, no `omega`, no `simp`)
    ============================================================================ -/








theorem shared_84_z_list_append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih => exact congrArg (List.cons x) ih

theorem shared_229_z_list_length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add ys.length).symm
  | cons x tl ih =>
    change (tl ++ ys).length + 1 = (tl.length + 1) + ys.length
    rw [ih, Nat.add_right_comm]



private theorem z_nat_eq_beq_eq {a b : Nat} (h : (a == b) = true) : a = b :=
  of_decide_eq_true (by exact h)

private theorem z_nat_eq_beq_refl (a : Nat) : (a == a) = true :=
  decide_eq_true rfl

theorem shared_642_z_nat_ne_beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  match hq : (a == b) with
  | false => rfl
  | true => False.elim (h (z_nat_eq_beq_eq hq))


private theorem z_list_nil_append {α : Type} (xs : List α) : [] ++ xs = xs := rfl

private theorem z_char_beq_eq {a b : Char} (h : (a == b) = true) : a = b :=
  of_decide_eq_true (by exact h)

private theorem z_char_beq_refl (a : Char) : (a == a) = true :=
  decide_eq_true rfl

/-- Zero-axiom Euclidean division/remainder for `d > 0` via fuel recursion. -/
private def edivModGo (fuel r d q : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (q, r)
  | f + 1 =>
    if r < d then (q, r)
    else edivModGo f (r - d) d (q + 1)

def ediv (n d : Nat) : Nat := (edivModGo n n d 0).1
def emod (n d : Nat) : Nat := (edivModGo n n d 0).2

private theorem edivModGo_spec (fuel r d q : Nat) (hd : 0 < d) (hf : r ≤ fuel) :
    let qr := edivModGo fuel r d q
    d * qr.1 + qr.2 = d * q + r ∧ qr.2 < d := by
  induction fuel generalizing r q with
  | zero =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hf
    rw [hr0]
    exact ⟨rfl, hd⟩
  | succ f ih =>
    unfold edivModGo
    cases hlt : decide (r < d) with
    | true =>
      have hr : r < d := of_decide_eq_true hlt
      rw [if_pos hr]
      exact ⟨rfl, hr⟩
    | false =>
      have hge : d ≤ r := Nat.le_of_not_lt (of_decide_eq_false hlt)
      have hstep : r - d ≤ f := by
        have h1 : (r - d) + d = r := _root_.AxiomaticCircuits.nat_sub_add_cancel hge
        have h2 : (r - d) + 1 ≤ (r - d) + d := Nat.add_le_add_left hd (r - d)
        rw [h1] at h2
        exact Nat.le_of_succ_le_succ (Nat.le_trans h2 hf)
      have hrec := ih (r - d) (q + 1) hstep
      have hif : (if r < d then (q, r) else edivModGo f (r - d) d (q + 1)) =
          edivModGo f (r - d) d (q + 1) := by
        rw [if_neg (of_decide_eq_false hlt)]
      rw [hif]
      refine ⟨?_, hrec.2⟩
      calc d * (edivModGo f (r - d) d (q + 1)).1 + (edivModGo f (r - d) d (q + 1)).2
          = d * (q + 1) + (r - d) := hrec.1
        _ = (d * q + d) + (r - d) := by rw [_root_.FieldLean.Core.uNat_mul_add, Nat.mul_one]
        _ = d * q + ((r - d) + d) := by rw [_root_.FieldLean.Core.uNat_add_assoc, _root_.FieldLean.Core.uNat_add_comm d (r - d)]
        _ = d * q + r := by rw [_root_.AxiomaticCircuits.nat_sub_add_cancel hge]

theorem ediv_mod_spec (n d : Nat) (hd : 0 < d) : d * ediv n d + emod n d = n := by
  have h := (edivModGo_spec n n d 0 hd (Nat.le_refl n)).1
  rw [Nat.mul_zero, Nat.zero_add] at h
  exact h

theorem emod_lt (n d : Nat) (hd : 0 < d) : emod n d < d :=
  (edivModGo_spec n n d 0 hd (Nat.le_refl n)).2

private theorem ediv_mod_unique (d q1 r1 q2 r2 : Nat)
    (hr1 : r1 < d) (hr2 : r2 < d)
    (heq : d * q1 + r1 = d * q2 + r2) : q1 = q2 ∧ r1 = r2 := by
  induction q1 generalizing q2 with
  | zero =>
    cases q2 with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add] at heq
      exact ⟨rfl, heq⟩
    | succ k =>
      rw [Nat.mul_zero, Nat.zero_add, _root_.FieldLean.Core.uNat_mul_add, Nat.mul_one, _root_.FieldLean.Core.uNat_add_assoc] at heq
      have hle : d ≤ r1 := heq ▸ Nat.le_trans (Nat.le_add_right d r2) (Nat.le_add_left _ (d * k))
      exact False.elim (Nat.lt_irrefl d (Nat.lt_of_le_of_lt hle hr1))
  | succ k ih =>
    cases q2 with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, _root_.FieldLean.Core.uNat_mul_add, Nat.mul_one, _root_.FieldLean.Core.uNat_add_assoc] at heq
      have hle : d ≤ r2 := heq.symm ▸ Nat.le_trans (Nat.le_add_right d r1) (Nat.le_add_left _ (d * k))
      exact False.elim (Nat.lt_irrefl d (Nat.lt_of_le_of_lt hle hr2))
    | succ m =>
      have hrew : (d * k + r1) + d = (d * m + r2) + d := by
        calc (d * k + r1) + d = d * k + (d + r1) := by rw [_root_.FieldLean.Core.uNat_add_assoc, _root_.FieldLean.Core.uNat_add_comm r1 d]
          _ = (d * k + d) + r1 := by rw [← _root_.FieldLean.Core.uNat_add_assoc]
          _ = d * (k + 1) + r1 := by rw [_root_.FieldLean.Core.uNat_mul_add, Nat.mul_one]
          _ = d * (m + 1) + r2 := heq
          _ = (d * m + d) + r2 := by rw [_root_.FieldLean.Core.uNat_mul_add, Nat.mul_one]
          _ = d * m + (d + r2) := by rw [_root_.FieldLean.Core.uNat_add_assoc]
          _ = (d * m + r2) + d := by rw [_root_.FieldLean.Core.uNat_add_comm d r2, ← _root_.FieldLean.Core.uNat_add_assoc]
      have hcancel : d * k + r1 = d * m + r2 := _root_.AxiomaticCircuits.shared_983_z_add_right_cancel hrew
      have ⟨hq, hr⟩ := ih m hcancel
      exact ⟨congrArg Nat.succ hq, hr⟩

theorem ediv_add_mul (d q r : Nat) (hd : 0 < d) (hr : r < d) :
    ediv (d * q + r) d = q :=
  (ediv_mod_unique d (ediv (d * q + r) d) (emod (d * q + r) d) q r
    (emod_lt _ d hd) hr (ediv_mod_spec _ d hd)).1

theorem emod_add_mul (d q r : Nat) (hd : 0 < d) (hr : r < d) :
    emod (d * q + r) d = r :=
  (ediv_mod_unique d (ediv (d * q + r) d) (emod (d * q + r) d) q r
    (emod_lt _ d hd) hr (ediv_mod_spec _ d hd)).2

theorem emod_eq_of_lt (n d : Nat) (h : n < d) : emod n d = n := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  have := emod_add_mul d 0 n hd h
  rw [Nat.mul_zero, Nat.zero_add] at this
  exact this

private theorem ediv_eq_of_one (n : Nat) : ediv n 1 = n := by
  have := ediv_add_mul 1 n 0 (by decide) (by decide)
  rw [Nat.one_mul, Nat.add_zero] at this
  exact this

private theorem ediv_lt_of_lt_mul (n d k : Nat) (hd : 0 < d) (h : n < d * k) :
    ediv n d < k := by
  cases Nat.lt_or_ge (ediv n d) k with
  | inl hlt => exact hlt
  | inr hge =>
    have hm : d * k ≤ d * ediv n d := Nat.mul_le_mul_left d hge
    have hs := ediv_mod_spec n d hd
    have hle : d * k ≤ n := by
      rw [← hs]
      exact Nat.le_trans hm (Nat.le_add_right (d * ediv n d) (emod n d))
    exact False.elim (Nat.lt_irrefl n (Nat.lt_of_lt_of_le h hle))


/-! ============================================================================
    1. Zero-Axiom Byte Helper & Complete GDSII v6.0 Stream Compiler / Parser
    ============================================================================ -/

/-- Zero-axiom `UInt8` constructor reusing `AxiomaticCircuits.mkU8` (NEVER `UInt8.ofNat`!). -/
def byteToUInt8 (b : Nat) : UInt8 := AxiomaticCircuits.mkU8 b

/-- Convert a raw GDSII `List UInt8` stream into byte naturals for verified parsing. -/
def bytesToNats (bs : List UInt8) : List Nat := bs.map UInt8.toNat

def encodeU16BE (n : Nat) : List Nat := [ediv n 256, emod n 256]

def decodeU16BE : List Nat → Option (Nat × List Nat)
  | b0 :: b1 :: rest => some (b0 * 256 + b1, rest)
  | _ => none

private theorem decodeU16BE_encodeU16BE (n : Nat) (rest : List Nat) :
    decodeU16BE (encodeU16BE n ++ rest) = some (n, rest) := by
  unfold encodeU16BE decodeU16BE
  change some (ediv n 256 * 256 + emod n 256, rest) = some (n, rest)
  rw [_root_.FieldLean.Core.shared_510_uNat_mul_comm_aux (ediv n 256) 256, ediv_mod_spec n 256 (by decide)]

def encodeU32BE (n : Nat) : List Nat :=
  encodeU16BE (ediv n 65536) ++ encodeU16BE (emod n 65536)

def decodeU32BE (bs : List Nat) : Option (Nat × List Nat) :=
  match decodeU16BE bs with
  | some (hi, r1) =>
    match decodeU16BE r1 with
    | some (lo, r2) => some (hi * 65536 + lo, r2)
    | none => none
  | none => none

theorem shared_996_decodeU32BE_encodeU32BE (n : Nat) (rest : List Nat) :
    decodeU32BE (encodeU32BE n ++ rest) = some (n, rest) := by
  unfold encodeU32BE decodeU32BE
  rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc, decodeU16BE_encodeU16BE]
  dsimp only
  rw [decodeU16BE_encodeU16BE]
  dsimp only
  rw [_root_.FieldLean.Core.shared_510_uNat_mul_comm_aux (ediv n 65536) 65536, ediv_mod_spec n 65536 (by decide)]

private def encodeAsciiChars (cs : List Char) : List Nat := cs.map Char.toNat

private def takeN {α : Type} : Nat → List α → Option (List α × List α)
  | 0, xs => some ([], xs)
  | _ + 1, [] => none
  | n + 1, x :: xs =>
    match takeN n xs with
    | some (pre, rest) => some (x :: pre, rest)
    | none => none

private theorem takeN_append {α : Type} (xs rest : List α) :
    takeN xs.length (xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    change (match takeN tl.length (tl ++ rest) with
            | some (pre, r) => some (x :: pre, r)
            | none => none) = some (x :: tl, rest)
    rw [ih]

private def expectBytes : List Nat → List Nat → Option (List Nat)
  | [], rest => some rest
  | _ :: _, [] => none
  | p :: ps, x :: xs => if p == x then expectBytes ps xs else none

private theorem expectBytes_append (pre rest : List Nat) :
    expectBytes pre (pre ++ rest) = some rest := by
  induction pre with
  | nil => rfl
  | cons p ps ih =>
    change (if p == p then expectBytes ps (ps ++ rest) else none) = some rest
    rw [z_nat_eq_beq_refl p]
    exact ih

/-- 2D axis-aligned physical rectangle in GDSII layout database units (`nm`). -/
structure PlacedRect where
  layer    : Nat
  datatype : Nat
  netId    : Nat
  xLo      : Nat
  yLo      : Nat
  xHi      : Nat
  yHi      : Nat
deriving Repr, DecidableEq

/-- Complete GDSII v6.0 structure specification (`BGNSTR` .. `ENDSTR`). -/
structure GdsStructureSpec where
  name  : List Char
  rects : List PlacedRect
deriving Repr, DecidableEq

/-- Complete GDSII v6.0 library stream specification (`HEADER` .. `ENDLIB`). -/
structure GdsLibrarySpec where
  libName    : List Char
  structures : List GdsStructureSpec
deriving Repr, DecidableEq

-- Canonical GDSII v6.0 record opcodes & framing (IBM excess-64 `GdsReal8` 1e-3 user / 1e-9 meter units)
private def gdsHeaderRec : List Nat := [0x00, 0x06, 0x00, 0x02, 0x02, 0x58]
private def gdsBgnLibRec : List Nat := [0x00, 0x1C, 0x01, 0x02] ++ List.replicate 24 0
private def gdsUnitsRec  : List Nat :=
  [0x00, 0x14, 0x03, 0x05,
   0x3E, 0x41, 0x89, 0x37, 0x4B, 0xC6, 0xA7, 0xEF,
   0x39, 0x44, 0xB8, 0x2F, 0xA0, 0x9B, 0x5A, 0x51]
private def gdsBgnStrRec : List Nat := [0x00, 0x1C, 0x05, 0x02] ++ List.replicate 24 0
private def gdsBoundaryRec : List Nat := [0x00, 0x04, 0x08, 0x00]
private def gdsEndElRec  : List Nat := [0x00, 0x04, 0x11, 0x00]
private def gdsEndStrRec : List Nat := [0x00, 0x04, 0x07, 0x00]
private def gdsEndLibRec : List Nat := [0x00, 0x04, 0x04, 0x00]

private def encodeGdsStringRec (recType : List Nat) (cs : List Char) : List Nat :=
  encodeU16BE (4 + cs.length) ++ recType ++ encodeAsciiChars cs

private def decodeGdsStringRec (recType : List Nat) (bs : List Nat) : Option (List Char × List Nat) :=
  match decodeU16BE bs with
  | some (totalLen, r1) =>
    if totalLen < 4 then none
    else
      match expectBytes recType r1 with
      | some r2 =>
        match takeN (totalLen - 4) r2 with
        | some (raw, r3) => some (raw.map Char.ofNat, r3)
        | none => none
      | none => none
  | none => none

theorem shared_913_map_charOfNat_toNat (cs : List Char) :
    (cs.map Char.toNat).map Char.ofNat = cs := by
  induction cs with
  | nil => rfl
  | cons c tl ih =>
    change Char.ofNat c.toNat :: (tl.map Char.toNat).map Char.ofNat = c :: tl
    rw [Char.ofNat_toNat, ih]

theorem shared_457_map_charToNat_len : ∀ (xs : List Char), (xs.map Char.toNat).length = xs.length
  | [] => rfl
  | _ :: tl => congrArg Nat.succ (shared_457_map_charToNat_len tl)
theorem shared_461_z_four_add_sub_four : ∀ (n : Nat), (4 + n) - 4 = n
  | 0 => rfl
  | k + 1 => by
    have h1 : 4 + (k + 1) = (k + 1) + 4 := Nat.add_comm 4 (k + 1)
    rw [h1]
    rfl


private theorem decodeGdsStringRec_encode (recType : List Nat) (cs : List Char) (rest : List Nat) :
    decodeGdsStringRec recType (encodeGdsStringRec recType cs ++ rest) = some (cs, rest) := by
  unfold encodeGdsStringRec decodeGdsStringRec encodeAsciiChars
  rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc, _root_.AxiomaticCircuits.shared_809_list_append_assoc, decodeU16BE_encodeU16BE]
  dsimp only
  have hnotlt : ¬ (4 + cs.length < 4) := Nat.not_lt_of_ge (Nat.le_add_right 4 cs.length)
  have hsub : (4 + cs.length) - 4 = cs.length := _root_.AxiomaticCircuits.VerifiedFoundry.shared_461_z_four_add_sub_four cs.length
  rw [if_neg hnotlt, hsub, expectBytes_append]
  dsimp only
  rw [← _root_.AxiomaticCircuits.VerifiedFoundry.shared_457_map_charToNat_len cs, takeN_append]
  dsimp only
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_913_map_charOfNat_toNat]

/-- Encode a single closed 5-point `BOUNDARY` rectangle using spec-compliant GDSII v6.0 records:
    `BOUNDARY` (`0x0004 0x0800`), 6-byte `LAYER` (`0x0006 0x0D02`), 6-byte `DATATYPE` (`0x0006 0x0E02`),
    44-byte 5-point closed `XY` (`0x002C 0x1003`), 8-byte `PLEX` (`0x0008 0x2F03`) carrying `netId`,
    and `ENDEL` (`0x0004 0x1100`). -/
def encodeGdsRect (r : PlacedRect) : List Nat :=
  gdsBoundaryRec ++
  [0x00, 0x06, 0x0D, 0x02] ++ encodeU16BE r.layer ++
  [0x00, 0x06, 0x0E, 0x02] ++ encodeU16BE r.datatype ++
  [0x00, 0x2C, 0x10, 0x03] ++
  encodeU32BE r.xLo ++ encodeU32BE r.yLo ++
  encodeU32BE r.xHi ++ encodeU32BE r.yLo ++
  encodeU32BE r.xHi ++ encodeU32BE r.yHi ++
  encodeU32BE r.xLo ++ encodeU32BE r.yHi ++
  encodeU32BE r.xLo ++ encodeU32BE r.yLo ++
  [0x00, 0x08, 0x2F, 0x03] ++ encodeU32BE r.netId ++
  gdsEndElRec

private def decodeU32Pair (bs : List Nat) : Option (Nat × Nat × List Nat) :=
  match decodeU32BE bs with
  | none => none
  | some (x, r1) =>
    match decodeU32BE r1 with
    | none => none
    | some (y, r2) => some (x, y, r2)

private theorem decodeU32Pair_encode (x y : Nat) (rest : List Nat) :
    decodeU32Pair (encodeU32BE x ++ (encodeU32BE y ++ rest)) = some (x, y, rest) := by
  unfold decodeU32Pair
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_996_decodeU32BE_encodeU32BE]; dsimp only
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_996_decodeU32BE_encodeU32BE]

def decodeGdsRect (bs : List Nat) : Option (PlacedRect × List Nat) :=
  match expectBytes gdsBoundaryRec bs with
  | none => none
  | some r0 =>
    match expectBytes [0x00, 0x06, 0x0D, 0x02] r0 with
    | none => none
    | some r1 =>
      match decodeU16BE r1 with
      | none => none
      | some (layer, r2) =>
        match expectBytes [0x00, 0x06, 0x0E, 0x02] r2 with
        | none => none
        | some r3 =>
          match decodeU16BE r3 with
          | none => none
          | some (dtype, r4) =>
            match expectBytes [0x00, 0x2C, 0x10, 0x03] r4 with
            | none => none
            | some r5 =>
              match decodeU32Pair r5 with
              | none => none
              | some (x0, y0, r6) =>
                match decodeU32Pair r6 with
                | none => none
                | some (x1, y1, r7) =>
                  match decodeU32Pair r7 with
                  | none => none
                  | some (x2, y2, r8) =>
                    match decodeU32Pair r8 with
                    | none => none
                    | some (x3, y3, r9) =>
                      match decodeU32Pair r9 with
                      | none => none
                      | some (x4, y4, r10) =>
                        match expectBytes [0x00, 0x08, 0x2F, 0x03] r10 with
                        | none => none
                        | some r11 =>
                          match decodeU32BE r11 with
                          | none => none
                          | some (nid, r12) =>
                            match expectBytes gdsEndElRec r12 with
                            | none => none
                            | some rest =>
                              if (x0 == x4) && (y0 == y4) && (y0 == y1) &&
                                 (x1 == x2) && (y2 == y3) && (x3 == x0) then
                                some ({ layer := layer, datatype := dtype, netId := nid,
                                        xLo := x0, yLo := y0, xHi := x1, yHi := y2 }, rest)
                              else none

/-- Malformed 5-point `BOUNDARY` records whose closing vertex `(x4, y4)` fails to return
    to `(x0, y0)` are strictly rejected (`none`) by `decodeGdsRect`. -/
theorem decodeGdsRect_rejects_unclosed_xy
    (layer dtype nid x0 y0 x1 y2 x4 y4 : Nat) (rest : List Nat)
    (hunclosed : x0 ≠ x4) :
    decodeGdsRect
      (gdsBoundaryRec ++
       ([0x00, 0x06, 0x0D, 0x02] ++ (encodeU16BE layer ++
       ([0x00, 0x06, 0x0E, 0x02] ++ (encodeU16BE dtype ++
       ([0x00, 0x2C, 0x10, 0x03] ++
       (encodeU32BE x0 ++ (encodeU32BE y0 ++
       (encodeU32BE x1 ++ (encodeU32BE y0 ++
       (encodeU32BE x1 ++ (encodeU32BE y2 ++
       (encodeU32BE x0 ++ (encodeU32BE y2 ++
       (encodeU32BE x4 ++ (encodeU32BE y4 ++
       ([0x00, 0x08, 0x2F, 0x03] ++ (encodeU32BE nid ++
       (gdsEndElRec ++ rest))))))))))))))))))) = none := by
  unfold decodeGdsRect
  rw [expectBytes_append]; dsimp only
  rw [expectBytes_append]; dsimp only
  rw [decodeU16BE_encodeU16BE]; dsimp only
  rw [expectBytes_append]; dsimp only
  rw [decodeU16BE_encodeU16BE]; dsimp only
  rw [expectBytes_append]; dsimp only
  rw [decodeU32Pair_encode]; dsimp only
  rw [decodeU32Pair_encode]; dsimp only
  rw [decodeU32Pair_encode]; dsimp only
  rw [decodeU32Pair_encode]; dsimp only
  rw [decodeU32Pair_encode]; dsimp only
  rw [expectBytes_append]; dsimp only
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_996_decodeU32BE_encodeU32BE]; dsimp only
  rw [expectBytes_append]; dsimp only
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false hunclosed]
  rfl

private theorem decodeGdsRect_encode (r : PlacedRect) (rest : List Nat) :
    decodeGdsRect (encodeGdsRect r ++ rest) = some (r, rest) := by
  unfold encodeGdsRect decodeGdsRect
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rw [expectBytes_append]; dsimp only
  rw [expectBytes_append]; dsimp only
  rw [decodeU16BE_encodeU16BE]; dsimp only
  rw [expectBytes_append]; dsimp only
  rw [decodeU16BE_encodeU16BE]; dsimp only
  rw [expectBytes_append]; dsimp only
  rw [decodeU32Pair_encode]; dsimp only
  rw [decodeU32Pair_encode]; dsimp only
  rw [decodeU32Pair_encode]; dsimp only
  rw [decodeU32Pair_encode]; dsimp only
  rw [decodeU32Pair_encode]; dsimp only
  rw [expectBytes_append]; dsimp only
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_996_decodeU32BE_encodeU32BE]; dsimp only
  rw [expectBytes_append]; dsimp only
  rw [z_nat_eq_beq_refl r.xLo, z_nat_eq_beq_refl r.yLo, z_nat_eq_beq_refl r.xHi,
      z_nat_eq_beq_refl r.yHi]
  rfl

private def encodeGdsRects : List PlacedRect → List Nat
  | [] => []
  | r :: rs => encodeGdsRect r ++ encodeGdsRects rs

private def decodeGdsRectsUntilEndStr : Nat → List Nat → Option (List PlacedRect × List Nat)
  | 0, _ => none
  | fuel + 1, bs =>
    match expectBytes gdsEndStrRec bs with
    | some rest => some ([], rest)
    | none =>
      match decodeGdsRect bs with
      | some (r, r1) =>
        match decodeGdsRectsUntilEndStr fuel r1 with
        | some (rs, rest) => some (r :: rs, rest)
        | none => none
      | none => none

private theorem encodeGdsRect_head_not_endStr (r : PlacedRect) (tail : List Nat) :
    expectBytes gdsEndStrRec (encodeGdsRect r ++ tail) = none := by
  unfold encodeGdsRect gdsBoundaryRec gdsEndStrRec
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rfl

private theorem encodeGdsRect_pos_len (r : PlacedRect) : 1 ≤ (encodeGdsRect r).length := by
  unfold encodeGdsRect gdsBoundaryRec
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  change 1 ≤ (0x00 :: _).length
  exact Nat.succ_le_succ (Nat.zero_le _)

private theorem encodeGdsRects_len_ge (rs : List PlacedRect) :
    rs.length ≤ (encodeGdsRects rs).length := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r tl ih =>
    change tl.length + 1 ≤ (encodeGdsRect r ++ encodeGdsRects tl).length
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append, Nat.add_comm tl.length 1]
    exact Nat.add_le_add (encodeGdsRect_pos_len r) ih

private theorem decodeGdsRectsUntilEndStr_step (f : Nat) (bs : List Nat) :
    decodeGdsRectsUntilEndStr (f + 1) bs =
    match expectBytes gdsEndStrRec bs with
    | some rest => some ([], rest)
    | none =>
      match decodeGdsRect bs with
      | some (r, r1) =>
        match decodeGdsRectsUntilEndStr f r1 with
        | some (rs, rest) => some (r :: rs, rest)
        | none => none
      | none => none := rfl

private theorem encodeGdsRects_nil : encodeGdsRects [] = [] := rfl
private theorem encodeGdsRects_cons (r : PlacedRect) (tl : List PlacedRect) :
    encodeGdsRects (r :: tl) = encodeGdsRect r ++ encodeGdsRects tl := rfl

private theorem decodeGdsRectsUntilEndStr_encode (rs : List PlacedRect) :
    ∀ (fuel : Nat) (rest : List Nat),
      rs.length < fuel →
      decodeGdsRectsUntilEndStr fuel (encodeGdsRects rs ++ (gdsEndStrRec ++ rest)) = some (rs, rest) := by
  induction rs with
  | nil =>
    intro fuel rest hlt
    cases fuel with
    | zero => nomatch hlt
    | succ f =>
      change decodeGdsRectsUntilEndStr (f + 1) (gdsEndStrRec ++ rest) = some ([], rest)
      rw [decodeGdsRectsUntilEndStr_step, expectBytes_append]
  | cons r tl ih =>
    intro fuel rest hlt
    cases fuel with
    | zero => nomatch hlt
    | succ f =>
      have htl : tl.length < f := Nat.lt_of_succ_lt_succ hlt
      rw [encodeGdsRects_cons, _root_.AxiomaticCircuits.shared_809_list_append_assoc, decodeGdsRectsUntilEndStr_step,
          encodeGdsRect_head_not_endStr]
      dsimp only
      rw [decodeGdsRect_encode]
      dsimp only
      rw [ih f rest htl]

def encodeGdsStruct (s : GdsStructureSpec) : List Nat :=
  gdsBgnStrRec ++
  encodeGdsStringRec [0x06, 0x06] s.name ++
  encodeGdsRects s.rects ++
  gdsEndStrRec

def decodeGdsStruct (bs : List Nat) : Option (GdsStructureSpec × List Nat) :=
  match expectBytes gdsBgnStrRec bs with
  | none => none
  | some r0 =>
    match decodeGdsStringRec [0x06, 0x06] r0 with
    | none => none
    | some (nm, r1) =>
      match decodeGdsRectsUntilEndStr (r1.length + 1) r1 with
      | none => none
      | some (rects, rest) => some ({ name := nm, rects := rects }, rest)

private theorem decodeGdsStruct_encode (s : GdsStructureSpec) (rest : List Nat) :
    decodeGdsStruct (encodeGdsStruct s ++ rest) = some (s, rest) := by
  unfold encodeGdsStruct decodeGdsStruct
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rw [expectBytes_append]; dsimp only
  rw [decodeGdsStringRec_encode]; dsimp only
  have hfuel : s.rects.length < (encodeGdsRects s.rects ++ (gdsEndStrRec ++ rest)).length + 1 := by
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append]
    exact Nat.lt_succ_of_le (Nat.le_trans (encodeGdsRects_len_ge s.rects) (Nat.le_add_right _ _))
  rw [decodeGdsRectsUntilEndStr_encode s.rects _ rest hfuel]

private def encodeGdsStructs : List GdsStructureSpec → List Nat
  | [] => []
  | s :: ss => encodeGdsStruct s ++ encodeGdsStructs ss

private def decodeGdsStructsUntilEndLib : Nat → List Nat → Option (List GdsStructureSpec × List Nat)
  | 0, _ => none
  | fuel + 1, bs =>
    match expectBytes gdsEndLibRec bs with
    | some rest => some ([], rest)
    | none =>
      match decodeGdsStruct bs with
      | some (s, r1) =>
        match decodeGdsStructsUntilEndLib fuel r1 with
        | some (ss, rest) => some (s :: ss, rest)
        | none => none
      | none => none

private theorem encodeGdsStruct_head_not_endLib (s : GdsStructureSpec) (tail : List Nat) :
    expectBytes gdsEndLibRec (encodeGdsStruct s ++ tail) = none := by
  unfold encodeGdsStruct gdsBgnStrRec gdsEndLibRec
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rfl

private theorem encodeGdsStruct_pos_len (s : GdsStructureSpec) : 1 ≤ (encodeGdsStruct s).length := by
  unfold encodeGdsStruct gdsBgnStrRec
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  change 1 ≤ (0x00 :: _).length
  exact Nat.succ_le_succ (Nat.zero_le _)

private theorem encodeGdsStructs_len_ge (ss : List GdsStructureSpec) :
    ss.length ≤ (encodeGdsStructs ss).length := by
  induction ss with
  | nil => exact Nat.le_refl 0
  | cons s tl ih =>
    change tl.length + 1 ≤ (encodeGdsStruct s ++ encodeGdsStructs tl).length
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append, Nat.add_comm tl.length 1]
    exact Nat.add_le_add (encodeGdsStruct_pos_len s) ih

private theorem decodeGdsStructsUntilEndLib_step (f : Nat) (bs : List Nat) :
    decodeGdsStructsUntilEndLib (f + 1) bs =
    match expectBytes gdsEndLibRec bs with
    | some rest => some ([], rest)
    | none =>
      match decodeGdsStruct bs with
      | some (s, r1) =>
        match decodeGdsStructsUntilEndLib f r1 with
        | some (ss, rest) => some (s :: ss, rest)
        | none => none
      | none => none := rfl

private theorem encodeGdsStructs_nil : encodeGdsStructs [] = [] := rfl
private theorem encodeGdsStructs_cons (s : GdsStructureSpec) (tl : List GdsStructureSpec) :
    encodeGdsStructs (s :: tl) = encodeGdsStruct s ++ encodeGdsStructs tl := rfl

private theorem decodeGdsStructsUntilEndLib_encode (ss : List GdsStructureSpec) :
    ∀ (fuel : Nat) (rest : List Nat),
      ss.length < fuel →
      decodeGdsStructsUntilEndLib fuel (encodeGdsStructs ss ++ (gdsEndLibRec ++ rest)) = some (ss, rest) := by
  induction ss with
  | nil =>
    intro fuel rest hlt
    cases fuel with
    | zero => nomatch hlt
    | succ f =>
      change decodeGdsStructsUntilEndLib (f + 1) (gdsEndLibRec ++ rest) = some ([], rest)
      rw [decodeGdsStructsUntilEndLib_step, expectBytes_append]
  | cons s tl ih =>
    intro fuel rest hlt
    cases fuel with
    | zero => nomatch hlt
    | succ f =>
      have htl : tl.length < f := Nat.lt_of_succ_lt_succ hlt
      rw [encodeGdsStructs_cons, _root_.AxiomaticCircuits.shared_809_list_append_assoc, decodeGdsStructsUntilEndLib_step,
          encodeGdsStruct_head_not_endLib]
      dsimp only
      rw [decodeGdsStruct_encode]
      dsimp only
      rw [ih f rest htl]

/-- Compile a complete GDSII v6.0 library specification to a pure tag-delimited byte-list stream
    starting with `HEADER` (`0x00 0x06 0x00 0x02`) and ending with `ENDLIB` (`0x00 0x04 0x04 0x00`)
    with zero un-headered count fields. -/
def compileLayoutToGdsiiBytes (lib : GdsLibrarySpec) : List Nat :=
  gdsHeaderRec ++
  gdsBgnLibRec ++
  encodeGdsStringRec [0x02, 0x06] lib.libName ++
  gdsUnitsRec ++
  encodeGdsStructs lib.structures ++
  gdsEndLibRec

/-- Executable zero-axiom `List UInt8` GDSII v6.0 stream emitter. -/
def compileLayoutToGdsiiStream (lib : GdsLibrarySpec) : List UInt8 :=
  (compileLayoutToGdsiiBytes lib).map byteToUInt8

/-- Total tag-delimited parser for complete GDSII v6.0 library byte streams. -/
def parseGdsiiBytes (bs : List Nat) : Option GdsLibrarySpec :=
  match expectBytes gdsHeaderRec bs with
  | none => none
  | some r0 =>
    match expectBytes gdsBgnLibRec r0 with
    | none => none
    | some r1 =>
      match decodeGdsStringRec [0x02, 0x06] r1 with
      | none => none
      | some (libNm, r2) =>
        match expectBytes gdsUnitsRec r2 with
        | none => none
        | some r3 =>
          match decodeGdsStructsUntilEndLib (r3.length + 1) r3 with
          | some (structs, []) => some { libName := libNm, structures := structs }
          | _ => none

/-- **Whole-Stream GDSII v6.0 Binary Round-Trip Theorem** (100% zero-axiom). -/
theorem gdsii_bytes_roundtrip (lib : GdsLibrarySpec) :
    parseGdsiiBytes (compileLayoutToGdsiiBytes lib) = some lib := by
  unfold compileLayoutToGdsiiBytes parseGdsiiBytes
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rw [expectBytes_append]; dsimp only
  rw [expectBytes_append]; dsimp only
  rw [decodeGdsStringRec_encode]; dsimp only
  rw [expectBytes_append]; dsimp only
  have hnil : encodeGdsStructs lib.structures ++ gdsEndLibRec =
      encodeGdsStructs lib.structures ++ (gdsEndLibRec ++ []) := by
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_84_z_list_append_nil]
  rw [hnil]
  have hfuel : lib.structures.length <
      (encodeGdsStructs lib.structures ++ (gdsEndLibRec ++ [])).length + 1 := by
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append]
    exact Nat.lt_succ_of_le (Nat.le_trans (encodeGdsStructs_len_ge lib.structures) (Nat.le_add_right _ _))
  rw [decodeGdsStructsUntilEndLib_encode lib.structures _ [] hfuel]

/-! ============================================================================
    2. Complete RS-274X Gerber File Compiler, Parser & Round-Trip Theorem
    ============================================================================ -/

inductive GerberShape where
  | circle (diam : Nat)
  | rect (w h : Nat)
deriving Repr, DecidableEq

structure GerberAperture where
  dcode : Nat
  shape : GerberShape
deriving Repr, DecidableEq

inductive GerberCmd where
  | selectAperture (d : Nat)
  | moveTo (x y : Nat)
  | drawTo (x y : Nat)
  | flashAt (x y : Nat)
deriving Repr, DecidableEq

structure GerberDoc where
  apertures : List GerberAperture
  cmds      : List GerberCmd
deriving Repr, DecidableEq


private def emitNatRevGo (fuel n : Nat) (acc : List Char) : List Char :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    let q := ediv n 10
    let r := emod n 10
    if q == 0 then _root_.AxiomaticCircuits.digitToChar r :: acc
    else emitNatRevGo f q (_root_.AxiomaticCircuits.digitToChar r :: acc)

private def emitNatCs (n : Nat) : List Char :=
  emitNatRevGo (n + 1) n []

private def parseNatAcc (acc : Nat) : List Char → Option (Nat × List Char)
  | [] => some (acc, [])
  | c :: cs =>
    match _root_.AxiomaticCircuits.charToDigit? c with
    | some d => parseNatAcc (acc * 10 + d) cs
    | none => some (acc, c :: cs)

private def parseNatCs (cs : List Char) : Option (Nat × List Char) :=
  match cs with
  | [] => none
  | c :: rest =>
    match _root_.AxiomaticCircuits.charToDigit? c with
    | some d => parseNatAcc d rest
    | none => none

private theorem parseNatAcc_digits_append (ds : List Nat) (acc : Nat) (rest : List Char)
    (hds : ∀ d, d ∈ ds → d < 10)
    (hstop : match rest with | [] => True | c :: _ => _root_.AxiomaticCircuits.charToDigit? c = none) :
    parseNatAcc acc (ds.map _root_.AxiomaticCircuits.digitToChar ++ rest) =
      some (ds.foldl (fun a d => a * 10 + d) acc, rest) := by
  induction ds generalizing acc with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      change (match _root_.AxiomaticCircuits.charToDigit? c with
        | some d => parseNatAcc (acc * 10 + d) cs
        | none => some (acc, c :: cs)) = some (acc, c :: cs)
      rw [hstop]
  | cons d tl ih =>
    have hd : d < 10 := hds d (List.Mem.head _)
    change (match _root_.AxiomaticCircuits.charToDigit? (_root_.AxiomaticCircuits.digitToChar d) with
      | some d' => parseNatAcc (acc * 10 + d') (tl.map _root_.AxiomaticCircuits.digitToChar ++ rest)
      | none => some (acc, _root_.AxiomaticCircuits.digitToChar d :: (tl.map _root_.AxiomaticCircuits.digitToChar ++ rest))) =
      some (tl.foldl (fun a d => a * 10 + d) (acc * 10 + d), rest)
    rw [_root_.AxiomaticCircuits.charToDigit?_digitToChar d hd]
    exact ih (acc * 10 + d) (fun x hx => hds x (List.Mem.tail _ hx))

private def emitNatDigits (fuel n : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    let q := ediv n 10
    let r := emod n 10
    if q == 0 then r :: acc
    else emitNatDigits f q (r :: acc)

private theorem emitNatRevGo_eq_map (fuel n : Nat) (acc : List Nat) :
    emitNatRevGo fuel n (acc.map _root_.AxiomaticCircuits.digitToChar) = (emitNatDigits fuel n acc).map _root_.AxiomaticCircuits.digitToChar := by
  induction fuel generalizing n acc with
  | zero => rfl
  | succ f ih =>
    unfold emitNatRevGo emitNatDigits
    dsimp only
    cases hq : (ediv n 10 == 0) with
    | true => rfl
    | false => exact ih (ediv n 10) (emod n 10 :: acc)

private theorem emitNatDigits_lt10 (fuel n : Nat) (acc : List Nat)
    (hacc : ∀ d, d ∈ acc → d < 10) (d : Nat)
    (hd : d ∈ emitNatDigits fuel n acc) : d < 10 := by
  induction fuel generalizing n acc with
  | zero => exact hacc d hd
  | succ f ih =>
    unfold emitNatDigits at hd
    dsimp only at hd
    cases hq : (ediv n 10 == 0) with
    | true =>
      rw [hq, if_pos rfl] at hd
      cases hd with
      | head => exact emod_lt n 10 (by decide)
      | tail _ htl => exact hacc d htl
    | false =>
      rw [hq, if_neg (fun h => nomatch h)] at hd
      exact ih (ediv n 10) (emod n 10 :: acc) (fun x hx => by
        cases hx with
        | head => exact emod_lt n 10 (by decide)
        | tail _ htl => exact hacc x htl) hd

private theorem emitNatDigits_foldl (fuel n : Nat) (acc : List Nat) (hf : n < fuel) :
    (emitNatDigits fuel n acc).foldl (fun a d => a * 10 + d) 0 =
      acc.foldl (fun a d => a * 10 + d) n := by
  induction fuel generalizing n acc with
  | zero => exact False.elim (Nat.not_lt_zero n hf)
  | succ f ih =>
    unfold emitNatDigits
    dsimp only
    cases hq : (ediv n 10 == 0) with
    | true =>
      rw [if_pos rfl]
      have hq0 : ediv n 10 = 0 := z_nat_eq_beq_eq hq
      have hs := ediv_mod_spec n 10 (by decide)
      rw [hq0, Nat.mul_zero, Nat.zero_add] at hs
      change acc.foldl (fun a d => a * 10 + d) (0 * 10 + emod n 10) = acc.foldl (fun a d => a * 10 + d) n
      rw [Nat.zero_mul, Nat.zero_add, hs]
    | false =>
      rw [if_neg (by intro h; cases h)]
      have hq_ne : ediv n 10 ≠ 0 := fun h => by rw [h] at hq; cases hq
      have hq_pos : 0 < ediv n 10 := Nat.pos_of_ne_zero hq_ne
      have hq_lt : ediv n 10 < f := by
        have hstep : ediv n 10 < n := by
          have hs := ediv_mod_spec n 10 (by decide)
          have h2 : ediv n 10 < 10 * ediv n 10 := by
            have : ediv n 10 * 1 < ediv n 10 * 10 :=
              Nat.mul_lt_mul_of_pos_left (by decide) hq_pos
            rw [Nat.mul_one, _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux] at this
            exact this
          have hle : 10 * ediv n 10 ≤ 10 * ediv n 10 + emod n 10 :=
            Nat.le_add_right (10 * ediv n 10) (emod n 10)
          rw [hs] at hle
          exact Nat.lt_of_lt_of_le h2 hle
        exact Nat.lt_of_lt_of_le hstep (Nat.le_of_lt_succ hf)
      have hrec := ih (ediv n 10) (emod n 10 :: acc) hq_lt
      rw [hrec]
      change acc.foldl (fun a d => a * 10 + d) (ediv n 10 * 10 + emod n 10) =
        acc.foldl (fun a d => a * 10 + d) n
      rw [_root_.FieldLean.Core.shared_510_uNat_mul_comm_aux (ediv n 10) 10, ediv_mod_spec n 10 (by decide)]

private theorem parseNatCs_emitNatCs (n : Nat) (rest : List Char)
    (hstop : match rest with | [] => True | c :: _ => _root_.AxiomaticCircuits.charToDigit? c = none) :
    parseNatCs (emitNatCs n ++ rest) = some (n, rest) := by
  unfold emitNatCs
  have heq : emitNatRevGo (n + 1) n [] = (emitNatDigits (n + 1) n []).map _root_.AxiomaticCircuits.digitToChar :=
    emitNatRevGo_eq_map (n + 1) n []
  rw [heq]
  have hlt : ∀ d, d ∈ emitNatDigits (n + 1) n [] → d < 10 :=
    emitNatDigits_lt10 (n + 1) n [] (fun _ h => nomatch h)
  have hfold : (emitNatDigits (n + 1) n []).foldl (fun a d => a * 10 + d) 0 = n :=
    emitNatDigits_foldl (n + 1) n [] (Nat.lt_succ_self n)
  cases hds : emitNatDigits (n + 1) n [] with
  | nil =>
    have hne : ∀ (fuel m : Nat) (acc : List Nat), acc ≠ [] → emitNatDigits fuel m acc ≠ [] := by
      intro fuel
      induction fuel with
      | zero => intro _ _ ha; exact ha
      | succ f ihf =>
        intro m acc ha
        unfold emitNatDigits
        dsimp only
        cases (ediv m 10 == 0) with
        | true => exact fun h => nomatch h
        | false => exact ihf (ediv m 10) (emod m 10 :: acc) (fun h => nomatch h)
    unfold emitNatDigits at hds
    dsimp only at hds
    cases hq : (ediv n 10 == 0) with
    | true => rw [hq] at hds; cases hds
    | false =>
      rw [hq] at hds
      exact False.elim (hne n (ediv n 10) [emod n 10] (fun h => nomatch h) hds)
  | cons d tl =>
    have hd : d < 10 := hlt d (by rw [hds]; exact List.Mem.head _)
    have htl : ∀ x, x ∈ tl → x < 10 := fun x hx => hlt x (by rw [hds]; exact List.Mem.tail _ hx)
    change (match _root_.AxiomaticCircuits.charToDigit? (_root_.AxiomaticCircuits.digitToChar d) with
      | some d' => parseNatAcc d' (tl.map _root_.AxiomaticCircuits.digitToChar ++ rest)
      | none => none) = some (n, rest)
    rw [_root_.AxiomaticCircuits.charToDigit?_digitToChar d hd]
    dsimp only
    rw [parseNatAcc_digits_append tl d rest htl hstop]
    have hfold2 : tl.foldl (fun a x => a * 10 + x) d = n := by
      rw [hds] at hfold
      change tl.foldl (fun a x => a * 10 + x) (0 * 10 + d) = n at hfold
      rw [Nat.zero_mul, Nat.zero_add] at hfold
      exact hfold
    rw [hfold2]

private def expectChars : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | _ :: _, [] => none
  | p :: ps, x :: xs => if p == x then expectChars ps xs else none

private theorem expectChars_append (pre rest : List Char) :
    expectChars pre (pre ++ rest) = some rest := by
  induction pre with
  | nil => rfl
  | cons p ps ih =>
    change (if p == p then expectChars ps (ps ++ rest) else none) = some rest
    rw [z_char_beq_refl p]
    exact ih

private def gbrHeader : List Char := "%FSLAX24Y24*%\n%MOMM*%\n".toList
private def gbrFooter : List Char := "M02*\n".toList

def emitGerberAperture (ap : GerberAperture) : List Char :=
  "%ADD".toList ++ emitNatCs ap.dcode ++
  match ap.shape with
  | .circle d => ['C', ','] ++ emitNatCs d ++ "*%\n".toList
  | .rect w h => ['R', ','] ++ emitNatCs w ++ ['X'] ++ emitNatCs h ++ "*%\n".toList

def parseGerberAperture (cs : List Char) : Option (GerberAperture × List Char) :=
  match expectChars "%ADD".toList cs with
  | none => none
  | some r0 =>
    match parseNatCs r0 with
    | none => none
    | some (dcode, r1) =>
      match r1 with
      | 'C' :: ',' :: r2 =>
        match parseNatCs r2 with
        | none => none
        | some (d, r3) =>
          match expectChars "*%\n".toList r3 with
          | some rest => some (GerberAperture.mk dcode (GerberShape.circle d), rest)
          | none => none
      | 'R' :: ',' :: r2 =>
        match parseNatCs r2 with
        | none => none
        | some (w, 'X' :: r3) =>
          match parseNatCs r3 with
          | none => none
          | some (h, r4) =>
            match expectChars "*%\n".toList r4 with
            | some rest => some (GerberAperture.mk dcode (GerberShape.rect w h), rest)
            | none => none
        | _ => none
      | _ => none

private theorem parseGerberAperture_emit (ap : GerberAperture) (rest : List Char) :
    parseGerberAperture (emitGerberAperture ap ++ rest) = some (ap, rest) := by
  cases ap with
  | mk dcode shape =>
    cases shape with
    | circle d =>
      unfold emitGerberAperture parseGerberAperture
      repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
      rw [expectChars_append]; dsimp only
      rw [parseNatCs_emitNatCs dcode _ (by rfl)]; dsimp only
      change (match parseNatCs (emitNatCs d ++ ("*%\n".toList ++ rest)) with
        | none => none
        | some (d', r3) =>
          match expectChars "*%\n".toList r3 with
          | some r => some (GerberAperture.mk dcode (GerberShape.circle d'), r)
          | none => none) = some (GerberAperture.mk dcode (GerberShape.circle d), rest)
      rw [parseNatCs_emitNatCs d _ (by rfl)]; dsimp only
      rw [expectChars_append]
    | rect w h =>
      unfold emitGerberAperture parseGerberAperture
      repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
      rw [expectChars_append]; dsimp only
      rw [parseNatCs_emitNatCs dcode _ (by rfl)]; dsimp only
      change (match parseNatCs (emitNatCs w ++ ('X' :: (emitNatCs h ++ ("*%\n".toList ++ rest)))) with
        | none => none
        | some (w', 'X' :: r3) =>
          match parseNatCs r3 with
          | none => none
          | some (h', r4) =>
            match expectChars "*%\n".toList r4 with
            | some r => some (GerberAperture.mk dcode (GerberShape.rect w' h'), r)
            | none => none
        | _ => none) = some (GerberAperture.mk dcode (GerberShape.rect w h), rest)
      rw [parseNatCs_emitNatCs w _ (by rfl)]
      change (match parseNatCs (emitNatCs h ++ ("*%\n".toList ++ rest)) with
        | none => none
        | some (h', r4) =>
          match expectChars "*%\n".toList r4 with
          | some r => some (GerberAperture.mk dcode (GerberShape.rect w h'), r)
          | none => none) = some (GerberAperture.mk dcode (GerberShape.rect w h), rest)
      rw [parseNatCs_emitNatCs h _ (by rfl)]
      dsimp only
      rw [expectChars_append]

private def emitGerberApertures : List GerberAperture → List Char
  | [] => []
  | a :: as => emitGerberAperture a ++ emitGerberApertures as

private def startsWithADD : List Char → Bool
  | '%' :: 'A' :: 'D' :: 'D' :: _ => true
  | _ => false

private def parseGerberAperturesGo : Nat → List Char → Option (List GerberAperture × List Char)
  | 0, cs => some ([], cs)
  | fuel + 1, cs =>
    if startsWithADD cs then
      match parseGerberAperture cs with
      | some (a, r1) =>
        match parseGerberAperturesGo fuel r1 with
        | some (as, r2) => some (a :: as, r2)
        | none => none
      | none => none
    else some ([], cs)

private def parseGerberApertures (cs : List Char) : Option (List GerberAperture × List Char) :=
  parseGerberAperturesGo (cs.length + 1) cs

private theorem emitGerberAperture_length_pos (a : GerberAperture) :
    1 ≤ (emitGerberAperture a).length := by
  cases a with
  | mk dcode shape =>
    cases shape <;> exact Nat.succ_le_succ (Nat.zero_le _)

private theorem emitGerberApertures_length_ge (aps : List GerberAperture) :
    aps.length ≤ (emitGerberApertures aps).length := by
  induction aps with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    change tl.length + 1 ≤ (emitGerberAperture a ++ emitGerberApertures tl).length
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append]
    have h1 := emitGerberAperture_length_pos a
    rw [_root_.FieldLean.Core.uNat_add_comm]
    exact Nat.add_le_add h1 ih

private theorem emitGerberAperture_startsWithADD (a : GerberAperture) (rest : List Char) :
    startsWithADD (emitGerberAperture a ++ rest) = true := by
  cases a with
  | mk _ shape =>
    cases shape <;> rfl

private theorem parseGerberAperturesGo_emit (fuel : Nat) (aps : List GerberAperture) (rest : List Char)
    (hf : aps.length < fuel)
    (hstop : startsWithADD rest = false) :
    parseGerberAperturesGo fuel (emitGerberApertures aps ++ rest) = some (aps, rest) := by
  induction aps generalizing fuel with
  | nil =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero 0 hf)
    | succ f =>
      unfold parseGerberAperturesGo
      rw [show emitGerberApertures [] ++ rest = rest from rfl, hstop]
      rfl
  | cons a tl ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      have htf : tl.length < f := Nat.le_of_succ_le_succ hf
      unfold emitGerberApertures
      rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
      change (if startsWithADD (emitGerberAperture a ++ (emitGerberApertures tl ++ rest)) then
                match parseGerberAperture (emitGerberAperture a ++ (emitGerberApertures tl ++ rest)) with
                | some (a', r1) =>
                  match parseGerberAperturesGo f r1 with
                  | some (as, r2) => some (a' :: as, r2)
                  | none => none
                | none => none
              else some ([], emitGerberAperture a ++ (emitGerberApertures tl ++ rest))) =
              some (a :: tl, rest)
      rw [emitGerberAperture_startsWithADD, if_pos rfl, parseGerberAperture_emit]
      dsimp only
      rw [ih f htf]

private theorem parseGerberApertures_emit (aps : List GerberAperture) (rest : List Char)
    (hstop : startsWithADD rest = false) :
    parseGerberApertures (emitGerberApertures aps ++ rest) = some (aps, rest) := by
  unfold parseGerberApertures
  apply parseGerberAperturesGo_emit _ aps rest _ hstop
  have h1 := emitGerberApertures_length_ge aps
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append]
  exact Nat.lt_succ_of_le (Nat.le_trans h1 (Nat.le_add_right _ _))

def emitGerberCmd : GerberCmd → List Char
  | .selectAperture d => ['D'] ++ emitNatCs d ++ ['*', '\n']
  | .moveTo x y       => ['X'] ++ emitNatCs x ++ ['Y'] ++ emitNatCs y ++ "D02*\n".toList
  | .drawTo x y       => ['X'] ++ emitNatCs x ++ ['Y'] ++ emitNatCs y ++ "D01*\n".toList
  | .flashAt x y      => ['X'] ++ emitNatCs x ++ ['Y'] ++ emitNatCs y ++ "D03*\n".toList

def parseGerberCmd : List Char → Option (GerberCmd × List Char)
  | 'D' :: r0 =>
    match parseNatCs r0 with
    | some (d, '*' :: '\n' :: rest) => some (GerberCmd.selectAperture d, rest)
    | _ => none
  | 'X' :: r0 =>
    match parseNatCs r0 with
    | some (x, 'Y' :: r1) =>
      match parseNatCs r1 with
      | some (y, 'D' :: '0' :: '2' :: '*' :: '\n' :: rest) => some (GerberCmd.moveTo x y, rest)
      | some (y, 'D' :: '0' :: '1' :: '*' :: '\n' :: rest) => some (GerberCmd.drawTo x y, rest)
      | some (y, 'D' :: '0' :: '3' :: '*' :: '\n' :: rest) => some (GerberCmd.flashAt x y, rest)
      | _ => none
    | _ => none
  | _ => none

private theorem parseGerberCmd_emit (c : GerberCmd) (rest : List Char) :
    parseGerberCmd (emitGerberCmd c ++ rest) = some (c, rest) := by
  cases c with
  | selectAperture d =>
    unfold emitGerberCmd parseGerberCmd
    repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
    change (match parseNatCs (emitNatCs d ++ ('*' :: '\n' :: rest)) with
            | some (d', '*' :: '\n' :: r) => some (GerberCmd.selectAperture d', r)
            | _ => none) = some (GerberCmd.selectAperture d, rest)
    rw [parseNatCs_emitNatCs d _ (by rfl)]
    rfl
  | moveTo x y =>
    unfold emitGerberCmd parseGerberCmd
    repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
    change (match parseNatCs (emitNatCs x ++ ('Y' :: (emitNatCs y ++ ("D02*\n".toList ++ rest)))) with
            | some (x', 'Y' :: r1) =>
              match parseNatCs r1 with
              | some (y', 'D' :: '0' :: '2' :: '*' :: '\n' :: r) => some (GerberCmd.moveTo x' y', r)
              | some (y', 'D' :: '0' :: '1' :: '*' :: '\n' :: r) => some (GerberCmd.drawTo x' y', r)
              | some (y', 'D' :: '0' :: '3' :: '*' :: '\n' :: r) => some (GerberCmd.flashAt x' y', r)
              | _ => none
            | _ => none) = some (GerberCmd.moveTo x y, rest)
    rw [parseNatCs_emitNatCs x _ (by rfl)]
    change (match parseNatCs (emitNatCs y ++ ("D02*\n".toList ++ rest)) with
      | some (y', 'D' :: '0' :: '2' :: '*' :: '\n' :: r) => some (GerberCmd.moveTo x y', r)
      | some (y', 'D' :: '0' :: '1' :: '*' :: '\n' :: r) => some (GerberCmd.drawTo x y', r)
      | some (y', 'D' :: '0' :: '3' :: '*' :: '\n' :: r) => some (GerberCmd.flashAt x y', r)
      | _ => none) = some (GerberCmd.moveTo x y, rest)
    rw [parseNatCs_emitNatCs y _ (by rfl)]
    rfl
  | drawTo x y =>
    unfold emitGerberCmd parseGerberCmd
    repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
    change (match parseNatCs (emitNatCs x ++ ('Y' :: (emitNatCs y ++ ("D01*\n".toList ++ rest)))) with
            | some (x', 'Y' :: r1) =>
              match parseNatCs r1 with
              | some (y', 'D' :: '0' :: '2' :: '*' :: '\n' :: r) => some (GerberCmd.moveTo x' y', r)
              | some (y', 'D' :: '0' :: '1' :: '*' :: '\n' :: r) => some (GerberCmd.drawTo x' y', r)
              | some (y', 'D' :: '0' :: '3' :: '*' :: '\n' :: r) => some (GerberCmd.flashAt x' y', r)
              | _ => none
            | _ => none) = some (GerberCmd.drawTo x y, rest)
    rw [parseNatCs_emitNatCs x _ (by rfl)]
    change (match parseNatCs (emitNatCs y ++ ("D01*\n".toList ++ rest)) with
      | some (y', 'D' :: '0' :: '2' :: '*' :: '\n' :: r) => some (GerberCmd.moveTo x y', r)
      | some (y', 'D' :: '0' :: '1' :: '*' :: '\n' :: r) => some (GerberCmd.drawTo x y', r)
      | some (y', 'D' :: '0' :: '3' :: '*' :: '\n' :: r) => some (GerberCmd.flashAt x y', r)
      | _ => none) = some (GerberCmd.drawTo x y, rest)
    rw [parseNatCs_emitNatCs y _ (by rfl)]
    rfl
  | flashAt x y =>
    unfold emitGerberCmd parseGerberCmd
    repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
    change (match parseNatCs (emitNatCs x ++ ('Y' :: (emitNatCs y ++ ("D03*\n".toList ++ rest)))) with
            | some (x', 'Y' :: r1) =>
              match parseNatCs r1 with
              | some (y', 'D' :: '0' :: '2' :: '*' :: '\n' :: r) => some (GerberCmd.moveTo x' y', r)
              | some (y', 'D' :: '0' :: '1' :: '*' :: '\n' :: r) => some (GerberCmd.drawTo x' y', r)
              | some (y', 'D' :: '0' :: '3' :: '*' :: '\n' :: r) => some (GerberCmd.flashAt x' y', r)
              | _ => none
            | _ => none) = some (GerberCmd.flashAt x y, rest)
    rw [parseNatCs_emitNatCs x _ (by rfl)]
    change (match parseNatCs (emitNatCs y ++ ("D03*\n".toList ++ rest)) with
      | some (y', 'D' :: '0' :: '2' :: '*' :: '\n' :: r) => some (GerberCmd.moveTo x y', r)
      | some (y', 'D' :: '0' :: '1' :: '*' :: '\n' :: r) => some (GerberCmd.drawTo x y', r)
      | some (y', 'D' :: '0' :: '3' :: '*' :: '\n' :: r) => some (GerberCmd.flashAt x y', r)
      | _ => none) = some (GerberCmd.flashAt x y, rest)
    rw [parseNatCs_emitNatCs y _ (by rfl)]
    rfl

private def emitGerberCmds : List GerberCmd → List Char
  | [] => []
  | c :: cs => emitGerberCmd c ++ emitGerberCmds cs

private def startsWithCmd : List Char → Bool
  | 'D' :: _ => true
  | 'X' :: _ => true
  | _ => false

private def parseGerberCmdsGo : Nat → List Char → Option (List GerberCmd × List Char)
  | 0, cs => some ([], cs)
  | fuel + 1, cs =>
    if startsWithCmd cs then
      match parseGerberCmd cs with
      | some (c, r1) =>
        match parseGerberCmdsGo fuel r1 with
        | some (cs', r2) => some (c :: cs', r2)
        | none => none
      | none => none
    else some ([], cs)

private def parseGerberCmds (cs : List Char) : Option (List GerberCmd × List Char) :=
  parseGerberCmdsGo (cs.length + 1) cs

private theorem emitGerberCmd_length_pos (c : GerberCmd) :
    1 ≤ (emitGerberCmd c).length := by
  cases c <;> exact Nat.succ_le_succ (Nat.zero_le _)

private theorem emitGerberCmds_length_ge (cs : List GerberCmd) :
    cs.length ≤ (emitGerberCmds cs).length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c tl ih =>
    change tl.length + 1 ≤ (emitGerberCmd c ++ emitGerberCmds tl).length
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append]
    have h1 := emitGerberCmd_length_pos c
    rw [_root_.FieldLean.Core.uNat_add_comm]
    exact Nat.add_le_add h1 ih

private theorem emitGerberCmd_startsWithCmd (c : GerberCmd) (rest : List Char) :
    startsWithCmd (emitGerberCmd c ++ rest) = true := by
  cases c <;> rfl

private theorem parseGerberCmdsGo_emit (fuel : Nat) (cs : List GerberCmd) (rest : List Char)
    (hf : cs.length < fuel)
    (hstop : startsWithCmd rest = false) :
    parseGerberCmdsGo fuel (emitGerberCmds cs ++ rest) = some (cs, rest) := by
  induction cs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero 0 hf)
    | succ f =>
      unfold parseGerberCmdsGo
      rw [show emitGerberCmds [] ++ rest = rest from rfl, hstop]
      rfl
  | cons c tl ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      have htf : tl.length < f := Nat.le_of_succ_le_succ hf
      unfold emitGerberCmds
      rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
      change (if startsWithCmd (emitGerberCmd c ++ (emitGerberCmds tl ++ rest)) then
                match parseGerberCmd (emitGerberCmd c ++ (emitGerberCmds tl ++ rest)) with
                | some (c', r1) =>
                  match parseGerberCmdsGo f r1 with
                  | some (cs', r2) => some (c' :: cs', r2)
                  | none => none
                | none => none
              else some ([], emitGerberCmd c ++ (emitGerberCmds tl ++ rest))) =
              some (c :: tl, rest)
      rw [emitGerberCmd_startsWithCmd, if_pos rfl, parseGerberCmd_emit]
      dsimp only
      rw [ih f htf]

private theorem parseGerberCmds_emit (cs : List GerberCmd) (rest : List Char)
    (hstop : startsWithCmd rest = false) :
    parseGerberCmds (emitGerberCmds cs ++ rest) = some (cs, rest) := by
  unfold parseGerberCmds
  apply parseGerberCmdsGo_emit _ cs rest _ hstop
  have h1 := emitGerberCmds_length_ge cs
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append]
  exact Nat.lt_succ_of_le (Nat.le_trans h1 (Nat.le_add_right _ _))

/-- Complete RS-274X Gerber file emitter (`%FSLAX24Y24*%`, `%MOMM*%`, `%ADD...*%`, `D/X/Y`, `M02*`). -/
def compileGerberRs274x (doc : GerberDoc) : List Char :=
  gbrHeader ++ emitGerberApertures doc.apertures ++ emitGerberCmds doc.cmds ++ gbrFooter

/-- Complete RS-274X Gerber file parser. -/
def parseGerberRs274x (cs : List Char) : Option GerberDoc :=
  match expectChars gbrHeader cs with
  | none => none
  | some r0 =>
    match parseGerberApertures r0 with
    | none => none
    | some (aps, r1) =>
      match parseGerberCmds r1 with
      | none => none
      | some (cmds, r2) =>
        match expectChars gbrFooter r2 with
        | some [] => some { apertures := aps, cmds := cmds }
        | _ => none

/-- **Whole-File RS-274X Gerber Round-Trip Theorem** (100% zero-axiom). -/
theorem gerber_rs274x_roundtrip (doc : GerberDoc) :
    parseGerberRs274x (compileGerberRs274x doc) = some doc := by
  unfold compileGerberRs274x parseGerberRs274x
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  rw [expectChars_append]; dsimp only
  have hapStop : startsWithADD (emitGerberCmds doc.cmds ++ gbrFooter) = false := by
    cases doc.cmds with
    | nil => rfl
    | cons c _ => cases c <;> rfl
  rw [parseGerberApertures_emit doc.apertures _ hapStop]; dsimp only
  rw [parseGerberCmds_emit doc.cmds gbrFooter (by rfl)]; dsimp only
  have hend : expectChars gbrFooter gbrFooter = some [] := by
    have h2 := expectChars_append gbrFooter []
    rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_84_z_list_append_nil] at h2
    exact h2
  rw [hend]

/-! ============================================================================
    3. Decoded-Byte DRC & Non-Tautological Geometric Polygon-Overlap LVS
    ============================================================================ -/

/-- Exact 1D gap between two intervals `[aLo, aHi]` and `[bLo, bHi]`. -/
def intervalGap1D (aLo aHi bLo bHi : Nat) : Nat :=
  if aHi < bLo then bLo - aHi
  else if bHi < aLo then aLo - bHi
  else 0

/-- L∞ / Manhattan separation predicate: `dMin ≤ max(gapX, gapY)`. -/
def rectsSeparated (dMin : Nat) (a b : PlacedRect) : Prop :=
  a.layer ≠ b.layer ∨
  dMin ≤ intervalGap1D a.xLo a.xHi b.xLo b.xHi ∨
  dMin ≤ intervalGap1D a.yLo a.yHi b.yLo b.yHi

/-- Pairwise DRC spacing rule across all rectangles in a list. -/
def drcPairwiseClear (dMin : Nat) : List PlacedRect → Prop
  | [] => True
  | r :: rs => (∀ q, q ∈ rs → rectsSeparated dMin r q) ∧ drcPairwiseClear dMin rs

/-- Library-level DRC check across all structures. -/
def libDrcClear (dMin : Nat) (lib : GdsLibrarySpec) : Prop :=
  ∀ s, s ∈ lib.structures → drcPairwiseClear dMin s.rects

/-- **DRC Preservation After Full GDSII v6.0 Binary Round-Trip**:
    if `lib` satisfies `libDrcClear dMin lib`, then decoding the emitted GDSII byte stream
    recovers a library that satisfies the exact same DRC clearance invariant! -/
theorem gdsii_drc_preserved_after_binary_roundtrip (dMin : Nat) (lib : GdsLibrarySpec)
    (hdrc : libDrcClear dMin lib) :
    match parseGdsiiBytes (compileLayoutToGdsiiBytes lib) with
    | some decoded => libDrcClear dMin decoded
    | none => False := by
  rw [gdsii_bytes_roundtrip]
  exact hdrc

/-- Exact geometric same-layer overlap check (strict or touching closed rectangles). -/
def rectsOverlapSameLayer (a b : PlacedRect) : Prop :=
  a.layer = b.layer ∧
  a.xLo ≤ b.xHi ∧ b.xLo ≤ a.xHi ∧
  a.yLo ≤ b.yHi ∧ b.yLo ≤ a.yHi

/-- Same-layer geometric overlap implies `intervalGap1D = 0` in both axes. -/
theorem lvs_no_overlap_of_manhattan_spacing (dMin : Nat) (a b : PlacedRect)
    (hd : 0 < dMin) (hsep : rectsSeparated dMin a b) :
    ¬ rectsOverlapSameLayer a b := by
  intro hov
  have hgx : intervalGap1D a.xLo a.xHi b.xLo b.xHi = 0 := by
    unfold intervalGap1D
    rw [if_neg (Nat.not_lt_of_ge hov.2.2.1), if_neg (Nat.not_lt_of_ge hov.2.1)]
  have hgy : intervalGap1D a.yLo a.yHi b.yLo b.yHi = 0 := by
    unfold intervalGap1D
    rw [if_neg (Nat.not_lt_of_ge hov.2.2.2.2), if_neg (Nat.not_lt_of_ge hov.2.2.2.1)]
  cases hsep with
  | inl hlayer => exact hlayer hov.1
  | inr hgap =>
    cases hgap with
    | inl hx => rw [hgx] at hx; exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hd hx)
    | inr hy => rw [hgy] at hy; exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hd hy)

/-- Extracted polygon-level connectivity edge (distinct polygons on the same layer that overlap). -/
structure LvsShortEdge where
  netA  : Nat
  netB  : Nat
  layer : Nat
deriving Repr, DecidableEq

/-- Non-tautological geometric LVS netlist extractor: scans emitted 2D polygons pairwise
    and emits a short edge for every overlapping same-layer pair belonging to distinct nets. -/
def extractShortEdges (r : PlacedRect) : List PlacedRect → List LvsShortEdge
  | [] => []
  | q :: qs =>
    let rest := extractShortEdges r qs
    if (r.layer == q.layer) && (r.netId != q.netId) &&
       Nat.ble r.xLo q.xHi && Nat.ble q.xLo r.xHi &&
       Nat.ble r.yLo q.yHi && Nat.ble q.yLo r.yHi
    then { netA := r.netId, netB := q.netId, layer := r.layer } :: rest
    else rest

/-- Extracted connectivity report directly from raw 2D polygon geometry. -/
structure ExtractedNetlist where
  nets       : List Nat
  shortEdges : List LvsShortEdge
deriving Repr, DecidableEq

def extractAllShortEdges : List PlacedRect → List LvsShortEdge
  | [] => []
  | r :: rs => extractShortEdges r rs ++ extractAllShortEdges rs

def extractNetlistFromPolygons (rects : List PlacedRect) : ExtractedNetlist where
  nets       := rects.map PlacedRect.netId
  shortEdges := extractAllShortEdges rects

private theorem extractShortEdges_nil_of_no_overlap (r : PlacedRect) :
    ∀ (qs : List PlacedRect),
      (∀ q, q ∈ qs → ¬ rectsOverlapSameLayer r q) →
      extractShortEdges r qs = []
  | [], _ => rfl
  | q :: qs, hno => by
    unfold extractShortEdges
    have hrest := extractShortEdges_nil_of_no_overlap r qs (fun p hp => hno p (List.Mem.tail _ hp))
    rw [hrest]
    cases hl : (r.layer == q.layer) with
    | false => rfl
    | true =>
      cases hn : (r.netId != q.netId) with
      | false => rfl
      | true =>
        cases hx1 : Nat.ble r.xLo q.xHi with
        | false => rfl
        | true =>
          cases hx2 : Nat.ble q.xLo r.xHi with
          | false => rfl
          | true =>
            cases hy1 : Nat.ble r.yLo q.yHi with
            | false => rfl
            | true =>
              cases hy2 : Nat.ble q.yLo r.yHi with
              | false => rfl
              | true =>
                exact False.elim (hno q (List.Mem.head _)
                  ⟨z_nat_eq_beq_eq hl,
                   Nat.le_of_ble_eq_true hx1, Nat.le_of_ble_eq_true hx2,
                   Nat.le_of_ble_eq_true hy1, Nat.le_of_ble_eq_true hy2⟩)

/-- **Zero Same-Layer Shorts Theorem**: DRC-clean polygon layout yields zero extracted short edges. -/
private theorem extractAllShortEdges_nil_of_drc (dMin : Nat) (hd : 0 < dMin) :
    ∀ (rects : List PlacedRect),
      drcPairwiseClear dMin rects →
      extractAllShortEdges rects = []
  | [], _ => rfl
  | r :: rs, ⟨hr, hrs⟩ => by
    unfold extractAllShortEdges
    rw [extractShortEdges_nil_of_no_overlap r rs
          (fun q hq => lvs_no_overlap_of_manhattan_spacing dMin r q hd (hr q hq)),
        extractAllShortEdges_nil_of_drc dMin hd rs hrs]
    rfl

theorem lvs_no_sameLayer_short_of_drc (dMin : Nat) (hd : 0 < dMin)
    (rects : List PlacedRect) (hdrc : drcPairwiseClear dMin rects) :
    (extractNetlistFromPolygons rects).shortEdges = [] :=
  extractAllShortEdges_nil_of_drc dMin hd rects hdrc

/-- Soundness of tile separation against same-layer shorting (via DRC gap). -/
theorem lvs_tile_separation_sound (dMin : Nat) (hd : 0 < dMin) (a b : PlacedRect)
    (hsep : rectsSeparated dMin a b) :
    ¬ (a.layer = b.layer ∧ a.netId ≠ b.netId ∧
       a.xLo ≤ b.xHi ∧ b.xLo ≤ a.xHi ∧ a.yLo ≤ b.yHi ∧ b.yLo ≤ a.yHi) :=
  fun ⟨hl, _, hx1, hx2, hy1, hy2⟩ =>
    lvs_no_overlap_of_manhattan_spacing dMin a b hd hsep ⟨hl, hx1, hx2, hy1, hy2⟩

/-- Inter-layer physical via connecting `layerBot` and `layerTop` at coordinate `(x, y)`. -/
structure PlacedVia where
  layerBot : Nat
  layerTop : Nat
  x        : Nat
  y        : Nat
deriving Repr, DecidableEq

/-- Boolean containment check: point `(x, y)` lies inside closed rectangle `r`. -/
def pointInRect (r : PlacedRect) (x y : Nat) : Bool :=
  Nat.ble r.xLo x && Nat.ble x r.xHi && Nat.ble r.yLo y && Nat.ble y r.yHi

/-- Boolean check: via `v` physically contacts rectangle `r` on either `layerBot` or `layerTop`. -/
def viaConnectsRect (v : PlacedVia) (r : PlacedRect) : Bool :=
  ((r.layer == v.layerBot) || (r.layer == v.layerTop)) && pointInRect r v.x v.y

/-- Boolean same-layer rectangle overlap check. -/
def rectsOverlapSameLayerB (a b : PlacedRect) : Bool :=
  (a.layer == b.layer) &&
  Nat.ble a.xLo b.xHi && Nat.ble b.xLo a.xHi &&
  Nat.ble a.yLo b.yHi && Nat.ble b.yLo a.yHi

/-- Boolean check: rectangles `a` and `b` share a physical contact through some via in `vias`. -/
def rectPairConnectedByVia (vias : List PlacedVia) (a b : PlacedRect) : Bool :=
  vias.any (fun v => viaConnectsRect v a && viaConnectsRect v b)

/-- Single electrical adjacency step for same-net polygons (same-layer overlap or via contact). -/
def rectSameNetAdjacent (vias : List PlacedVia) (a b : PlacedRect) : Bool :=
  (a.netId == b.netId) && (rectsOverlapSameLayerB a b || rectPairConnectedByVia vias a b)

/-- Extract cross-net shorts induced by a single via touching distinct-net rectangles. -/
def extractViaShortEdgesFor (v : PlacedVia) : List PlacedRect → List LvsShortEdge
  | [] => []
  | r :: rs =>
    let here :=
      if viaConnectsRect v r then
        rs.filterMap (fun q =>
          if viaConnectsRect v q && (r.netId != q.netId) then
            some { netA := r.netId, netB := q.netId, layer := v.layerBot }
          else none)
      else []
    here ++ extractViaShortEdgesFor v rs

def extractViaShortEdges : List PlacedVia → List PlacedRect → List LvsShortEdge
  | [], _ => []
  | v :: vs, rects => extractViaShortEdgesFor v rects ++ extractViaShortEdges vs rects

/-- Bounded-fuel BFS expansion for multi-layer same-net electrical reachability. -/
def expandNetFrontier (rects : List PlacedRect) (vias : List PlacedVia) :
    Nat → List PlacedRect → List PlacedRect
  | 0, frontier => frontier
  | fuel + 1, frontier =>
    let next := rects.filter (fun q =>
      frontier.any (fun f => rectSameNetAdjacent vias f q) || frontier.any (fun f => f == q))
    expandNetFrontier rects vias fuel next

/-- Multi-layer electrical connectivity check: rectangle `b` is reachable from `a`
    along same-net same-layer overlaps and inter-layer `PlacedVia` contacts. -/
def netViaReachable (rects : List PlacedRect) (vias : List PlacedVia) (a b : PlacedRect) : Bool :=
  (expandNetFrontier rects vias rects.length [a]).any (fun r => r == b)

/-- Check that every pair of same-net rectangles in `rects` is electrically connected
    (no open-circuit disconnected islands across layers). -/
def sameNetAllViaConnected (rects : List PlacedRect) (vias : List PlacedVia) : Bool :=
  rects.all (fun a =>
    rects.all (fun b =>
      if a.netId == b.netId then netViaReachable rects vias a b else true))

/-- Complete multi-layer LVS cleanliness check:
    zero same-layer shorts, zero via-induced cross-net shorts, and full same-net
    inter-layer via connectivity (zero open circuits). -/
def lvsMultiLayerClean (rects : List PlacedRect) (vias : List PlacedVia) : Bool :=
  (extractAllShortEdges rects).isEmpty &&
  (extractViaShortEdges vias rects).isEmpty &&
  sameNetAllViaConnected rects vias


private theorem list_isEmpty_eq_true_eq_nil {α : Type} (l : List α) (h : l.isEmpty = true) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => cases h

private theorem list_all_eq_true_mem {α : Type} {p : α → Bool} {l : List α}
    (h : l.all p = true) {x : α} (hx : x ∈ l) : p x = true := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    have ⟨ha, hr⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h
    cases hx with
    | head _ => exact ha
    | tail _ hmem => exact ih hr hmem

/-- **Multi-Layer Via-Connected LVS Soundness Theorem** (0 axioms):
    Whenever `lvsMultiLayerClean rects vias = true`, the layout has:
    1. Zero same-layer distinct-net polygon shorts,
    2. Zero inter-layer via-induced distinct-net shorts, and
    3. Every pair of same-net rectangles is electrically connected across layers
       via same-layer overlap and `PlacedVia` contacts (zero open-circuit islands). -/
theorem lvsMultiLayerClean_implies_no_shorts_and_via_connected
    (rects : List PlacedRect) (vias : List PlacedVia)
    (hclean : lvsMultiLayerClean rects vias = true) :
    extractAllShortEdges rects = [] ∧
    extractViaShortEdges vias rects = [] ∧
    ∀ a b : PlacedRect, a ∈ rects → b ∈ rects → a.netId = b.netId →
      netViaReachable rects vias a b = true := by
  unfold lvsMultiLayerClean at hclean
  have ⟨h12, hconn⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hclean
  have ⟨hshort, hvia⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12
  refine ⟨list_isEmpty_eq_true_eq_nil _ hshort,
          list_isEmpty_eq_true_eq_nil _ hvia, ?_⟩
  intro a b ha hb hnet
  have hall_a := list_all_eq_true_mem hconn ha
  have hall_b := list_all_eq_true_mem hall_a hb
  have hbeq : (a.netId == b.netId) = true := by rw [hnet]; exact z_nat_eq_beq_refl b.netId
  rw [hbeq] at hall_b
  exact hall_b

/-- Concrete 2-net GDSII v6.0 demo library (two M1 strips separated by `200 nm` gap). -/
def demoGdsLib : GdsLibrarySpec where
  libName := "DEMO_FOUNDRY".toList
  structures := [{
    name := "INV_DEMO".toList
    rects := [
      { layer := 68, datatype := 20, netId := 1, xLo := 0,   yLo := 0, xHi := 100, yHi := 50 },
      { layer := 68, datatype := 20, netId := 2, xLo := 300, yLo := 0, xHi := 400, yHi := 50 }
    ]
  }]

/-- **End-to-End Demo GDSII Binary Round-Trip → Geometric LVS Exact Recovery** (100% zero-axiom). -/
theorem demo_gdsii_decoded_lvs_exact_recovery :
    match parseGdsiiBytes (compileLayoutToGdsiiBytes demoGdsLib) with
    | some lib =>
      match lib.structures with
      | [s] => extractNetlistFromPolygons s.rects = { nets := [1, 2], shortEdges := [] }
      | _ => False
    | none => False := by
  rw [gdsii_bytes_roundtrip]
  change extractNetlistFromPolygons [
      { layer := 68, datatype := 20, netId := 1, xLo := 0,   yLo := 0, xHi := 100, yHi := 50 },
      { layer := 68, datatype := 20, netId := 2, xLo := 300, yLo := 0, xHi := 400, yHi := 50 }
    ] = { nets := [1, 2], shortEdges := [] }
  decide

/-! ============================================================================
    4. Full 37-Instruction RV32I ISA Bit-Field Codec & 5-Stage Pipeline
    ============================================================================ -/

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def POW2_12 : Nat := 4096
def POW2_13 : Nat := 8192
def POW2_20 : Nat := 1048576
def POW2_21 : Nat := 2097152
def POW2_32 : Nat := 4294967296

def getBits (w lo width : Nat) : Nat := emod (ediv w (pow2 lo)) (pow2 width)

inductive UOp where | lui | auipc deriving Repr, DecidableEq
inductive BOp where | beq | bne | blt | bge | bltu | bgeu deriving Repr, DecidableEq
inductive LoadOp where | lb | lh | lw | lbu | lhu deriving Repr, DecidableEq
inductive StoreOp where | sb | sh | sw deriving Repr, DecidableEq
inductive IArithOp where | addi | slti | sltiu | xori | ori | andi deriving Repr, DecidableEq
inductive IShiftOp where | slli | srli | srai deriving Repr, DecidableEq
inductive ROp where | add | sub | sll | slt | sltu | xor | srl | sra | or | and deriving Repr, DecidableEq

/-- Full 37-instruction RV32I base integer instruction set AST. -/
inductive Rv32iFullInst where
  | uType  (op : UOp) (rd imm20 : Nat)
  | jType  (rd imm21 : Nat)
  | jalr   (rd rs1 imm12 : Nat)
  | bType  (op : BOp) (rs1 rs2 imm13 : Nat)
  | load   (op : LoadOp) (rd rs1 imm12 : Nat)
  | store  (op : StoreOp) (rs1 rs2 imm12 : Nat)
  | iArith (op : IArithOp) (rd rs1 imm12 : Nat)
  | iShift (op : IShiftOp) (rd rs1 shamt : Nat)
  | rType  (op : ROp) (rd rs1 rs2 : Nat)
deriving Repr, DecidableEq

def encodeRv32iWord : Rv32iFullInst → Nat
  | .uType .lui rd imm20   => 0x37 + rd * pow2 7 + imm20 * pow2 12
  | .uType .auipc rd imm20 => 0x17 + rd * pow2 7 + imm20 * pow2 12
  | .jType rd imm21 =>
    let b19_12 := getBits imm21 12 8
    let b11    := getBits imm21 11 1
    let b10_1  := getBits imm21 1 10
    let b20    := getBits imm21 20 1
    0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 + b10_1 * pow2 21 + b20 * pow2 31
  | .jalr rd rs1 imm12 =>
    0x67 + rd * pow2 7 + 0 * pow2 12 + rs1 * pow2 15 + imm12 * pow2 20
  | .bType op rs1 rs2 imm13 =>
    let f3 := match op with | .beq => 0 | .bne => 1 | .blt => 4 | .bge => 5 | .bltu => 6 | .bgeu => 7
    let b11   := getBits imm13 11 1
    let b4_1  := getBits imm13 1 4
    let b10_5 := getBits imm13 5 6
    let b12   := getBits imm13 12 1
    0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15 +
    rs2 * pow2 20 + b10_5 * pow2 25 + b12 * pow2 31
  | .load op rd rs1 imm12 =>
    let f3 := match op with | .lb => 0 | .lh => 1 | .lw => 2 | .lbu => 4 | .lhu => 5
    0x03 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + imm12 * pow2 20
  | .store op rs1 rs2 imm12 =>
    let f3 := match op with | .sb => 0 | .sh => 1 | .sw => 2
    let b4_0  := getBits imm12 0 5
    let b11_5 := getBits imm12 5 7
    0x23 + b4_0 * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b11_5 * pow2 25
  | .iArith op rd rs1 imm12 =>
    let f3 := match op with | .addi => 0 | .slti => 2 | .sltiu => 3 | .xori => 4 | .ori => 6 | .andi => 7
    0x13 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + imm12 * pow2 20
  | .iShift op rd rs1 shamt =>
    let (f3, f7) := match op with | .slli => (1, 0x00) | .srli => (5, 0x00) | .srai => (5, 0x20)
    0x13 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + shamt * pow2 20 + f7 * pow2 25
  | .rType op rd rs1 rs2 =>
    let (f3, f7) := match op with
      | .add  => (0, 0x00) | .sub  => (0, 0x20)
      | .sll  => (1, 0x00) | .slt  => (2, 0x00) | .sltu => (3, 0x00)
      | .xor  => (4, 0x00) | .srl  => (5, 0x00) | .sra  => (5, 0x20)
      | .or   => (6, 0x00) | .and  => (7, 0x00)
    0x33 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + f7 * pow2 25

def decodeRv32iWord (w : Nat) : Option Rv32iFullInst :=
  let opcode := getBits w 0 7
  let rd     := getBits w 7 5
  let f3     := getBits w 12 3
  let rs1    := getBits w 15 5
  let rs2    := getBits w 20 5
  let f7     := getBits w 25 7
  let imm12I := getBits w 20 12
  let imm12S := getBits w 7 5 + getBits w 25 7 * pow2 5
  let imm13B := getBits w 8 4 * pow2 1 + getBits w 25 6 * pow2 5 +
                getBits w 7 1 * pow2 11 + getBits w 31 1 * pow2 12
  let imm20U := getBits w 12 20
  let imm21J := getBits w 21 10 * pow2 1 + getBits w 20 1 * pow2 11 +
                getBits w 12 8 * pow2 12 + getBits w 31 1 * pow2 20
  match opcode with
  | 0x37 => some (.uType .lui rd imm20U)
  | 0x17 => some (.uType .auipc rd imm20U)
  | 0x6F => some (.jType rd imm21J)
  | 0x67 => if f3 == 0 then some (.jalr rd rs1 imm12I) else none
  | 0x63 =>
    match f3 with
    | 0 => some (.bType .beq rs1 rs2 imm13B)
    | 1 => some (.bType .bne rs1 rs2 imm13B)
    | 4 => some (.bType .blt rs1 rs2 imm13B)
    | 5 => some (.bType .bge rs1 rs2 imm13B)
    | 6 => some (.bType .bltu rs1 rs2 imm13B)
    | 7 => some (.bType .bgeu rs1 rs2 imm13B)
    | _ => none
  | 0x03 =>
    match f3 with
    | 0 => some (.load .lb rd rs1 imm12I)
    | 1 => some (.load .lh rd rs1 imm12I)
    | 2 => some (.load .lw rd rs1 imm12I)
    | 4 => some (.load .lbu rd rs1 imm12I)
    | 5 => some (.load .lhu rd rs1 imm12I)
    | _ => none
  | 0x23 =>
    match f3 with
    | 0 => some (.store .sb rs1 rs2 imm12S)
    | 1 => some (.store .sh rs1 rs2 imm12S)
    | 2 => some (.store .sw rs1 rs2 imm12S)
    | _ => none
  | 0x13 =>
    match f3 with
    | 0 => some (.iArith .addi rd rs1 imm12I)
    | 2 => some (.iArith .slti rd rs1 imm12I)
    | 3 => some (.iArith .sltiu rd rs1 imm12I)
    | 4 => some (.iArith .xori rd rs1 imm12I)
    | 6 => some (.iArith .ori rd rs1 imm12I)
    | 7 => some (.iArith .andi rd rs1 imm12I)
    | 1 => if f7 == 0x00 then some (.iShift .slli rd rs1 rs2) else none
    | 5 =>
      if f7 == 0x00 then some (.iShift .srli rd rs1 rs2)
      else if f7 == 0x20 then some (.iShift .srai rd rs1 rs2)
      else none
    | _ => none
  | 0x33 =>
    match f3, f7 with
    | 0, 0x00 => some (.rType .add rd rs1 rs2)
    | 0, 0x20 => some (.rType .sub rd rs1 rs2)
    | 1, 0x00 => some (.rType .sll rd rs1 rs2)
    | 2, 0x00 => some (.rType .slt rd rs1 rs2)
    | 3, 0x00 => some (.rType .sltu rd rs1 rs2)
    | 4, 0x00 => some (.rType .xor rd rs1 rs2)
    | 5, 0x00 => some (.rType .srl rd rs1 rs2)
    | 5, 0x20 => some (.rType .sra rd rs1 rs2)
    | 6, 0x00 => some (.rType .or rd rs1 rs2)
    | 7, 0x00 => some (.rType .and rd rs1 rs2)
    | _, _ => none
  | _ => none

private theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold pow2
    exact Nat.lt_of_lt_of_le ih (by rw [Nat.two_mul]; exact Nat.le_add_right _ _)

private theorem pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  induction a with
  | zero => rw [Nat.zero_add]; change pow2 b = 1 * pow2 b; rw [Nat.one_mul]
  | succ k ih =>
    rw [Nat.succ_add]
    change 2 * pow2 (k + b) = (2 * pow2 k) * pow2 b
    rw [ih, _root_.FieldLean.Core.uNat_mul_assoc_aux]

private theorem getBits_middle (lo mid high p q : Nat)
    (hlo : lo < p) (hmid : mid < q) (hp : 0 < p) (hq : 0 < q) :
    emod (ediv (lo + mid * p + high * (p * q)) p) q = mid := by
  have heq : lo + mid * p + high * (p * q) = p * (mid + high * q) + lo := by
    calc lo + mid * p + high * (p * q)
        = (mid * p + high * (p * q)) + lo := by
            rw [_root_.FieldLean.Core.uNat_add_comm lo (mid * p), _root_.FieldLean.Core.uNat_add_assoc (mid * p) lo,
                _root_.FieldLean.Core.uNat_add_comm lo (high * (p * q)), ← _root_.FieldLean.Core.uNat_add_assoc]
      _ = (p * mid + p * (high * q)) + lo := by
            congr 1; congr 1
            · exact _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux mid p
            · rw [← _root_.FieldLean.Core.uNat_mul_assoc_aux high p q, _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux high p, _root_.FieldLean.Core.uNat_mul_assoc_aux p high q]
      _ = p * (mid + high * q) + lo := by rw [← _root_.FieldLean.Core.uNat_mul_add]
  rw [heq, ediv_add_mul p (mid + high * q) lo hp hlo]
  have heq2 : mid + high * q = q * high + mid := by rw [_root_.FieldLean.Core.shared_510_uNat_mul_comm_aux high q, _root_.FieldLean.Core.uNat_add_comm]
  rw [heq2, emod_add_mul q high mid hq hmid]

private theorem getBits_high (lo hi p : Nat) (hlo : lo < p) (hp : 0 < p) :
    ediv (lo + hi * p) p = hi := by
  rw [_root_.FieldLean.Core.uNat_add_comm, _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux hi p, ediv_add_mul p hi lo hp hlo]

private theorem getBits_low (lo hi q : Nat) (hlo : lo < q) (hq : 0 < q) :
    emod (lo + hi * q) q = lo := by
  rw [_root_.FieldLean.Core.uNat_add_comm, _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux hi q, emod_add_mul q hi lo hq hlo]

private theorem pack_lt (a b pa pb : Nat) (ha : a < pa) (hb : b < pb) :
    a + b * pa < pa * pb := by
  have h1 : a + b * pa < pa + b * pa := Nat.add_lt_add_right ha (b * pa)
  have h2 : pa + b * pa = (b + 1) * pa := by rw [_root_.FieldLean.Core.uNat_add_mul, Nat.one_mul, _root_.FieldLean.Core.uNat_add_comm]
  have h3 : (b + 1) * pa ≤ pb * pa := Nat.mul_le_mul_right pa hb
  rw [_root_.FieldLean.Core.shared_510_uNat_mul_comm_aux pb pa] at h3
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3

private theorem ediv_ediv_rv (a b c : Nat) (hb : 0 < b) (hc : 0 < c) :
    ediv (ediv a b) c = ediv a (b * c) := by
  have hbc : 0 < b * c := _root_.AxiomaticCircuits.pohS17_nat_mul_pos hb hc
  have ha := ediv_mod_spec a b hb
  have hq := ediv_mod_spec (ediv a b) c hc
  have hrew : a = (b * c) * ediv (ediv a b) c + (b * emod (ediv a b) c + emod a b) := by
    calc a = b * ediv a b + emod a b := ha.symm
      _ = b * (c * ediv (ediv a b) c + emod (ediv a b) c) + emod a b := by rw [hq]
      _ = (b * c) * ediv (ediv a b) c + (b * emod (ediv a b) c + emod a b) := by
            rw [_root_.FieldLean.Core.uNat_mul_add, ← _root_.FieldLean.Core.uNat_mul_assoc_aux, _root_.FieldLean.Core.uNat_add_assoc]
  have hrlt : b * emod (ediv a b) c + emod a b < b * c := by
    rw [_root_.FieldLean.Core.uNat_add_comm, _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux b]
    exact pack_lt (emod a b) (emod (ediv a b) c) b c (emod_lt a b hb) (emod_lt _ c hc)
  calc ediv (ediv a b) c
      = ediv ((b * c) * ediv (ediv a b) c + (b * emod (ediv a b) c + emod a b)) (b * c) :=
          (ediv_add_mul (b * c) (ediv (ediv a b) c) _ hbc hrlt).symm
    _ = ediv a (b * c) := by rw [← hrew]

private theorem emod_concat (y p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    emod y p + emod (ediv y p) q * p = emod y (p * q) := by
  have hpq : 0 < p * q := _root_.AxiomaticCircuits.pohS17_nat_mul_pos hp hq
  have hy := ediv_mod_spec y p hp
  have hq_spec := ediv_mod_spec (ediv y p) q hq
  have hrew : y = (p * q) * ediv (ediv y p) q + (emod y p + emod (ediv y p) q * p) := by
    calc y = p * ediv y p + emod y p := hy.symm
      _ = p * (q * ediv (ediv y p) q + emod (ediv y p) q) + emod y p := by rw [hq_spec]
      _ = (p * q) * ediv (ediv y p) q + p * emod (ediv y p) q + emod y p := by
            rw [_root_.FieldLean.Core.uNat_mul_add, ← _root_.FieldLean.Core.uNat_mul_assoc_aux]
      _ = (p * q) * ediv (ediv y p) q + (emod y p + emod (ediv y p) q * p) := by
            rw [_root_.FieldLean.Core.uNat_add_assoc, _root_.FieldLean.Core.uNat_add_comm (p * emod (ediv y p) q), _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux p (emod (ediv y p) q)]
  have hrlt : emod y p + emod (ediv y p) q * p < p * q :=
    pack_lt (emod y p) (emod (ediv y p) q) p q (emod_lt y p hp) (emod_lt _ q hq)
  calc emod y p + emod (ediv y p) q * p
      = emod ((p * q) * ediv (ediv y p) q + (emod y p + emod (ediv y p) q * p)) (p * q) :=
          (emod_add_mul (p * q) (ediv (ediv y p) q) _ hpq hrlt).symm
    _ = emod y (p * q) := by rw [← hrew]

private theorem getBits_concat (x lo w1 w2 : Nat) :
    getBits x lo w1 + getBits x (lo + w1) w2 * pow2 w1 = getBits x lo (w1 + w2) := by
  unfold getBits
  rw [pow2_add lo w1, ← ediv_ediv_rv x (pow2 lo) (pow2 w1) (pow2_pos lo) (pow2_pos w1),
      pow2_add w1 w2]
  exact emod_concat (ediv x (pow2 lo)) (pow2 w1) (pow2 w2) (pow2_pos w1) (pow2_pos w2)

/-- **RV32I U-Type (`LUI`/`AUIPC`) 32-Bit Binary Round-Trip** (0 axioms). -/
theorem rv32i_encode_decode_utype (op : UOp) (rd imm20 : Nat)
    (hrd : rd < 32) (himm : imm20 < POW2_20) :
    decodeRv32iWord (encodeRv32iWord (.uType op rd imm20)) = some (.uType op rd imm20) := by
  have hp5 := pow2_pos 5
  have hp7 := pow2_pos 7
  have hp12 := pow2_pos 12
  have hgen : ∀ opc : Nat, opc < pow2 7 →
      let w := opc + rd * pow2 7 + imm20 * pow2 12
      getBits w 0 7 = opc ∧ getBits w 7 5 = rd ∧ getBits w 12 20 = imm20 := by
    intro opc hopc; dsimp
    have hlt12 : opc + rd * pow2 7 < pow2 12 := pack_lt opc rd (pow2 7) (pow2 5) hopc hrd
    have hre0 : opc + rd * pow2 7 + imm20 * pow2 12 = opc + (rd + imm20 * pow2 5) * pow2 7 := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux imm20 (pow2 5) (pow2 7), ← pow2_add 5 7, _root_.FieldLean.Core.uNat_add_assoc]
    have hre7 : opc + rd * pow2 7 + imm20 * pow2 12 = opc + rd * pow2 7 + imm20 * (pow2 7 * pow2 5) := by
      rw [← pow2_add 7 5]
    refine ⟨?_, ?_, ?_⟩
    · unfold getBits; have h1 : pow2 0 = 1 := rfl; rw [h1, ediv_eq_of_one, hre0]
      exact getBits_low opc _ (pow2 7) hopc hp7
    · unfold getBits; rw [hre7]
      exact getBits_middle opc rd imm20 (pow2 7) (pow2 5) hopc hrd hp7 hp5
    · unfold getBits; rw [getBits_high _ imm20 (pow2 12) hlt12 hp12]
      exact emod_eq_of_lt imm20 (pow2 20) himm
  cases op with
  | lui   =>
    have ⟨ho, hr, hi⟩ := hgen 0x37 (by decide)
    unfold encodeRv32iWord decodeRv32iWord; rw [ho, hr, hi]
  | auipc =>
    have ⟨ho, hr, hi⟩ := hgen 0x17 (by decide)
    unfold encodeRv32iWord decodeRv32iWord; rw [ho, hr, hi]

/-- **RV32I I-Type ALU (`ADDI`/`SLTI`/`SLTIU`/`XORI`/`ORI`/`ANDI`) Round-Trip** (0 axioms). -/
theorem rv32i_encode_decode_itype (op : IArithOp) (rd rs1 imm12 : Nat)
    (hrd : rd < 32) (hrs1 : rs1 < 32) (himm : imm12 < POW2_12) :
    decodeRv32iWord (encodeRv32iWord (.iArith op rd rs1 imm12)) =
      some (.iArith op rd rs1 imm12) := by
  have hp3 := pow2_pos 3; have hp5 := pow2_pos 5; have hp7 := pow2_pos 7
  have hp12 := pow2_pos 12; have hp15 := pow2_pos 15; have hp20 := pow2_pos 20
  have hgen : ∀ f3 : Nat, f3 < 8 →
      let w := 0x13 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + imm12 * pow2 20
      getBits w 0 7 = 0x13 ∧ getBits w 7 5 = rd ∧ getBits w 12 3 = f3 ∧
      getBits w 15 5 = rs1 ∧ getBits w 20 12 = imm12 := by
    intro f3 hf3; dsimp
    have hlt12 : 0x13 + rd * pow2 7 < pow2 12 := pack_lt 0x13 rd (pow2 7) (pow2 5) (by decide) hrd
    have hlt15 : 0x13 + rd * pow2 7 + f3 * pow2 12 < pow2 15 := pack_lt _ f3 (pow2 12) (pow2 3) hlt12 hf3
    have hlt20 : 0x13 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 < pow2 20 := pack_lt _ rs1 (pow2 15) (pow2 5) hlt15 hrs1
    have hre12 : 0x13 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + imm12 * pow2 20 =
        (0x13 + rd * pow2 7) + f3 * pow2 12 + (rs1 + imm12 * pow2 5) * (pow2 12 * pow2 3) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux imm12 (pow2 5) (pow2 12 * pow2 3), ← pow2_add 12 3, ← pow2_add 5 15, _root_.FieldLean.Core.uNat_add_assoc]
    have hre7 : 0x13 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + imm12 * pow2 20 =
        0x13 + rd * pow2 7 + (f3 + rs1 * pow2 3 + imm12 * pow2 8) * (pow2 7 * pow2 5) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux rs1 (pow2 3) (pow2 7 * pow2 5),
          _root_.FieldLean.Core.uNat_mul_assoc_aux imm12 (pow2 8) (pow2 7 * pow2 5), ← pow2_add 7 5, ← pow2_add 3 12,
          ← pow2_add 8 12, _root_.FieldLean.Core.uNat_add_assoc (0x13 + rd * pow2 7), _root_.FieldLean.Core.uNat_add_assoc (0x13 + rd * pow2 7)]
    have hre0 : 0x13 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + imm12 * pow2 20 =
        0x13 + (rd + f3 * pow2 5 + rs1 * pow2 8 + imm12 * pow2 13) * pow2 7 := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux f3 (pow2 5) (pow2 7),
          _root_.FieldLean.Core.uNat_mul_assoc_aux rs1 (pow2 8) (pow2 7), _root_.FieldLean.Core.uNat_mul_assoc_aux imm12 (pow2 13) (pow2 7),
          ← pow2_add 5 7, ← pow2_add 8 7, ← pow2_add 13 7,
          _root_.FieldLean.Core.uNat_add_assoc 0x13, _root_.FieldLean.Core.uNat_add_assoc 0x13, _root_.FieldLean.Core.uNat_add_assoc 0x13]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold getBits; have h1 : pow2 0 = 1 := rfl; rw [h1, ediv_eq_of_one, hre0]
      exact getBits_low 0x13 _ (pow2 7) (by decide) hp7
    · unfold getBits; rw [hre7]
      exact getBits_middle 0x13 rd _ (pow2 7) (pow2 5) (by decide) hrd hp7 hp5
    · unfold getBits; rw [hre12]
      exact getBits_middle (0x13 + rd * pow2 7) f3 _ (pow2 12) (pow2 3) hlt12 hf3 hp12 hp3
    · unfold getBits
      exact getBits_middle (0x13 + rd * pow2 7 + f3 * pow2 12) rs1 imm12 (pow2 15) (pow2 5) hlt15 hrs1 hp15 hp5
    · unfold getBits; rw [getBits_high _ imm12 (pow2 20) hlt20 hp20]
      exact emod_eq_of_lt imm12 (pow2 12) himm
  cases op with
  | addi  => have ⟨ho, hr, hf, h1, hi⟩ := hgen 0 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hr, hf, h1, hi]
  | slti  => have ⟨ho, hr, hf, h1, hi⟩ := hgen 2 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hr, hf, h1, hi]
  | sltiu => have ⟨ho, hr, hf, h1, hi⟩ := hgen 3 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hr, hf, h1, hi]
  | xori  => have ⟨ho, hr, hf, h1, hi⟩ := hgen 4 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hr, hf, h1, hi]
  | ori   => have ⟨ho, hr, hf, h1, hi⟩ := hgen 6 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hr, hf, h1, hi]
  | andi  => have ⟨ho, hr, hf, h1, hi⟩ := hgen 7 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hr, hf, h1, hi]

/-- **RV32I R-Type (10 ops) 32-Bit Binary Round-Trip** (0 axioms). -/
theorem rv32i_encode_decode_rtype (op : ROp) (rd rs1 rs2 : Nat)
    (hrd : rd < 32) (hrs1 : rs1 < 32) (hrs2 : rs2 < 32) :
    decodeRv32iWord (encodeRv32iWord (.rType op rd rs1 rs2)) =
      some (.rType op rd rs1 rs2) := by
  have hp3 := pow2_pos 3; have hp5 := pow2_pos 5; have hp7 := pow2_pos 7
  have hp12 := pow2_pos 12; have hp15 := pow2_pos 15; have hp20 := pow2_pos 20; have hp25 := pow2_pos 25
  have hgen : ∀ f3 f7 : Nat, f3 < 8 → f7 < 128 →
      let w := 0x33 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + f7 * pow2 25
      getBits w 0 7 = 0x33 ∧ getBits w 7 5 = rd ∧ getBits w 12 3 = f3 ∧
      getBits w 15 5 = rs1 ∧ getBits w 20 5 = rs2 ∧ getBits w 25 7 = f7 := by
    intro f3 f7 hf3 hf7; dsimp
    have hlt12 : 0x33 + rd * pow2 7 < pow2 12 := pack_lt 0x33 rd (pow2 7) (pow2 5) (by decide) hrd
    have hlt15 : 0x33 + rd * pow2 7 + f3 * pow2 12 < pow2 15 := pack_lt _ f3 (pow2 12) (pow2 3) hlt12 hf3
    have hlt20 : 0x33 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 < pow2 20 := pack_lt _ rs1 (pow2 15) (pow2 5) hlt15 hrs1
    have hlt25 : 0x33 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 < pow2 25 := pack_lt _ rs2 (pow2 20) (pow2 5) hlt20 hrs2
    have hre15 : 0x33 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + f7 * pow2 25 =
        (0x33 + rd * pow2 7 + f3 * pow2 12) + rs1 * pow2 15 + (rs2 + f7 * pow2 5) * (pow2 15 * pow2 5) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux f7 (pow2 5) (pow2 15 * pow2 5), ← pow2_add 15 5, ← pow2_add 5 20, _root_.FieldLean.Core.uNat_add_assoc]
    have hre12 : 0x33 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + f7 * pow2 25 =
        (0x33 + rd * pow2 7) + f3 * pow2 12 + (rs1 + rs2 * pow2 5 + f7 * pow2 10) * (pow2 12 * pow2 3) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux rs2 (pow2 5) (pow2 12 * pow2 3),
          _root_.FieldLean.Core.uNat_mul_assoc_aux f7 (pow2 10) (pow2 12 * pow2 3), ← pow2_add 12 3, ← pow2_add 5 15, ← pow2_add 10 15,
          _root_.FieldLean.Core.uNat_add_assoc (0x33 + rd * pow2 7 + f3 * pow2 12), _root_.FieldLean.Core.uNat_add_assoc (0x33 + rd * pow2 7 + f3 * pow2 12)]
    have hre7 : 0x33 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + f7 * pow2 25 =
        0x33 + rd * pow2 7 + (f3 + rs1 * pow2 3 + rs2 * pow2 8 + f7 * pow2 13) * (pow2 7 * pow2 5) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux rs1 (pow2 3) (pow2 7 * pow2 5),
          _root_.FieldLean.Core.uNat_mul_assoc_aux rs2 (pow2 8) (pow2 7 * pow2 5), _root_.FieldLean.Core.uNat_mul_assoc_aux f7 (pow2 13) (pow2 7 * pow2 5),
          ← pow2_add 7 5, ← pow2_add 3 12, ← pow2_add 8 12, ← pow2_add 13 12,
          _root_.FieldLean.Core.uNat_add_assoc (0x33 + rd * pow2 7), _root_.FieldLean.Core.uNat_add_assoc (0x33 + rd * pow2 7), _root_.FieldLean.Core.uNat_add_assoc (0x33 + rd * pow2 7)]
    have hre0 : 0x33 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + f7 * pow2 25 =
        0x33 + (rd + f3 * pow2 5 + rs1 * pow2 8 + rs2 * pow2 13 + f7 * pow2 18) * pow2 7 := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux f3 (pow2 5) (pow2 7),
          _root_.FieldLean.Core.uNat_mul_assoc_aux rs1 (pow2 8) (pow2 7), _root_.FieldLean.Core.uNat_mul_assoc_aux rs2 (pow2 13) (pow2 7), _root_.FieldLean.Core.uNat_mul_assoc_aux f7 (pow2 18) (pow2 7),
          ← pow2_add 5 7, ← pow2_add 8 7, ← pow2_add 13 7, ← pow2_add 18 7,
          _root_.FieldLean.Core.uNat_add_assoc 0x33, _root_.FieldLean.Core.uNat_add_assoc 0x33, _root_.FieldLean.Core.uNat_add_assoc 0x33, _root_.FieldLean.Core.uNat_add_assoc 0x33]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold getBits; have h1 : pow2 0 = 1 := rfl; rw [h1, ediv_eq_of_one, hre0]
      exact getBits_low 0x33 _ (pow2 7) (by decide) hp7
    · unfold getBits; rw [hre7]
      exact getBits_middle 0x33 rd _ (pow2 7) (pow2 5) (by decide) hrd hp7 hp5
    · unfold getBits; rw [hre12]
      exact getBits_middle (0x33 + rd * pow2 7) f3 _ (pow2 12) (pow2 3) hlt12 hf3 hp12 hp3
    · unfold getBits; rw [hre15]
      exact getBits_middle (0x33 + rd * pow2 7 + f3 * pow2 12) rs1 _ (pow2 15) (pow2 5) hlt15 hrs1 hp15 hp5
    · unfold getBits
      exact getBits_middle (0x33 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15) rs2 f7 (pow2 20) (pow2 5) hlt20 hrs2 hp20 hp5
    · unfold getBits; rw [getBits_high _ f7 (pow2 25) hlt25 hp25]
      exact emod_eq_of_lt f7 (pow2 7) hf7
  have hdec33 : ∀ (w f3 f7 : Nat),
      getBits w 0 7 = 0x33 → getBits w 7 5 = rd → getBits w 12 3 = f3 →
      getBits w 15 5 = rs1 → getBits w 20 5 = rs2 → getBits w 25 7 = f7 →
      decodeRv32iWord w = match f3, f7 with
        | 0, 0x00 => some (.rType .add rd rs1 rs2)
        | 0, 0x20 => some (.rType .sub rd rs1 rs2)
        | 1, 0x00 => some (.rType .sll rd rs1 rs2)
        | 2, 0x00 => some (.rType .slt rd rs1 rs2)
        | 3, 0x00 => some (.rType .sltu rd rs1 rs2)
        | 4, 0x00 => some (.rType .xor rd rs1 rs2)
        | 5, 0x00 => some (.rType .srl rd rs1 rs2)
        | 5, 0x20 => some (.rType .sra rd rs1 rs2)
        | 6, 0x00 => some (.rType .or rd rs1 rs2)
        | 7, 0x00 => some (.rType .and rd rs1 rs2)
        | _, _ => none := by
    intro w f3 f7 ho hr h3 h1 h2 h7
    unfold decodeRv32iWord; rw [ho, hr, h3, h1, h2, h7]
  cases op with
  | add  => have ⟨ho, hr, h3, h1, h2, h7⟩ := hgen 0 0x00 (by decide) (by decide); exact hdec33 _ 0 0x00 ho hr h3 h1 h2 h7
  | sub  => have ⟨ho, hr, h3, h1, h2, h7⟩ := hgen 0 0x20 (by decide) (by decide); exact hdec33 _ 0 0x20 ho hr h3 h1 h2 h7
  | sll  => have ⟨ho, hr, h3, h1, h2, h7⟩ := hgen 1 0x00 (by decide) (by decide); exact hdec33 _ 1 0x00 ho hr h3 h1 h2 h7
  | slt  => have ⟨ho, hr, h3, h1, h2, h7⟩ := hgen 2 0x00 (by decide) (by decide); exact hdec33 _ 2 0x00 ho hr h3 h1 h2 h7
  | sltu => have ⟨ho, hr, h3, h1, h2, h7⟩ := hgen 3 0x00 (by decide) (by decide); exact hdec33 _ 3 0x00 ho hr h3 h1 h2 h7
  | xor  => have ⟨ho, hr, h3, h1, h2, h7⟩ := hgen 4 0x00 (by decide) (by decide); exact hdec33 _ 4 0x00 ho hr h3 h1 h2 h7
  | srl  => have ⟨ho, hr, h3, h1, h2, h7⟩ := hgen 5 0x00 (by decide) (by decide); exact hdec33 _ 5 0x00 ho hr h3 h1 h2 h7
  | sra  => have ⟨ho, hr, h3, h1, h2, h7⟩ := hgen 5 0x20 (by decide) (by decide); exact hdec33 _ 5 0x20 ho hr h3 h1 h2 h7
  | or   => have ⟨ho, hr, h3, h1, h2, h7⟩ := hgen 6 0x00 (by decide) (by decide); exact hdec33 _ 6 0x00 ho hr h3 h1 h2 h7
  | and  => have ⟨ho, hr, h3, h1, h2, h7⟩ := hgen 7 0x00 (by decide) (by decide); exact hdec33 _ 7 0x00 ho hr h3 h1 h2 h7

/-- **RV32I Load (`LB`/`LH`/`LW`/`LBU`/`LHU`) 32-Bit Binary Round-Trip** (0 axioms). -/
theorem rv32i_encode_decode_load (op : LoadOp) (rd rs1 imm12 : Nat)
    (hrd : rd < 32) (hrs1 : rs1 < 32) (himm : imm12 < POW2_12) :
    decodeRv32iWord (encodeRv32iWord (.load op rd rs1 imm12)) = some (.load op rd rs1 imm12) := by
  have hp3 := pow2_pos 3; have hp5 := pow2_pos 5; have hp7 := pow2_pos 7
  have hp12 := pow2_pos 12; have hp15 := pow2_pos 15; have hp20 := pow2_pos 20
  have hgen : ∀ f3 : Nat, f3 < 8 →
      let w := 0x03 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + imm12 * pow2 20
      getBits w 0 7 = 0x03 ∧ getBits w 7 5 = rd ∧ getBits w 12 3 = f3 ∧
      getBits w 15 5 = rs1 ∧ getBits w 20 12 = imm12 := by
    intro f3 hf3; dsimp
    have hlt12 : 0x03 + rd * pow2 7 < pow2 12 := pack_lt 0x03 rd (pow2 7) (pow2 5) (by decide) hrd
    have hlt15 : 0x03 + rd * pow2 7 + f3 * pow2 12 < pow2 15 := pack_lt _ f3 (pow2 12) (pow2 3) hlt12 hf3
    have hlt20 : 0x03 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 < pow2 20 := pack_lt _ rs1 (pow2 15) (pow2 5) hlt15 hrs1
    have hre12 : 0x03 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + imm12 * pow2 20 =
        (0x03 + rd * pow2 7) + f3 * pow2 12 + (rs1 + imm12 * pow2 5) * (pow2 12 * pow2 3) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux imm12 (pow2 5) (pow2 12 * pow2 3), ← pow2_add 12 3, ← pow2_add 5 15, _root_.FieldLean.Core.uNat_add_assoc]
    have hre7 : 0x03 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + imm12 * pow2 20 =
        0x03 + rd * pow2 7 + (f3 + rs1 * pow2 3 + imm12 * pow2 8) * (pow2 7 * pow2 5) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux rs1 (pow2 3) (pow2 7 * pow2 5),
          _root_.FieldLean.Core.uNat_mul_assoc_aux imm12 (pow2 8) (pow2 7 * pow2 5), ← pow2_add 7 5, ← pow2_add 3 12,
          ← pow2_add 8 12, _root_.FieldLean.Core.uNat_add_assoc (0x03 + rd * pow2 7), _root_.FieldLean.Core.uNat_add_assoc (0x03 + rd * pow2 7)]
    have hre0 : 0x03 + rd * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + imm12 * pow2 20 =
        0x03 + (rd + f3 * pow2 5 + rs1 * pow2 8 + imm12 * pow2 13) * pow2 7 := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux f3 (pow2 5) (pow2 7),
          _root_.FieldLean.Core.uNat_mul_assoc_aux rs1 (pow2 8) (pow2 7), _root_.FieldLean.Core.uNat_mul_assoc_aux imm12 (pow2 13) (pow2 7),
          ← pow2_add 5 7, ← pow2_add 8 7, ← pow2_add 13 7,
          _root_.FieldLean.Core.uNat_add_assoc 0x03, _root_.FieldLean.Core.uNat_add_assoc 0x03, _root_.FieldLean.Core.uNat_add_assoc 0x03]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold getBits; have h1 : pow2 0 = 1 := rfl; rw [h1, ediv_eq_of_one, hre0]
      exact getBits_low 0x03 _ (pow2 7) (by decide) hp7
    · unfold getBits; rw [hre7]
      exact getBits_middle 0x03 rd _ (pow2 7) (pow2 5) (by decide) hrd hp7 hp5
    · unfold getBits; rw [hre12]
      exact getBits_middle (0x03 + rd * pow2 7) f3 _ (pow2 12) (pow2 3) hlt12 hf3 hp12 hp3
    · unfold getBits
      exact getBits_middle (0x03 + rd * pow2 7 + f3 * pow2 12) rs1 imm12 (pow2 15) (pow2 5) hlt15 hrs1 hp15 hp5
    · unfold getBits; rw [getBits_high _ imm12 (pow2 20) hlt20 hp20]
      exact emod_eq_of_lt imm12 (pow2 12) himm
  cases op with
  | lb  => have ⟨ho, hr, hf, h1, hi⟩ := hgen 0 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hr, hf, h1, hi]
  | lh  => have ⟨ho, hr, hf, h1, hi⟩ := hgen 1 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hr, hf, h1, hi]
  | lw  => have ⟨ho, hr, hf, h1, hi⟩ := hgen 2 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hr, hf, h1, hi]
  | lbu => have ⟨ho, hr, hf, h1, hi⟩ := hgen 4 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hr, hf, h1, hi]
  | lhu => have ⟨ho, hr, hf, h1, hi⟩ := hgen 5 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hr, hf, h1, hi]

/-- **RV32I Store (`SB`/`SH`/`SW`) 32-Bit Binary Round-Trip** (0 axioms). -/
theorem rv32i_encode_decode_store (op : StoreOp) (rs1 rs2 imm12 : Nat)
    (hrs1 : rs1 < 32) (hrs2 : rs2 < 32) (himm : imm12 < POW2_12) :
    decodeRv32iWord (encodeRv32iWord (.store op rs1 rs2 imm12)) =
      some (.store op rs1 rs2 imm12) := by
  have hp3 := pow2_pos 3; have hp5 := pow2_pos 5; have hp7 := pow2_pos 7
  have hp12 := pow2_pos 12; have hp15 := pow2_pos 15; have hp20 := pow2_pos 20; have hp25 := pow2_pos 25
  let b4_0 := getBits imm12 0 5
  let b11_5 := getBits imm12 5 7
  have hb4_lt : b4_0 < pow2 5 := emod_lt _ _ hp5
  have hb11_lt : b11_5 < pow2 7 := emod_lt _ _ hp7
  have hre_imm : b4_0 + b11_5 * pow2 5 = imm12 := by
    have hc := getBits_concat imm12 0 5 7
    have h12 : getBits imm12 0 12 = imm12 := by
      unfold getBits; have h1 : pow2 0 = 1 := rfl; rw [h1, ediv_eq_of_one]
      exact emod_eq_of_lt imm12 (pow2 12) himm
    rw [hc, h12]
  have hgen : ∀ f3 : Nat, f3 < 8 →
      let w := 0x23 + b4_0 * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b11_5 * pow2 25
      getBits w 0 7 = 0x23 ∧ getBits w 7 5 = b4_0 ∧ getBits w 12 3 = f3 ∧
      getBits w 15 5 = rs1 ∧ getBits w 20 5 = rs2 ∧ getBits w 25 7 = b11_5 := by
    intro f3 hf3; dsimp
    have hlt12 : 0x23 + b4_0 * pow2 7 < pow2 12 := pack_lt 0x23 b4_0 (pow2 7) (pow2 5) (by decide) hb4_lt
    have hlt15 : 0x23 + b4_0 * pow2 7 + f3 * pow2 12 < pow2 15 := pack_lt _ f3 (pow2 12) (pow2 3) hlt12 hf3
    have hlt20 : 0x23 + b4_0 * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 < pow2 20 := pack_lt _ rs1 (pow2 15) (pow2 5) hlt15 hrs1
    have hlt25 : 0x23 + b4_0 * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 < pow2 25 := pack_lt _ rs2 (pow2 20) (pow2 5) hlt20 hrs2
    have hre15 : 0x23 + b4_0 * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b11_5 * pow2 25 =
        (0x23 + b4_0 * pow2 7 + f3 * pow2 12) + rs1 * pow2 15 + (rs2 + b11_5 * pow2 5) * (pow2 15 * pow2 5) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux b11_5 (pow2 5) (pow2 15 * pow2 5), ← pow2_add 15 5, ← pow2_add 5 20, _root_.FieldLean.Core.uNat_add_assoc]
    have hre12 : 0x23 + b4_0 * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b11_5 * pow2 25 =
        (0x23 + b4_0 * pow2 7) + f3 * pow2 12 + (rs1 + rs2 * pow2 5 + b11_5 * pow2 10) * (pow2 12 * pow2 3) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux rs2 (pow2 5) (pow2 12 * pow2 3),
          _root_.FieldLean.Core.uNat_mul_assoc_aux b11_5 (pow2 10) (pow2 12 * pow2 3), ← pow2_add 12 3, ← pow2_add 5 15, ← pow2_add 10 15,
          _root_.FieldLean.Core.uNat_add_assoc (0x23 + b4_0 * pow2 7 + f3 * pow2 12), _root_.FieldLean.Core.uNat_add_assoc (0x23 + b4_0 * pow2 7 + f3 * pow2 12)]
    have hre7 : 0x23 + b4_0 * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b11_5 * pow2 25 =
        0x23 + b4_0 * pow2 7 + (f3 + rs1 * pow2 3 + rs2 * pow2 8 + b11_5 * pow2 13) * (pow2 7 * pow2 5) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux rs1 (pow2 3) (pow2 7 * pow2 5),
          _root_.FieldLean.Core.uNat_mul_assoc_aux rs2 (pow2 8) (pow2 7 * pow2 5), _root_.FieldLean.Core.uNat_mul_assoc_aux b11_5 (pow2 13) (pow2 7 * pow2 5),
          ← pow2_add 7 5, ← pow2_add 3 12, ← pow2_add 8 12, ← pow2_add 13 12,
          _root_.FieldLean.Core.uNat_add_assoc (0x23 + b4_0 * pow2 7), _root_.FieldLean.Core.uNat_add_assoc (0x23 + b4_0 * pow2 7), _root_.FieldLean.Core.uNat_add_assoc (0x23 + b4_0 * pow2 7)]
    have hre0 : 0x23 + b4_0 * pow2 7 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b11_5 * pow2 25 =
        0x23 + (b4_0 + f3 * pow2 5 + rs1 * pow2 8 + rs2 * pow2 13 + b11_5 * pow2 18) * pow2 7 := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux f3 (pow2 5) (pow2 7),
          _root_.FieldLean.Core.uNat_mul_assoc_aux rs1 (pow2 8) (pow2 7), _root_.FieldLean.Core.uNat_mul_assoc_aux rs2 (pow2 13) (pow2 7), _root_.FieldLean.Core.uNat_mul_assoc_aux b11_5 (pow2 18) (pow2 7),
          ← pow2_add 5 7, ← pow2_add 8 7, ← pow2_add 13 7, ← pow2_add 18 7,
          _root_.FieldLean.Core.uNat_add_assoc 0x23, _root_.FieldLean.Core.uNat_add_assoc 0x23, _root_.FieldLean.Core.uNat_add_assoc 0x23, _root_.FieldLean.Core.uNat_add_assoc 0x23]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold getBits; have h1 : pow2 0 = 1 := rfl; rw [h1, ediv_eq_of_one, hre0]
      exact getBits_low 0x23 _ (pow2 7) (by decide) hp7
    · unfold getBits; rw [hre7]
      exact getBits_middle 0x23 b4_0 _ (pow2 7) (pow2 5) (by decide) hb4_lt hp7 hp5
    · unfold getBits; rw [hre12]
      exact getBits_middle (0x23 + b4_0 * pow2 7) f3 _ (pow2 12) (pow2 3) hlt12 hf3 hp12 hp3
    · unfold getBits; rw [hre15]
      exact getBits_middle (0x23 + b4_0 * pow2 7 + f3 * pow2 12) rs1 _ (pow2 15) (pow2 5) hlt15 hrs1 hp15 hp5
    · unfold getBits
      exact getBits_middle (0x23 + b4_0 * pow2 7 + f3 * pow2 12 + rs1 * pow2 15) rs2 b11_5 (pow2 20) (pow2 5) hlt20 hrs2 hp20 hp5
    · unfold getBits; rw [getBits_high _ b11_5 (pow2 25) hlt25 hp25]
      exact emod_eq_of_lt b11_5 (pow2 7) hb11_lt
  cases op with
  | sb => have ⟨ho, hb4, h3, h1, h2, hb11⟩ := hgen 0 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hb4, h3, h1, h2, hb11, hre_imm]
  | sh => have ⟨ho, hb4, h3, h1, h2, hb11⟩ := hgen 1 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hb4, h3, h1, h2, hb11, hre_imm]
  | sw => have ⟨ho, hb4, h3, h1, h2, hb11⟩ := hgen 2 (by decide); unfold decodeRv32iWord encodeRv32iWord; rw [ho, hb4, h3, h1, h2, hb11, hre_imm]

/-- **RV32I B-Type (`BEQ`/`BNE`/`BLT`/`BGE`/`BLTU`/`BGEU`) Round-Trip**
    including immediate scrambling `[12|10:5]` + `[4:1|11]` (0 axioms). -/
theorem rv32i_encode_decode_branch (op : BOp) (rs1 rs2 imm13 : Nat)
    (hrs1 : rs1 < 32) (hrs2 : rs2 < 32) (himm : imm13 < POW2_13)
    (halign : emod imm13 2 = 0) :
    decodeRv32iWord (encodeRv32iWord (.bType op rs1 rs2 imm13)) =
      some (.bType op rs1 rs2 imm13) := by
  have hp1 := pow2_pos 1; have hp3 := pow2_pos 3; have hp4 := pow2_pos 4
  have hp5 := pow2_pos 5; have hp6 := pow2_pos 6; have hp7 := pow2_pos 7
  have hp8 := pow2_pos 8; have hp12 := pow2_pos 12; have hp15 := pow2_pos 15
  have hp20 := pow2_pos 20; have hp25 := pow2_pos 25; have hp31 := pow2_pos 31
  let b11 := getBits imm13 11 1; let b4_1 := getBits imm13 1 4
  let b10_5 := getBits imm13 5 6; let b12 := getBits imm13 12 1
  have hb11_lt : b11 < pow2 1 := emod_lt _ _ hp1
  have hb4_lt : b4_1 < pow2 4 := emod_lt _ _ hp4
  have hb10_lt : b10_5 < pow2 6 := emod_lt _ _ hp6
  have hb12_lt : b12 < pow2 1 := emod_lt _ _ hp1
  have hre_imm : b4_1 * pow2 1 + b10_5 * pow2 5 + b11 * pow2 11 + b12 * pow2 12 = imm13 := by
    have hb0 : getBits imm13 0 1 = 0 := by
      unfold getBits; have h1 : pow2 0 = 1 := rfl; rw [h1, ediv_eq_of_one]; exact halign
    have hc1 : getBits imm13 0 1 + b4_1 * pow2 1 = getBits imm13 0 5 := getBits_concat imm13 0 1 4
    have hc2 : getBits imm13 0 5 + b10_5 * pow2 5 = getBits imm13 0 11 := getBits_concat imm13 0 5 6
    have hc3 : getBits imm13 0 11 + b11 * pow2 11 = getBits imm13 0 12 := getBits_concat imm13 0 11 1
    have hc4 : getBits imm13 0 12 + b12 * pow2 12 = getBits imm13 0 13 := getBits_concat imm13 0 12 1
    have hc5 : getBits imm13 0 13 = imm13 := by
      unfold getBits; have h1 : pow2 0 = 1 := rfl; rw [h1, ediv_eq_of_one]
      exact emod_eq_of_lt imm13 (pow2 13) himm
    rw [hb0, Nat.zero_add] at hc1
    rw [hc1, hc2, hc3, hc4, hc5]
  have hgen : ∀ f3 : Nat, f3 < 8 →
      let w := 0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15 +
               rs2 * pow2 20 + b10_5 * pow2 25 + b12 * pow2 31
      getBits w 0 7 = 0x63 ∧ getBits w 7 1 = b11 ∧ getBits w 8 4 = b4_1 ∧
      getBits w 12 3 = f3 ∧ getBits w 15 5 = rs1 ∧ getBits w 20 5 = rs2 ∧
      getBits w 25 6 = b10_5 ∧ getBits w 31 1 = b12 := by
    intro f3 hf3; dsimp
    have hlt8  : 0x63 + b11 * pow2 7 < pow2 8 := pack_lt 0x63 b11 (pow2 7) (pow2 1) (by decide) hb11_lt
    have hlt12 : 0x63 + b11 * pow2 7 + b4_1 * pow2 8 < pow2 12 := pack_lt _ b4_1 (pow2 8) (pow2 4) hlt8 hb4_lt
    have hlt15 : 0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 < pow2 15 := pack_lt _ f3 (pow2 12) (pow2 3) hlt12 hf3
    have hlt20 : 0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15 < pow2 20 := pack_lt _ rs1 (pow2 15) (pow2 5) hlt15 hrs1
    have hlt25 : 0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 < pow2 25 := pack_lt _ rs2 (pow2 20) (pow2 5) hlt20 hrs2
    have hlt31 : 0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b10_5 * pow2 25 < pow2 31 := pack_lt _ b10_5 (pow2 25) (pow2 6) hlt25 hb10_lt
    have hre20 : 0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b10_5 * pow2 25 + b12 * pow2 31 =
        (0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15) + rs2 * pow2 20 +
        (b10_5 + b12 * pow2 6) * (pow2 20 * pow2 5) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux b12 (pow2 6) (pow2 20 * pow2 5), ← pow2_add 20 5, ← pow2_add 6 25, _root_.FieldLean.Core.uNat_add_assoc]
    have hre15 : 0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b10_5 * pow2 25 + b12 * pow2 31 =
        (0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12) + rs1 * pow2 15 +
        (rs2 + b10_5 * pow2 5 + b12 * pow2 11) * (pow2 15 * pow2 5) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux b10_5 (pow2 5) (pow2 15 * pow2 5),
          _root_.FieldLean.Core.uNat_mul_assoc_aux b12 (pow2 11) (pow2 15 * pow2 5), ← pow2_add 15 5, ← pow2_add 5 20, ← pow2_add 11 20,
          _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15),
          _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15)]
    have hre12 : 0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b10_5 * pow2 25 + b12 * pow2 31 =
        (0x63 + b11 * pow2 7 + b4_1 * pow2 8) + f3 * pow2 12 +
        (rs1 + rs2 * pow2 5 + b10_5 * pow2 10 + b12 * pow2 16) * (pow2 12 * pow2 3) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux rs2 (pow2 5) (pow2 12 * pow2 3),
          _root_.FieldLean.Core.uNat_mul_assoc_aux b10_5 (pow2 10) (pow2 12 * pow2 3), _root_.FieldLean.Core.uNat_mul_assoc_aux b12 (pow2 16) (pow2 12 * pow2 3),
          ← pow2_add 12 3, ← pow2_add 5 15, ← pow2_add 10 15, ← pow2_add 16 15,
          _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12),
          _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12),
          _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12)]
    have hre8 : 0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b10_5 * pow2 25 + b12 * pow2 31 =
        (0x63 + b11 * pow2 7) + b4_1 * pow2 8 +
        (f3 + rs1 * pow2 3 + rs2 * pow2 8 + b10_5 * pow2 13 + b12 * pow2 19) * (pow2 8 * pow2 4) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux rs1 (pow2 3) (pow2 8 * pow2 4),
          _root_.FieldLean.Core.uNat_mul_assoc_aux rs2 (pow2 8) (pow2 8 * pow2 4), _root_.FieldLean.Core.uNat_mul_assoc_aux b10_5 (pow2 13) (pow2 8 * pow2 4),
          _root_.FieldLean.Core.uNat_mul_assoc_aux b12 (pow2 19) (pow2 8 * pow2 4), ← pow2_add 8 4, ← pow2_add 3 12,
          ← pow2_add 8 12, ← pow2_add 13 12, ← pow2_add 19 12,
          _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7 + b4_1 * pow2 8),
          _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7 + b4_1 * pow2 8),
          _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7 + b4_1 * pow2 8),
          _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7 + b4_1 * pow2 8)]
    have hre7 : 0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b10_5 * pow2 25 + b12 * pow2 31 =
        0x63 + b11 * pow2 7 +
        (b4_1 + f3 * pow2 4 + rs1 * pow2 7 + rs2 * pow2 12 + b10_5 * pow2 17 + b12 * pow2 23) * (pow2 7 * pow2 1) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul,
          _root_.FieldLean.Core.uNat_mul_assoc_aux f3 (pow2 4) (pow2 7 * pow2 1), _root_.FieldLean.Core.uNat_mul_assoc_aux rs1 (pow2 7) (pow2 7 * pow2 1),
          _root_.FieldLean.Core.uNat_mul_assoc_aux rs2 (pow2 12) (pow2 7 * pow2 1), _root_.FieldLean.Core.uNat_mul_assoc_aux b10_5 (pow2 17) (pow2 7 * pow2 1),
          _root_.FieldLean.Core.uNat_mul_assoc_aux b12 (pow2 23) (pow2 7 * pow2 1), ← pow2_add 7 1, ← pow2_add 4 8,
          ← pow2_add 7 8, ← pow2_add 12 8, ← pow2_add 17 8, ← pow2_add 23 8,
          _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7), _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7),
          _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7), _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7),
          _root_.FieldLean.Core.uNat_add_assoc (0x63 + b11 * pow2 7)]
    have hre0 : 0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20 + b10_5 * pow2 25 + b12 * pow2 31 =
        0x63 + (b11 + b4_1 * pow2 1 + f3 * pow2 5 + rs1 * pow2 8 + rs2 * pow2 13 + b10_5 * pow2 18 + b12 * pow2 24) * pow2 7 := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul,
          _root_.FieldLean.Core.uNat_mul_assoc_aux b4_1 (pow2 1) (pow2 7), _root_.FieldLean.Core.uNat_mul_assoc_aux f3 (pow2 5) (pow2 7),
          _root_.FieldLean.Core.uNat_mul_assoc_aux rs1 (pow2 8) (pow2 7), _root_.FieldLean.Core.uNat_mul_assoc_aux rs2 (pow2 13) (pow2 7),
          _root_.FieldLean.Core.uNat_mul_assoc_aux b10_5 (pow2 18) (pow2 7), _root_.FieldLean.Core.uNat_mul_assoc_aux b12 (pow2 24) (pow2 7),
          ← pow2_add 1 7, ← pow2_add 5 7, ← pow2_add 8 7, ← pow2_add 13 7, ← pow2_add 18 7, ← pow2_add 24 7,
          _root_.FieldLean.Core.uNat_add_assoc 0x63, _root_.FieldLean.Core.uNat_add_assoc 0x63, _root_.FieldLean.Core.uNat_add_assoc 0x63, _root_.FieldLean.Core.uNat_add_assoc 0x63, _root_.FieldLean.Core.uNat_add_assoc 0x63, _root_.FieldLean.Core.uNat_add_assoc 0x63]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold getBits; have h1 : pow2 0 = 1 := rfl; rw [h1, ediv_eq_of_one, hre0]
      exact getBits_low 0x63 _ (pow2 7) (by decide) hp7
    · unfold getBits; rw [hre7]
      exact getBits_middle 0x63 b11 _ (pow2 7) (pow2 1) (by decide) hb11_lt hp7 hp1
    · unfold getBits; rw [hre8]
      exact getBits_middle (0x63 + b11 * pow2 7) b4_1 _ (pow2 8) (pow2 4) hlt8 hb4_lt hp8 hp4
    · unfold getBits; rw [hre12]
      exact getBits_middle (0x63 + b11 * pow2 7 + b4_1 * pow2 8) f3 _ (pow2 12) (pow2 3) hlt12 hf3 hp12 hp3
    · unfold getBits; rw [hre15]
      exact getBits_middle (0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12) rs1 _ (pow2 15) (pow2 5) hlt15 hrs1 hp15 hp5
    · unfold getBits; rw [hre20]
      exact getBits_middle (0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15) rs2 _ (pow2 20) (pow2 5) hlt20 hrs2 hp20 hp5
    · unfold getBits
      exact getBits_middle (0x63 + b11 * pow2 7 + b4_1 * pow2 8 + f3 * pow2 12 + rs1 * pow2 15 + rs2 * pow2 20) b10_5 b12 (pow2 25) (pow2 6) hlt25 hb10_lt hp25 hp6
    · unfold getBits; rw [getBits_high _ b12 (pow2 31) hlt31 hp31]
      exact emod_eq_of_lt b12 (pow2 1) hb12_lt
  have hdec63 : ∀ (w f3 : Nat),
      getBits w 0 7 = 0x63 → getBits w 7 1 = b11 → getBits w 8 4 = b4_1 →
      getBits w 12 3 = f3 → getBits w 15 5 = rs1 → getBits w 20 5 = rs2 →
      getBits w 25 6 = b10_5 → getBits w 31 1 = b12 →
      decodeRv32iWord w = match f3 with
        | 0 => some (.bType .beq rs1 rs2 imm13)
        | 1 => some (.bType .bne rs1 rs2 imm13)
        | 4 => some (.bType .blt rs1 rs2 imm13)
        | 5 => some (.bType .bge rs1 rs2 imm13)
        | 6 => some (.bType .bltu rs1 rs2 imm13)
        | 7 => some (.bType .bgeu rs1 rs2 imm13)
        | _ => none := by
    intro w f3 ho h11 h4 h3 h1 h2 h10 h12
    unfold decodeRv32iWord; rw [ho, h11, h4, h3, h1, h2, h10, h12, hre_imm]
  cases op with
  | beq  => have ⟨ho, h11, h4, h3, h1, h2, h10, h12⟩ := hgen 0 (by decide); exact hdec63 _ 0 ho h11 h4 h3 h1 h2 h10 h12
  | bne  => have ⟨ho, h11, h4, h3, h1, h2, h10, h12⟩ := hgen 1 (by decide); exact hdec63 _ 1 ho h11 h4 h3 h1 h2 h10 h12
  | blt  => have ⟨ho, h11, h4, h3, h1, h2, h10, h12⟩ := hgen 4 (by decide); exact hdec63 _ 4 ho h11 h4 h3 h1 h2 h10 h12
  | bge  => have ⟨ho, h11, h4, h3, h1, h2, h10, h12⟩ := hgen 5 (by decide); exact hdec63 _ 5 ho h11 h4 h3 h1 h2 h10 h12
  | bltu => have ⟨ho, h11, h4, h3, h1, h2, h10, h12⟩ := hgen 6 (by decide); exact hdec63 _ 6 ho h11 h4 h3 h1 h2 h10 h12
  | bgeu => have ⟨ho, h11, h4, h3, h1, h2, h10, h12⟩ := hgen 7 (by decide); exact hdec63 _ 7 ho h11 h4 h3 h1 h2 h10 h12

/-- **RV32I J-Type (`JAL`) Round-Trip** including immediate scrambling `[20|10:1|11|19:12]` (0 axioms). -/
theorem rv32i_encode_decode_jal (rd imm21 : Nat)
    (hrd : rd < 32) (himm : imm21 < POW2_21) (halign : emod imm21 2 = 0) :
    decodeRv32iWord (encodeRv32iWord (.jType rd imm21)) = some (.jType rd imm21) := by
  have hp1 := pow2_pos 1; have hp5 := pow2_pos 5; have hp7 := pow2_pos 7
  have hp8 := pow2_pos 8; have hp10 := pow2_pos 10; have hp12 := pow2_pos 12
  have hp20 := pow2_pos 20; have hp21 := pow2_pos 21; have hp31 := pow2_pos 31
  let b19_12 := getBits imm21 12 8; let b11 := getBits imm21 11 1
  let b10_1 := getBits imm21 1 10; let b20 := getBits imm21 20 1
  have hb19_lt : b19_12 < pow2 8 := emod_lt _ _ hp8
  have hb11_lt : b11 < pow2 1 := emod_lt _ _ hp1
  have hb10_lt : b10_1 < pow2 10 := emod_lt _ _ hp10
  have hb20_lt : b20 < pow2 1 := emod_lt _ _ hp1
  have hre_imm : b10_1 * pow2 1 + b11 * pow2 11 + b19_12 * pow2 12 + b20 * pow2 20 = imm21 := by
    have hb0 : getBits imm21 0 1 = 0 := by
      unfold getBits; have h1 : pow2 0 = 1 := rfl; rw [h1, ediv_eq_of_one]; exact halign
    have hc1 : getBits imm21 0 1 + b10_1 * pow2 1 = getBits imm21 0 11 := getBits_concat imm21 0 1 10
    have hc2 : getBits imm21 0 11 + b11 * pow2 11 = getBits imm21 0 12 := getBits_concat imm21 0 11 1
    have hc3 : getBits imm21 0 12 + b19_12 * pow2 12 = getBits imm21 0 20 := getBits_concat imm21 0 12 8
    have hc4 : getBits imm21 0 20 + b20 * pow2 20 = getBits imm21 0 21 := getBits_concat imm21 0 20 1
    have hc5 : getBits imm21 0 21 = imm21 := by
      unfold getBits; have h1 : pow2 0 = 1 := rfl; rw [h1, ediv_eq_of_one]
      exact emod_eq_of_lt imm21 (pow2 21) himm
    rw [hb0, Nat.zero_add] at hc1
    rw [hc1, hc2, hc3, hc4, hc5]
  have hlt12 : 0x6F + rd * pow2 7 < pow2 12 := pack_lt 0x6F rd (pow2 7) (pow2 5) (by decide) hrd
  have hlt20 : 0x6F + rd * pow2 7 + b19_12 * pow2 12 < pow2 20 := pack_lt _ b19_12 (pow2 12) (pow2 8) hlt12 hb19_lt
  have hlt21 : 0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 < pow2 21 := pack_lt _ b11 (pow2 20) (pow2 1) hlt20 hb11_lt
  have hlt31 : 0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 + b10_1 * pow2 21 < pow2 31 := pack_lt _ b10_1 (pow2 21) (pow2 10) hlt21 hb10_lt
  have hre12 : 0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 + b10_1 * pow2 21 + b20 * pow2 31 =
      (0x6F + rd * pow2 7) + b19_12 * pow2 12 + (b11 + b10_1 * pow2 1 + b20 * pow2 11) * (pow2 12 * pow2 8) := by
    rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux b10_1 (pow2 1) (pow2 12 * pow2 8),
        _root_.FieldLean.Core.uNat_mul_assoc_aux b20 (pow2 11) (pow2 12 * pow2 8), ← pow2_add 12 8, ← pow2_add 1 20, ← pow2_add 11 20,
        _root_.FieldLean.Core.uNat_add_assoc (0x6F + rd * pow2 7 + b19_12 * pow2 12), _root_.FieldLean.Core.uNat_add_assoc (0x6F + rd * pow2 7 + b19_12 * pow2 12)]
  have hre7 : 0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 + b10_1 * pow2 21 + b20 * pow2 31 =
      0x6F + rd * pow2 7 + (b19_12 + b11 * pow2 8 + b10_1 * pow2 9 + b20 * pow2 19) * (pow2 7 * pow2 5) := by
    rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux b11 (pow2 8) (pow2 7 * pow2 5),
        _root_.FieldLean.Core.uNat_mul_assoc_aux b10_1 (pow2 9) (pow2 7 * pow2 5), _root_.FieldLean.Core.uNat_mul_assoc_aux b20 (pow2 19) (pow2 7 * pow2 5),
        ← pow2_add 7 5, ← pow2_add 8 12, ← pow2_add 9 12, ← pow2_add 19 12,
        _root_.FieldLean.Core.uNat_add_assoc (0x6F + rd * pow2 7), _root_.FieldLean.Core.uNat_add_assoc (0x6F + rd * pow2 7), _root_.FieldLean.Core.uNat_add_assoc (0x6F + rd * pow2 7)]
  have hre0 : 0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 + b10_1 * pow2 21 + b20 * pow2 31 =
      0x6F + (rd + b19_12 * pow2 5 + b11 * pow2 13 + b10_1 * pow2 14 + b20 * pow2 24) * pow2 7 := by
    rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux b19_12 (pow2 5) (pow2 7),
        _root_.FieldLean.Core.uNat_mul_assoc_aux b11 (pow2 13) (pow2 7), _root_.FieldLean.Core.uNat_mul_assoc_aux b10_1 (pow2 14) (pow2 7), _root_.FieldLean.Core.uNat_mul_assoc_aux b20 (pow2 24) (pow2 7),
        ← pow2_add 5 7, ← pow2_add 13 7, ← pow2_add 14 7, ← pow2_add 24 7,
        _root_.FieldLean.Core.uNat_add_assoc 0x6F, _root_.FieldLean.Core.uNat_add_assoc 0x6F, _root_.FieldLean.Core.uNat_add_assoc 0x6F, _root_.FieldLean.Core.uNat_add_assoc 0x6F]
  have ho : getBits (encodeRv32iWord (.jType rd imm21)) 0 7 = 0x6F := by
    show getBits (0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 + b10_1 * pow2 21 + b20 * pow2 31) 0 7 = 0x6F
    unfold getBits; have h1 : pow2 0 = 1 := rfl; rw [h1, ediv_eq_of_one, hre0]
    exact getBits_low 0x6F _ (pow2 7) (by decide) hp7
  have hr : getBits (encodeRv32iWord (.jType rd imm21)) 7 5 = rd := by
    show getBits (0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 + b10_1 * pow2 21 + b20 * pow2 31) 7 5 = rd
    unfold getBits; rw [hre7]
    exact getBits_middle 0x6F rd _ (pow2 7) (pow2 5) (by decide) hrd hp7 hp5
  have h19 : getBits (encodeRv32iWord (.jType rd imm21)) 12 8 = b19_12 := by
    show getBits (0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 + b10_1 * pow2 21 + b20 * pow2 31) 12 8 = b19_12
    unfold getBits; rw [hre12]
    exact getBits_middle (0x6F + rd * pow2 7) b19_12 _ (pow2 12) (pow2 8) hlt12 hb19_lt hp12 hp8
  have h11 : getBits (encodeRv32iWord (.jType rd imm21)) 20 1 = b11 := by
    have hre20 : 0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 + b10_1 * pow2 21 + b20 * pow2 31 =
        (0x6F + rd * pow2 7 + b19_12 * pow2 12) + b11 * pow2 20 + (b10_1 + b20 * pow2 10) * (pow2 20 * pow2 1) := by
      rw [_root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_mul_assoc_aux b20 (pow2 10) (pow2 20 * pow2 1), ← pow2_add 20 1, ← pow2_add 10 21, _root_.FieldLean.Core.uNat_add_assoc]
    show getBits (0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 + b10_1 * pow2 21 + b20 * pow2 31) 20 1 = b11
    unfold getBits; rw [hre20]
    exact getBits_middle (0x6F + rd * pow2 7 + b19_12 * pow2 12) b11 _ (pow2 20) (pow2 1) hlt20 hb11_lt hp20 hp1
  have h10 : getBits (encodeRv32iWord (.jType rd imm21)) 21 10 = b10_1 := by
    show getBits (0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 + b10_1 * pow2 21 + b20 * pow2 31) 21 10 = b10_1
    unfold getBits
    exact getBits_middle (0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20) b10_1 b20 (pow2 21) (pow2 10) hlt21 hb10_lt hp21 hp10
  have h20 : getBits (encodeRv32iWord (.jType rd imm21)) 31 1 = b20 := by
    show getBits (0x6F + rd * pow2 7 + b19_12 * pow2 12 + b11 * pow2 20 + b10_1 * pow2 21 + b20 * pow2 31) 31 1 = b20
    unfold getBits; rw [getBits_high _ b20 (pow2 31) hlt31 hp31]
    exact emod_eq_of_lt b20 (pow2 1) hb20_lt
  unfold decodeRv32iWord; rw [ho, hr, h19, h11, h10, h20, hre_imm]

/-! ### Architectural Machine & 5-Stage Pipeline Theorems -/

structure Rv32iState where
  pc   : Nat
  regs : Nat → Nat
  mem  : Nat → Nat

def wrap32 (x : Nat) : Nat := emod x POW2_32
def readReg (s : Rv32iState) (r : Nat) : Nat := if r == 0 then 0 else s.regs r
def writeRegFn (regs : Nat → Nat) (r v : Nat) : Nat → Nat :=
  if r == 0 then regs else fun i => if i == r then wrap32 v else regs i
def readMemByte (mem : Nat → Nat) (addr : Nat) : Nat := emod (mem (wrap32 addr)) 256
def readMemWord (mem : Nat → Nat) (addr : Nat) : Nat :=
  readMemByte mem (wrap32 addr) + readMemByte mem (wrap32 (addr + 1)) * 256 +
  readMemByte mem (wrap32 (addr + 2)) * 65536 + readMemByte mem (wrap32 (addr + 3)) * 16777216
def writeMemByte (mem : Nat → Nat) (addr val : Nat) : Nat → Nat :=
  fun a => if a == wrap32 addr then emod val 256 else mem a
def writeMemWord (mem : Nat → Nat) (addr val : Nat) : Nat → Nat :=
  writeMemByte (writeMemByte (writeMemByte (writeMemByte mem (wrap32 addr) val)
    (wrap32 (addr + 1)) (ediv val 256)) (wrap32 (addr + 2)) (ediv val 65536)) (wrap32 (addr + 3)) (ediv val 16777216)

/-- `2^31 = 2147483648`, sign-bit threshold for 32-bit two's-complement integers. -/
def POW2_31 : Nat := 2147483648

/-- Sign bit of a 32-bit wrapped value (`true` iff bit 31 = 1, i.e., negative in two's complement). -/
def isNeg32 (x : Nat) : Bool := Nat.ble POW2_31 (wrap32 x)

/-- Exact two's-complement signed interpretation of a 32-bit word (`[-2^31, 2^31 - 1]`). -/
def toSigned32 (x : Nat) : Int :=
  let w := wrap32 x
  if Nat.ble POW2_31 w then Int.ofNat w - Int.ofNat POW2_32 else Int.ofNat w

/-- True signed 32-bit two's-complement strict less-than comparison (`<s`). -/
def signedLt32 (a b : Nat) : Bool :=
  let na := isNeg32 a
  let nb := isNeg32 b
  if na == nb then Nat.blt (wrap32 a) (wrap32 b) else na

/-- True signed 32-bit two's-complement greater-than-or-equal comparison (`>=s`). -/
def signedGe32 (a b : Nat) : Bool := !(signedLt32 a b)

/-- Wrapping 32-bit subtraction `a - b (mod 2^32)`. -/
def sub32 (a b : Nat) : Nat := wrap32 (wrap32 a + (POW2_32 - wrap32 b))

/-- Constructive `k`-bit bitwise operation via recursion on `ediv`/`emod` by 2 (0 axioms). -/
def bitOpN (f : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    f (emod a 2) (emod b 2) + 2 * bitOpN f k (ediv a 2) (ediv b 2)

def bitAndStep (a b : Nat) : Nat := if (a == 1) && (b == 1) then 1 else 0
def bitOrStep  (a b : Nat) : Nat := if (a == 1) || (b == 1) then 1 else 0
def bitXorStep (a b : Nat) : Nat := if a == b then 0 else 1

def bitAnd32 (a b : Nat) : Nat := bitOpN bitAndStep 32 (wrap32 a) (wrap32 b)
def bitOr32  (a b : Nat) : Nat := bitOpN bitOrStep  32 (wrap32 a) (wrap32 b)
def bitXor32 (a b : Nat) : Nat := bitOpN bitXorStep 32 (wrap32 a) (wrap32 b)

/-- Constructive 32-bit logical left shift by `shamt % 32`. -/
def shl32 (a shamt : Nat) : Nat := wrap32 (wrap32 a * pow2 (emod shamt 32))

/-- Constructive 32-bit logical right shift by `shamt % 32`. -/
def srl32 (a shamt : Nat) : Nat := ediv (wrap32 a) (pow2 (emod shamt 32))

/-- Single-bit arithmetic (sign-extending) right shift step for 32-bit words. -/
def sraStep (a : Nat) : Nat :=
  let w := wrap32 a
  if Nat.ble POW2_31 w then ediv w 2 + POW2_31 else ediv w 2

def sraIter : Nat → Nat → Nat
  | 0, a => wrap32 a
  | k + 1, a => sraIter k (sraStep a)

/-- Constructive 32-bit arithmetic (sign-extending) right shift by `shamt % 32`. -/
def sra32 (a shamt : Nat) : Nat := sraIter (emod shamt 32) (wrap32 a)

/-- Sign-extend an 8-bit byte to a 32-bit two's-complement word. -/
def signExt8To32 (b : Nat) : Nat :=
  let v := emod b 256
  if Nat.ble 128 v then v + 0xFFFFFF00 else v

/-- Sign-extend a 12-bit immediate to a 32-bit two's-complement word. -/
def signExt12To32 (imm : Nat) : Nat :=
  let v := emod imm POW2_12
  if Nat.ble 2048 v then v + 0xFFFFF000 else v

/-- Sign-extend a 13-bit B-type branch offset (`[-4096, +4094]`) to a 32-bit two's-complement word. -/
def signExt13To32 (imm : Nat) : Nat :=
  let v := emod imm 8192
  if Nat.ble 4096 v then v + 0xFFFFE000 else v

/-- Sign-extend a 16-bit halfword to a 32-bit two's-complement word. -/
def signExt16To32 (h : Nat) : Nat :=
  let v := emod h 65536
  if Nat.ble 32768 v then v + 0xFFFF0000 else v

/-- Sign-extend a 21-bit J-type `JAL` offset (`[-1048576, +1048574]`) to a 32-bit two's-complement word. -/
def signExt21To32 (imm : Nat) : Nat :=
  let v := emod imm 2097152
  if Nat.ble 1048576 v then v + 0xFFE00000 else v

/-- Little-endian 16-bit halfword memory read with 32-bit byte-offset wrapping. -/
def readMemHalf (mem : Nat → Nat) (addr : Nat) : Nat :=
  readMemByte mem (wrap32 addr) + readMemByte mem (wrap32 (addr + 1)) * 256

/-- Little-endian 16-bit halfword memory write with 32-bit byte-offset wrapping. -/
def writeMemHalf (mem : Nat → Nat) (addr val : Nat) : Nat → Nat :=
  writeMemByte (writeMemByte mem (wrap32 addr) val) (wrap32 (addr + 1)) (ediv val 256)

/-- Shared RV32I R-type ALU evaluator used by both architectural and forwarded pipeline steps. -/
def evalROp (op : ROp) (a b : Nat) : Nat :=
  match op with
  | .add  => wrap32 (a + b)
  | .sub  => sub32 a b
  | .sll  => shl32 a b
  | .slt  => if signedLt32 a b then 1 else 0
  | .sltu => if Nat.blt (wrap32 a) (wrap32 b) then 1 else 0
  | .xor  => bitXor32 a b
  | .srl  => srl32 a b
  | .sra  => sra32 a b
  | .or   => bitOr32 a b
  | .and  => bitAnd32 a b

def evalBranchCond (op : BOp) (a b : Nat) : Bool :=
  match op with
  | .beq  => wrap32 a == wrap32 b
  | .bne  => !(wrap32 a == wrap32 b)
  | .blt  => signedLt32 a b
  | .bge  => signedGe32 a b
  | .bltu => Nat.blt (wrap32 a) (wrap32 b)
  | .bgeu => Nat.ble (wrap32 b) (wrap32 a)

/-- Signed vs. unsigned RV32I branch discrimination on `0xFFFFFFFF (-1)` vs. `0` (0 axioms). -/
theorem rv32i_signed_vs_unsigned_branch_discrimination :
    evalBranchCond .blt (POW2_32 - 1) 0 = true ∧
    evalBranchCond .bltu (POW2_32 - 1) 0 = false ∧
    evalBranchCond .bge (POW2_32 - 1) 0 = false ∧
    evalBranchCond .bgeu (POW2_32 - 1) 0 = true := by
  decide

/-- Signed `.blt` is the exact boolean negation of `.bge` for all 32-bit operands (0 axioms). -/
theorem evalBranchCond_blt_eq_not_bge (a b : Nat) :
    evalBranchCond .blt a b = !(evalBranchCond .bge a b) := by
  unfold evalBranchCond signedGe32
  cases signedLt32 a b <;> rfl

/-- Full 37-instruction RV32I architectural step (all opcodes explicitly dispatched). -/
def stepArchRv32i (s : Rv32iState) (inst : Rv32iFullInst) : Rv32iState :=
  let nextPc := wrap32 (s.pc + 4)
  match inst with
  | .uType .lui rd imm20   => { pc := nextPc, regs := writeRegFn s.regs rd (wrap32 (imm20 * POW2_12)), mem := s.mem }
  | .uType .auipc rd imm20 => { pc := nextPc, regs := writeRegFn s.regs rd (wrap32 (s.pc + imm20 * POW2_12)), mem := s.mem }
  | .jType rd imm21        => { pc := wrap32 (s.pc + signExt21To32 imm21), regs := writeRegFn s.regs rd nextPc, mem := s.mem }
  | .jalr rd rs1 imm12     =>
    let raw := wrap32 (readReg s rs1 + signExt12To32 imm12)
    { pc := raw - emod raw 2, regs := writeRegFn s.regs rd nextPc, mem := s.mem }
  | .bType op rs1 rs2 imm13 =>
    let taken := evalBranchCond op (readReg s rs1) (readReg s rs2)
    { pc := if taken then wrap32 (s.pc + signExt13To32 imm13) else nextPc, regs := s.regs, mem := s.mem }
  | .load op rd rs1 imm12 =>
    let addr := wrap32 (readReg s rs1 + signExt12To32 imm12)
    let val := match op with
      | .lb  => signExt8To32 (readMemByte s.mem addr)
      | .lh  => signExt16To32 (readMemHalf s.mem addr)
      | .lw  => readMemWord s.mem addr
      | .lbu => readMemByte s.mem addr
      | .lhu => readMemHalf s.mem addr
    { pc := nextPc, regs := writeRegFn s.regs rd val, mem := s.mem }
  | .store op rs1 rs2 imm12 =>
    let addr := wrap32 (readReg s rs1 + signExt12To32 imm12)
    let mem' := match op with
      | .sb => writeMemByte s.mem addr (readReg s rs2)
      | .sh => writeMemHalf s.mem addr (readReg s rs2)
      | .sw => writeMemWord s.mem addr (readReg s rs2)
    { pc := nextPc, regs := s.regs, mem := mem' }
  | .iArith op rd rs1 imm12 =>
    let a := readReg s rs1
    let imm := signExt12To32 imm12
    let val := match op with
      | .addi  => wrap32 (a + imm)
      | .slti  => if signedLt32 a imm then 1 else 0
      | .sltiu => if Nat.blt (wrap32 a) (wrap32 imm) then 1 else 0
      | .xori  => bitXor32 a imm
      | .ori   => bitOr32 a imm
      | .andi  => bitAnd32 a imm
    { pc := nextPc, regs := writeRegFn s.regs rd val, mem := s.mem }
  | .iShift op rd rs1 shamt =>
    let a := readReg s rs1
    let val := match op with
      | .slli => shl32 a shamt
      | .srli => srl32 a shamt
      | .srai => sra32 a shamt
    { pc := nextPc, regs := writeRegFn s.regs rd val, mem := s.mem }
  | .rType op rd rs1 rs2 =>
    let val := evalROp op (readReg s rs1) (readReg s rs2)
    { pc := nextPc, regs := writeRegFn s.regs rd val, mem := s.mem }

private theorem emod_add_right_mod (x y m : Nat) (hm : 0 < m) :
    emod (x + emod y m) m = emod (x + y) m := by
  have hy : m * ediv y m + emod y m = y := ediv_mod_spec y m hm
  have h1 : x + y = (x + emod y m) + ediv y m * m := by
    calc x + y
        = x + (m * ediv y m + emod y m) := congrArg (x + ·) hy.symm
      _ = x + (emod y m + ediv y m * m) := by rw [_root_.FieldLean.Core.uNat_add_comm (m * ediv y m), _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux m]
      _ = (x + emod y m) + ediv y m * m := (_root_.FieldLean.Core.uNat_add_assoc _ _ _).symm
  rw [h1]
  have hr : emod (x + emod y m) m < m := emod_lt _ m hm
  have h2 : (x + emod y m) + ediv y m * m = m * (ediv (x + emod y m) m + ediv y m) + emod (x + emod y m) m := by
    rw [_root_.FieldLean.Core.uNat_mul_add, _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux m (ediv (x + emod y m) m), _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux m (ediv y m)]
    calc (x + emod y m) + ediv y m * m
        = (m * ediv (x + emod y m) m + emod (x + emod y m) m) + ediv y m * m :=
            congrArg (· + ediv y m * m) (ediv_mod_spec (x + emod y m) m hm).symm
      _ = ediv (x + emod y m) m * m + emod (x + emod y m) m + ediv y m * m := by
            rw [_root_.FieldLean.Core.shared_510_uNat_mul_comm_aux m (ediv (x + emod y m) m)]
      _ = ediv (x + emod y m) m * m + ediv y m * m + emod (x + emod y m) m := by
            rw [_root_.FieldLean.Core.uNat_add_assoc, _root_.FieldLean.Core.uNat_add_comm (emod (x + emod y m) m), ← _root_.FieldLean.Core.uNat_add_assoc]
  rw [h2, emod_add_mul m _ _ hm hr]

/-- Bottom-up 32-bit add/subtract cancellation: `(a + b) - b ≡ a (mod 2^32)` (0 axioms). -/
theorem rv32i_sub_add_cancel32 (a b : Nat) :
    sub32 (wrap32 (a + b)) b = wrap32 a := by
  unfold sub32 wrap32
  have hp : 0 < POW2_32 := by decide
  rw [emod_eq_of_lt (emod (a + b) POW2_32) POW2_32 (emod_lt (a + b) POW2_32 hp)]
  have hstep1 : emod (emod (a + b) POW2_32 + (POW2_32 - emod b POW2_32)) POW2_32 =
                emod ((a + b) + (POW2_32 - emod b POW2_32)) POW2_32 := by
    rw [_root_.FieldLean.Core.uNat_add_comm (emod (a + b) POW2_32), emod_add_right_mod _ (a + b) POW2_32 hp, _root_.FieldLean.Core.uNat_add_comm]
  rw [hstep1]
  have hble : emod b POW2_32 ≤ POW2_32 := Nat.le_of_lt (emod_lt b POW2_32 hp)
  have hbr : POW2_32 * ediv b POW2_32 + emod b POW2_32 = b := ediv_mod_spec b POW2_32 hp
  have hsum : (a + b) + (POW2_32 - emod b POW2_32) = a + (ediv b POW2_32 + 1) * POW2_32 := by
    calc (a + b) + (POW2_32 - emod b POW2_32)
        = (a + (POW2_32 * ediv b POW2_32 + emod b POW2_32)) + (POW2_32 - emod b POW2_32) := by
            rw [hbr]
      _ = (a + ediv b POW2_32 * POW2_32) + (emod b POW2_32 + (POW2_32 - emod b POW2_32)) := by
            rw [_root_.FieldLean.Core.shared_510_uNat_mul_comm_aux POW2_32 (ediv b POW2_32), ← _root_.FieldLean.Core.uNat_add_assoc a, _root_.FieldLean.Core.uNat_add_assoc]
      _ = (a + ediv b POW2_32 * POW2_32) + POW2_32 := by
            rw [_root_.FieldLean.Core.uNat_add_comm (emod b POW2_32), _root_.AxiomaticCircuits.nat_sub_add_cancel hble]
      _ = a + (ediv b POW2_32 * POW2_32 + 1 * POW2_32) := by
            rw [_root_.FieldLean.Core.uNat_add_assoc, Nat.one_mul]
      _ = a + (ediv b POW2_32 + 1) * POW2_32 := by rw [← _root_.FieldLean.Core.uNat_add_mul]
  rw [hsum]
  have hfinal : a + (ediv b POW2_32 + 1) * POW2_32 =
                POW2_32 * (ediv a POW2_32 + (ediv b POW2_32 + 1)) + emod a POW2_32 := by
    calc a + (ediv b POW2_32 + 1) * POW2_32
        = (POW2_32 * ediv a POW2_32 + emod a POW2_32) + (ediv b POW2_32 + 1) * POW2_32 :=
            congrArg (· + (ediv b POW2_32 + 1) * POW2_32) (ediv_mod_spec a POW2_32 hp).symm
      _ = POW2_32 * ediv a POW2_32 + (ediv b POW2_32 + 1) * POW2_32 + emod a POW2_32 := by
            rw [_root_.FieldLean.Core.uNat_add_assoc, _root_.FieldLean.Core.uNat_add_comm (emod a POW2_32), ← _root_.FieldLean.Core.uNat_add_assoc]
      _ = POW2_32 * (ediv a POW2_32 + (ediv b POW2_32 + 1)) + emod a POW2_32 := by
            rw [_root_.FieldLean.Core.uNat_mul_add, _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux POW2_32 (ediv b POW2_32 + 1)]
  rw [hfinal, emod_add_mul POW2_32 _ _ hp (emod_lt a POW2_32 hp)]

private theorem bitOpN_xor_self_zero : ∀ k x : Nat, bitOpN bitXorStep k x x = 0
  | 0, _ => rfl
  | k + 1, x => by
    unfold bitOpN
    have hz : bitXorStep (emod x 2) (emod x 2) = 0 := by
      unfold bitXorStep
      rw [z_nat_eq_beq_refl (emod x 2)]
      rfl
    rw [hz, bitOpN_xor_self_zero k (ediv x 2)]

/-- Self-XOR cancellation: `a xor a = 0` for all 32-bit operands (0 axioms). -/
theorem rv32i_xor_self_zero32 (a : Nat) : bitXor32 a a = 0 :=
  bitOpN_xor_self_zero 32 (wrap32 a)

private theorem isNeg32_wrap32 (x : Nat) : isNeg32 (wrap32 x) = isNeg32 x := by
  unfold isNeg32 wrap32
  have hp : 0 < POW2_32 := by decide
  rw [emod_eq_of_lt (emod x POW2_32) POW2_32 (emod_lt x POW2_32 hp)]

private theorem sraStep_preserves_sign (a : Nat) : isNeg32 (sraStep a) = isNeg32 a := by
  unfold sraStep isNeg32
  have hp : 0 < POW2_32 := by decide
  have hwlt : wrap32 a < POW2_32 := emod_lt a POW2_32 hp
  have hdlt : ediv (wrap32 a) 2 < POW2_31 :=
    ediv_lt_of_lt_mul (wrap32 a) 2 POW2_31 (by decide) hwlt
  dsimp only
  cases hs : Nat.ble POW2_31 (wrap32 a) with
  | true =>
    rw [if_pos rfl]
    have hlt32 : ediv (wrap32 a) 2 + POW2_31 < POW2_32 := by
      have hsum : POW2_31 + POW2_31 = POW2_32 := by decide
      rw [← hsum]
      exact Nat.add_lt_add_right hdlt POW2_31
    have hwr : wrap32 (ediv (wrap32 a) 2 + POW2_31) = ediv (wrap32 a) 2 + POW2_31 :=
      emod_eq_of_lt _ POW2_32 hlt32
    rw [hwr]
    exact Nat.ble_eq_true_of_le (Nat.le_add_left POW2_31 (ediv (wrap32 a) 2))
  | false =>
    rw [if_neg Bool.false_ne_true]
    have hlt32 : ediv (wrap32 a) 2 < POW2_32 := Nat.lt_trans hdlt (by decide)
    have hwr : wrap32 (ediv (wrap32 a) 2) = ediv (wrap32 a) 2 :=
      emod_eq_of_lt _ POW2_32 hlt32
    rw [hwr]
    cases hres : Nat.ble POW2_31 (ediv (wrap32 a) 2) with
    | false => rfl
    | true => exact False.elim (Nat.not_le_of_lt hdlt (Nat.le_of_ble_eq_true hres))

private theorem sraIter_preserves_sign : ∀ k a : Nat, isNeg32 (sraIter k a) = isNeg32 a
  | 0, a => isNeg32_wrap32 a
  | k + 1, a => by
    unfold sraIter
    rw [sraIter_preserves_sign k (sraStep a), sraStep_preserves_sign a]

/-- Arithmetic right shift (`sra32`) preserves the two's-complement sign bit for all shift amounts (0 axioms). -/
theorem rv32i_sra_preserves_sign_bit (a shamt : Nat) :
    isNeg32 (sra32 a shamt) = isNeg32 a := by
  unfold sra32
  rw [sraIter_preserves_sign, isNeg32_wrap32]

theorem _root_.AxiomaticCircuits.VerifiedFoundry.wrap32_idem (x : Nat) : wrap32 (wrap32 x) = wrap32 x :=
  emod_eq_of_lt (wrap32 x) POW2_32 (emod_lt x POW2_32 (by decide))

private theorem wrap32_add_small_ne (x d : Nat) (hd0 : 0 < d) (hd : d < POW2_32) :
    wrap32 x ≠ wrap32 (x + d) := by
  intro heq
  unfold wrap32 at heq
  have hx := ediv_mod_spec x POW2_32 (by decide)
  have hxd := ediv_mod_spec (x + d) POW2_32 (by decide)
  rw [← heq] at hxd
  let q1 := ediv x POW2_32
  let q2 := ediv (x + d) POW2_32
  let r := emod x POW2_32
  have hx' : POW2_32 * q1 + r = x := hx
  have hxd' : POW2_32 * q2 + r = x + d := hxd
  cases Nat.decLe q2 q1 with
  | isTrue hle =>
    have hmul : POW2_32 * q2 + r ≤ POW2_32 * q1 + r :=
      Nat.add_le_add_right (Nat.mul_le_mul_left POW2_32 hle) r
    rw [hx', hxd'] at hmul
    have hgt : x < x + d := by
      have h1 : x + 1 ≤ x + d := Nat.add_le_add_left hd0 x
      exact h1
    exact Nat.not_le_of_gt hgt hmul
  | isFalse hnotle =>
    have hlt : q1 + 1 ≤ q2 := Nat.lt_of_not_le hnotle
    have hmul : POW2_32 * (q1 + 1) + r ≤ POW2_32 * q2 + r :=
      Nat.add_le_add_right (Nat.mul_le_mul_left POW2_32 hlt) r
    rw [_root_.FieldLean.Core.uNat_mul_add, Nat.mul_one, Nat.add_assoc (POW2_32 * q1) POW2_32 r,
        Nat.add_comm POW2_32 r, ← Nat.add_assoc (POW2_32 * q1) r POW2_32,
        hx', hxd'] at hmul
    have hlt2 : x + d < x + POW2_32 := by
      change (x + d) + 1 ≤ x + POW2_32
      rw [Nat.add_assoc x d 1]
      exact Nat.add_le_add_left hd x
    exact Nat.not_le_of_gt hlt2 hmul

/-- **Store-to-Load Halfword Memory Consistency Theorem** (0 axioms, 32-bit wraparound safe). -/
theorem mem_half_write_read_exact (mem : Nat → Nat) (addr v : Nat) (hv : v < 65536) :
    readMemHalf (writeMemHalf mem addr v) addr = v := by
  unfold readMemHalf readMemByte writeMemHalf writeMemByte
  repeat rw [_root_.AxiomaticCircuits.VerifiedFoundry.wrap32_idem]
  have h01 : wrap32 addr ≠ wrap32 (addr + 1) := wrap32_add_small_ne addr 1 (by decide) (by decide)
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false h01, z_nat_eq_beq_refl (wrap32 addr), z_nat_eq_beq_refl (wrap32 (addr + 1))]
  rw [if_neg Bool.false_ne_true, if_pos rfl, if_pos rfl]
  rw [emod_eq_of_lt (emod v 256) 256 (emod_lt v 256 (by decide))]
  have hq : ediv v 256 < 256 := ediv_lt_of_lt_mul v 256 256 (by decide) hv
  rw [emod_eq_of_lt (ediv v 256) 256 hq, emod_eq_of_lt (ediv v 256) 256 hq]
  rw [_root_.FieldLean.Core.uNat_add_comm, _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux (ediv v 256) 256]
  exact ediv_mod_spec v 256 (by decide)

/-- **Signed Byte Store-to-Load (`sb`/`lb`) Round-Trip Theorem** (0 axioms). -/
theorem mem_byte_signed_lb_roundtrip (mem : Nat → Nat) (addr b : Nat) (hb : b < 256) :
    signExt8To32 (readMemByte (writeMemByte mem addr b) addr) = signExt8To32 b := by
  unfold readMemByte writeMemByte
  rw [z_nat_eq_beq_refl (wrap32 addr), if_pos rfl, emod_eq_of_lt b 256 hb, emod_eq_of_lt b 256 hb]

/-- `x0` hardwired-zero invariant preserved by every RV32I instruction (0 axioms). -/
theorem stepArchRv32i_x0_zero (s : Rv32iState) (inst : Rv32iFullInst)
    (hx0 : s.regs 0 = 0) : (stepArchRv32i s inst).regs 0 = 0 := by
  have hw : ∀ r v : Nat, writeRegFn s.regs r v 0 = 0 := by
    intro r v; unfold writeRegFn
    cases h : (r == 0) with
    | true => exact hx0
    | false =>
      dsimp
      have h0 : (0 == r) = false := _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false (fun heq => by rw [← heq] at h; cases h)
      rw [h0]; exact hx0
  cases inst with
  | uType op rd _ => cases op <;> exact hw rd _
  | jType rd _ => exact hw rd _
  | jalr rd _ _ => exact hw rd _
  | bType _ _ _ _ => exact hx0
  | load _ rd _ _ => exact hw rd _
  | store _ _ _ _ => exact hx0
  | iArith _ rd _ _ => exact hw rd _
  | iShift _ rd _ _ => exact hw rd _
  | rType _ rd _ _ => exact hw rd _

/-- **Store-to-Load Word Memory Consistency Theorem** (0 axioms). -/
theorem rv32i_store_to_load_word_consistent (mem : Nat → Nat) (addr v : Nat)
    (hv : v < POW2_32) :
    readMemWord (writeMemWord mem addr v) addr = v := by
  unfold readMemWord readMemByte writeMemWord writeMemByte
  repeat rw [_root_.AxiomaticCircuits.VerifiedFoundry.wrap32_idem]
  have h01 : wrap32 addr ≠ wrap32 (addr + 1) := wrap32_add_small_ne addr 1 (by decide) (by decide)
  have h02 : wrap32 addr ≠ wrap32 (addr + 2) := wrap32_add_small_ne addr 2 (by decide) (by decide)
  have h03 : wrap32 addr ≠ wrap32 (addr + 3) := wrap32_add_small_ne addr 3 (by decide) (by decide)
  have h12 : wrap32 (addr + 1) ≠ wrap32 (addr + 2) := by
    have : addr + 2 = (addr + 1) + 1 := rfl
    rw [this]; exact wrap32_add_small_ne (addr + 1) 1 (by decide) (by decide)
  have h13 : wrap32 (addr + 1) ≠ wrap32 (addr + 3) := by
    have : addr + 3 = (addr + 1) + 2 := rfl
    rw [this]; exact wrap32_add_small_ne (addr + 1) 2 (by decide) (by decide)
  have h23 : wrap32 (addr + 2) ≠ wrap32 (addr + 3) := by
    have : addr + 3 = (addr + 2) + 1 := rfl
    rw [this]; exact wrap32_add_small_ne (addr + 2) 1 (by decide) (by decide)
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false h03, _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false h02, _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false h01, z_nat_eq_beq_refl (wrap32 addr)]
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false h13, _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false h12, z_nat_eq_beq_refl (wrap32 (addr + 1))]
  rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false h23, z_nat_eq_beq_refl (wrap32 (addr + 2)), z_nat_eq_beq_refl (wrap32 (addr + 3))]
  dsimp
  have hmod256 : ∀ x : Nat, emod (emod x 256) 256 = emod x 256 := fun x => emod_eq_of_lt _ 256 (emod_lt x 256 (by decide))
  rw [hmod256 v, hmod256 (ediv v 256), hmod256 (ediv v 65536), hmod256 (ediv v 16777216)]
  have hd2 : ediv v 65536 = ediv (ediv v 256) 256 := (ediv_ediv_rv v 256 256 (by decide) (by decide)).symm
  have hd3 : ediv v 16777216 = ediv (ediv v 65536) 256 := (ediv_ediv_rv v 65536 256 (by decide) (by decide)).symm
  rw [emod_eq_of_lt (ediv v 16777216) 256 (ediv_lt_of_lt_mul v 16777216 256 (by decide) hv)]
  have h1 := ediv_mod_spec v 256 (by decide)
  have h2 := ediv_mod_spec (ediv v 256) 256 (by decide)
  have h3 := ediv_mod_spec (ediv v 65536) 256 (by decide)
  have h4 : emod (ediv v 65536) 256 * 65536 + ediv v 16777216 * 16777216 = ediv v 65536 * 65536 := by
    calc emod (ediv v 65536) 256 * 65536 + ediv v 16777216 * 16777216
        = emod (ediv v 65536) 256 * 65536 + (256 * ediv (ediv v 65536) 256) * 65536 := by
            rw [hd3, _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux (ediv (ediv v 65536) 256) 16777216]; congr 1
            rw [_root_.FieldLean.Core.shared_510_uNat_mul_comm_aux (256 * _) 65536, ← _root_.FieldLean.Core.uNat_mul_assoc_aux]
      _ = (256 * ediv (ediv v 65536) 256 + emod (ediv v 65536) 256) * 65536 := by
            rw [_root_.FieldLean.Core.uNat_add_comm, ← _root_.FieldLean.Core.uNat_add_mul]
      _ = ediv v 65536 * 65536 := congrArg (· * 65536) h3
  have h5 : emod (ediv v 256) 256 * 256 + ediv v 65536 * 65536 = ediv v 256 * 256 := by
    calc emod (ediv v 256) 256 * 256 + ediv v 65536 * 65536
        = emod (ediv v 256) 256 * 256 + (256 * ediv (ediv v 256) 256) * 256 := by
            rw [hd2, _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux (ediv (ediv v 256) 256) 65536]; congr 1
            rw [_root_.FieldLean.Core.shared_510_uNat_mul_comm_aux (256 * _) 256, ← _root_.FieldLean.Core.uNat_mul_assoc_aux]
      _ = (256 * ediv (ediv v 256) 256 + emod (ediv v 256) 256) * 256 := by
            rw [_root_.FieldLean.Core.uNat_add_comm, ← _root_.FieldLean.Core.uNat_add_mul]
      _ = ediv v 256 * 256 := congrArg (· * 256) h2
  calc emod v 256 + emod (ediv v 256) 256 * 256 + emod (ediv v 65536) 256 * 65536 + ediv v 16777216 * 16777216
      = emod v 256 + (emod (ediv v 256) 256 * 256 + (emod (ediv v 65536) 256 * 65536 + ediv v 16777216 * 16777216)) := by
          rw [_root_.FieldLean.Core.uNat_add_assoc, _root_.FieldLean.Core.uNat_add_assoc]
    _ = emod v 256 + (emod (ediv v 256) 256 * 256 + ediv v 65536 * 65536) := by rw [h4]
    _ = emod v 256 + ediv v 256 * 256 := by rw [h5]
    _ = 256 * ediv v 256 + emod v 256 := by rw [_root_.FieldLean.Core.uNat_add_comm, _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux]
    _ = v := h1

structure PipeState where
  arch    : Rv32iState
  ifId    : Option (Nat × Rv32iFullInst)
  idEx    : Option (Nat × Rv32iFullInst)
  exMem   : Option (Nat × Rv32iFullInst)
  memWb   : Option (Nat × Rv32iFullInst)
  flushes : Nat
  stalls  : Nat

def instDestReg : Rv32iFullInst → Option Nat
  | .uType _ rd _    => if rd == 0 then none else some rd
  | .jType rd _      => if rd == 0 then none else some rd
  | .jalr rd _ _     => if rd == 0 then none else some rd
  | .load _ rd _ _   => if rd == 0 then none else some rd
  | .iArith _ rd _ _ => if rd == 0 then none else some rd
  | .iShift _ rd _ _ => if rd == 0 then none else some rd
  | .rType _ rd _ _  => if rd == 0 then none else some rd
  | .bType _ _ _ _   => none
  | .store _ _ _ _   => none

def instIsLoad : Rv32iFullInst → Bool
  | .load _ _ _ _ => true
  | _ => false

def instReadsReg (inst : Rv32iFullInst) (r : Nat) : Bool :=
  if r == 0 then false else
  match inst with
  | .jalr _ rs1 _      => rs1 == r
  | .bType _ rs1 rs2 _ => (rs1 == r) || (rs2 == r)
  | .load _ _ rs1 _    => rs1 == r
  | .store _ rs1 rs2 _ => (rs1 == r) || (rs2 == r)
  | .iArith _ _ rs1 _  => rs1 == r
  | .iShift _ _ rs1 _  => rs1 == r
  | .rType _ _ rs1 rs2 => (rs1 == r) || (rs2 == r)
  | .uType _ _ _       => false
  | .jType _ _         => false

def isLoadUseHazard (idExOpt ifIdOpt : Option (Nat × Rv32iFullInst)) : Bool :=
  match idExOpt, ifIdOpt with
  | some (_, exI), some (_, idI) =>
    if instIsLoad exI then
      match instDestReg exI with
      | some rd => instReadsReg idI rd
      | none => false
    else false
  | _, _ => false

def exTriggersFlush (s : Rv32iState) (inst : Rv32iFullInst) : Bool :=
  match inst with
  | .jType _ _ => true
  | .jalr _ _ _ => true
  | .bType op rs1 rs2 _ => evalBranchCond op (readReg s rs1) (readReg s rs2)
  | _ => false

/-- Step architectural state using an explicit latched instruction PC so out-of-phase
    pipeline stages (`WB`, `MEM`, `EX`, `ID`) compute branches, jumps, and `AUIPC` against
    their own fetched PC rather than the current `IF` PC. -/
def stepArchAtPc (s : Rv32iState) (instPc : Nat) (inst : Rv32iFullInst) : Rv32iState :=
  stepArchRv32i { s with pc := instPc } inst

def pipeDrainState (p : PipeState) : Rv32iState :=
  let s1 := match p.memWb with | some (wbPc, wbI)   => stepArchAtPc p.arch wbPc wbI   | none => p.arch
  let s2 := match p.exMem with | some (memPc, memI) => stepArchAtPc s1 memPc memI     | none => s1
  let s3 := match p.idEx  with | some (exPc, exI)   => stepArchAtPc s2 exPc exI       | none => s2
  match p.idEx with
  | some (exPc, exI) =>
    if exTriggersFlush { s2 with pc := exPc } exI then s3
    else match p.ifId with | some (idPc, idI) => stepArchAtPc s3 idPc idI | none => s3
  | none =>
    match p.ifId with | some (idPc, idI) => stepArchAtPc s3 idPc idI | none => s3

def stepPipe (fetch : Nat → Option Rv32iFullInst) (p : PipeState) : PipeState :=
  let sAfterWb := match p.memWb with | some (wbPc, wbI) => stepArchAtPc p.arch wbPc wbI | none => p.arch
  let sAtEx := match p.exMem with | some (memPc, memI) => stepArchAtPc sAfterWb memPc memI | none => sAfterWb
  match p.idEx with
  | some (exPc, exI) =>
    let sExPc := { sAtEx with pc := exPc }
    if exTriggersFlush sExPc exI then
      { arch := { sAfterWb with pc := (stepArchAtPc sAtEx exPc exI).pc }
        ifId := none, idEx := none, exMem := p.idEx, memWb := p.exMem
        flushes := p.flushes + 1, stalls := p.stalls }
    else if isLoadUseHazard p.idEx p.ifId then
      { arch := sAfterWb, ifId := p.ifId, idEx := none, exMem := p.idEx, memWb := p.exMem
        flushes := p.flushes, stalls := p.stalls + 1 }
    else
      { arch := { sAfterWb with pc := wrap32 (p.arch.pc + 4) }
        ifId := (fetch p.arch.pc).map (fun i => (p.arch.pc, i))
        idEx := p.ifId, exMem := p.idEx, memWb := p.exMem
        flushes := p.flushes, stalls := p.stalls }
  | none =>
    { arch := { sAfterWb with pc := wrap32 (p.arch.pc + 4) }
      ifId := (fetch p.arch.pc).map (fun i => (p.arch.pc, i))
      idEx := p.ifId, exMem := none, memWb := p.exMem
      flushes := p.flushes, stalls := p.stalls }

/-- **Load-Use Stall Preserves Architectural Drain Semantics** (0 axioms). -/
theorem pipe_load_use_stall_preserves_drain (fetch : Nat → Option Rv32iFullInst) (p : PipeState)
    (hnoflush : (match p.idEx with
      | some (exPc, exI) =>
        let sAfterWb := match p.memWb with | some (wbPc, wbI) => stepArchAtPc p.arch wbPc wbI | none => p.arch
        let sAtEx := match p.exMem with | some (memPc, memI) => stepArchAtPc sAfterWb memPc memI | none => sAfterWb
        exTriggersFlush { sAtEx with pc := exPc } exI
      | none => false) = false)
    (hhaz : isLoadUseHazard p.idEx p.ifId = true) :
    pipeDrainState (stepPipe fetch p) = pipeDrainState p := by
  cases hid : p.idEx with
  | none => rw [hid] at hhaz; cases hhaz
  | some pair =>
    cases pair with
    | mk exPc exI =>
      rw [hid] at hnoflush; dsimp only at hnoflush
      have hstep : stepPipe fetch p =
          { arch := match p.memWb with | some (wbPc, wbI) => stepArchAtPc p.arch wbPc wbI | none => p.arch
            ifId := p.ifId, idEx := none, exMem := some (exPc, exI), memWb := p.exMem
            flushes := p.flushes, stalls := p.stalls + 1 } := by
        unfold stepPipe; rw [hid]; dsimp only; rw [hnoflush, if_neg Bool.false_ne_true]
        have hhaz' : isLoadUseHazard (some (exPc, exI)) p.ifId = true := by rw [← hid]; exact hhaz
        rw [hhaz', if_pos rfl]
      rw [hstep]; unfold pipeDrainState; rw [hid]; dsimp only; rw [hnoflush, if_neg Bool.false_ne_true]

/-- **Taken-Branch / Jump Flush Discards Wrong-Path Instruction and Redirects to Latched-PC Target** (0 axioms). -/
theorem pipe_taken_branch_flushes_wrong_path (fetch : Nat → Option Rv32iFullInst) (p : PipeState)
    (exPc : Nat) (exI : Rv32iFullInst) (hidEx : p.idEx = some (exPc, exI))
    (hflush : exTriggersFlush
      { (match p.exMem with
         | some (memPc, memI) => stepArchAtPc (match p.memWb with | some (wbPc, wbI) => stepArchAtPc p.arch wbPc wbI | none => p.arch) memPc memI
         | none => match p.memWb with | some (wbPc, wbI) => stepArchAtPc p.arch wbPc wbI | none => p.arch) with
        pc := exPc }
      exI = true) :
    (stepPipe fetch p).ifId = none ∧
    (stepPipe fetch p).idEx = none ∧
    (stepPipe fetch p).flushes = p.flushes + 1 ∧
    (stepPipe fetch p).arch.pc =
      (stepArchAtPc
        (match p.exMem with
         | some (memPc, memI) => stepArchAtPc (match p.memWb with | some (wbPc, wbI) => stepArchAtPc p.arch wbPc wbI | none => p.arch) memPc memI
         | none => match p.memWb with | some (wbPc, wbI) => stepArchAtPc p.arch wbPc wbI | none => p.arch)
        exPc exI).pc := by
  unfold stepPipe; rw [hidEx]; dsimp only; rw [hflush]; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Data-Carrying 5-Stage Pipeline EX/MEM & MEM/WB Forwarding Unit -/

/-- Source selector for the EX-stage ALU operand forwarding multiplexer. -/
inductive ForwardSrc where
  | regFile
  | exMemForward
  | memWbForward
deriving Repr, DecidableEq

/-- Data-carrying pipeline bypass latch (destination register + ALU result value). -/
structure ForwardLatch where
  rd  : Option Nat
  val : Nat
deriving Repr, DecidableEq

/-- Priority-encoded forwarding mux control (`EX/MEM` takes precedence over `MEM/WB`;
    `x0` is never forwarded). -/
def selectForwardSrc (exMem memWb : ForwardLatch) (rs : Nat) : ForwardSrc :=
  if rs == 0 then .regFile
  else if exMem.rd == some rs then .exMemForward
  else if memWb.rd == some rs then .memWbForward
  else .regFile

/-- Resolve an EX-stage source operand through the EX/MEM and MEM/WB bypass paths. -/
def resolveForwardedOperand (regs : Nat → Nat) (exMem memWb : ForwardLatch) (rs : Nat) : Nat :=
  match selectForwardSrc exMem memWb rs with
  | .regFile      => if rs == 0 then 0 else regs rs
  | .exMemForward => wrap32 exMem.val
  | .memWbForward => wrap32 memWb.val

/-- Execute an R-type ALU operation using forwarded operands from EX/MEM and MEM/WB latches. -/
def stepAluWithForward (regs : Nat → Nat) (exMem memWb : ForwardLatch)
    (op : ROp) (rs1 rs2 : Nat) : Nat :=
  evalROp op (resolveForwardedOperand regs exMem memWb rs1)
             (resolveForwardedOperand regs exMem memWb rs2)

private theorem resolveForwardedOperand_exMem_overrides_memWb_matches_writeRegFn
    (regs : Nat → Nat) (rd1 v1 staleVal rs : Nat) (hrd1 : rd1 ≠ 0) :
    resolveForwardedOperand regs { rd := some rd1, val := v1 } { rd := some rd1, val := staleVal } rs =
    if rs == 0 then 0 else writeRegFn regs rd1 v1 rs := by
  unfold resolveForwardedOperand selectForwardSrc writeRegFn
  have hrd_beq : (rd1 == 0) = false := _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false hrd1
  rw [hrd_beq]
  cases hrs0 : (rs == 0) with
  | true => rfl
  | false =>
    cases hmatch : (rs == rd1) with
    | true =>
      have heq : rs = rd1 := z_nat_eq_beq_eq hmatch
      rw [heq]
      have hs : ((some rd1 : Option Nat) == some rd1) = true := by
        show (rd1 == rd1) = true
        exact z_nat_eq_beq_refl rd1
      rw [hs, if_neg Bool.false_ne_true, if_pos rfl, if_neg Bool.false_ne_true,
          if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      dsimp only
      rw [z_nat_eq_beq_refl rd1, if_pos rfl]
    | false =>
      have hne : rd1 ≠ rs := fun heq => by
        rw [← heq, z_nat_eq_beq_refl rd1] at hmatch
        cases hmatch
      have hs : ((some rd1 : Option Nat) == some rs) = false := by
        show (rd1 == rs) = false
        exact _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false hne
      rw [hs, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
          if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      dsimp only
      rw [hmatch, if_neg Bool.false_ne_true]

/-- General operand forwarding lemma for simultaneous active `EX/MEM` (`rd2, v2`) and
    `MEM/WB` (`rd1, v1`) latches, including `x0` hardwiring and `EX/MEM`-over-`MEM/WB` priority. -/
private theorem resolveForwardedOperand_dual_matches_sequential
    (regs : Nat → Nat) (rd1 v1 rd2 v2 rs : Nat) :
    resolveForwardedOperand regs
      { rd := if rd2 == 0 then none else some rd2, val := v2 }
      { rd := if rd1 == 0 then none else some rd1, val := v1 } rs =
    if rs == 0 then 0 else writeRegFn (writeRegFn regs rd1 v1) rd2 v2 rs := by
  cases hrs0 : (rs == 0) with
  | true =>
    unfold resolveForwardedOperand selectForwardSrc
    rw [hrs0, if_pos rfl, if_pos rfl]; rfl
  | false =>
    rw [if_neg Bool.false_ne_true]
    cases hrd2_0 : (rd2 == 0) with
    | true =>
      rw [if_pos rfl]
      cases hrd1_0 : (rd1 == 0) with
      | true =>
        rw [if_pos rfl]
        unfold resolveForwardedOperand selectForwardSrc writeRegFn
        dsimp only
        have hn : ((none : Option Nat) == some rs) = false := rfl
        rw [hrs0, hrd2_0, hrd1_0, hn,
            if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        dsimp only
        rw [if_neg Bool.false_ne_true, if_pos rfl, if_pos rfl]
      | false =>
        rw [if_neg Bool.false_ne_true]
        unfold resolveForwardedOperand selectForwardSrc writeRegFn
        dsimp only
        have hn : ((none : Option Nat) == some rs) = false := rfl
        rw [hrs0, hrd2_0, hrd1_0, hn,
            if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
            if_pos rfl, if_neg Bool.false_ne_true]
        cases hmatch1 : (rs == rd1) with
        | true =>
          have heq1 : rs = rd1 := z_nat_eq_beq_eq hmatch1
          have hs1 : ((some rd1 : Option Nat) == some rs) = true := by
            rw [heq1]; show (rd1 == rd1) = true; exact z_nat_eq_beq_refl rd1
          rw [hs1, if_pos rfl]; dsimp only
          rw [if_neg Bool.false_ne_true, hmatch1, if_pos rfl]
        | false =>
          have hne1 : rd1 ≠ rs := fun heq => by
            rw [← heq, z_nat_eq_beq_refl rd1] at hmatch1; cases hmatch1
          have hs1 : ((some rd1 : Option Nat) == some rs) = false := by
            show (rd1 == rs) = false; exact _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false hne1
          rw [hs1, if_neg Bool.false_ne_true]; dsimp only
          rw [if_neg Bool.false_ne_true, hmatch1, if_neg Bool.false_ne_true]
    | false =>
      rw [if_neg Bool.false_ne_true]
      cases hrd1_0 : (rd1 == 0) with
      | true =>
        rw [if_pos rfl]
        unfold resolveForwardedOperand selectForwardSrc writeRegFn
        dsimp only
        have hn : ((none : Option Nat) == some rs) = false := rfl
        rw [hrs0, hrd2_0, hrd1_0, hn,
            if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_pos rfl]
        cases hmatch2 : (rs == rd2) with
        | true =>
          have heq2 : rs = rd2 := z_nat_eq_beq_eq hmatch2
          have hs2 : ((some rd2 : Option Nat) == some rs) = true := by
            rw [heq2]; show (rd2 == rd2) = true; exact z_nat_eq_beq_refl rd2
          rw [hs2, if_pos rfl]; dsimp only
          rw [if_neg Bool.false_ne_true, hmatch2, if_pos rfl]
        | false =>
          have hne2 : rd2 ≠ rs := fun heq => by
            rw [← heq, z_nat_eq_beq_refl rd2] at hmatch2; cases hmatch2
          have hs2 : ((some rd2 : Option Nat) == some rs) = false := by
            show (rd2 == rs) = false; exact _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false hne2
          rw [hs2, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; dsimp only
          rw [if_neg Bool.false_ne_true, hmatch2, if_neg Bool.false_ne_true]
      | false =>
        rw [if_neg Bool.false_ne_true]
        unfold resolveForwardedOperand selectForwardSrc writeRegFn
        dsimp only
        rw [hrs0, hrd2_0, hrd1_0,
            if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        cases hmatch2 : (rs == rd2) with
        | true =>
          have heq2 : rs = rd2 := z_nat_eq_beq_eq hmatch2
          have hs2 : ((some rd2 : Option Nat) == some rs) = true := by
            rw [heq2]; show (rd2 == rd2) = true; exact z_nat_eq_beq_refl rd2
          rw [hs2, if_pos rfl]; dsimp only; rw [if_pos rfl]
        | false =>
          have hne2 : rd2 ≠ rs := fun heq => by
            rw [← heq, z_nat_eq_beq_refl rd2] at hmatch2; cases hmatch2
          have hs2 : ((some rd2 : Option Nat) == some rs) = false := by
            show (rd2 == rs) = false; exact _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false hne2
          rw [hs2, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
          cases hmatch1 : (rs == rd1) with
          | true =>
            have heq1 : rs = rd1 := z_nat_eq_beq_eq hmatch1
            have hs1 : ((some rd1 : Option Nat) == some rs) = true := by
              rw [heq1]; show (rd1 == rd1) = true; exact z_nat_eq_beq_refl rd1
            rw [hs1, if_pos rfl]; dsimp only
            rw [if_neg Bool.false_ne_true, hmatch1, if_pos rfl]
          | false =>
            have hne1 : rd1 ≠ rs := fun heq => by
              rw [← heq, z_nat_eq_beq_refl rd1] at hmatch1; cases hmatch1
            have hs1 : ((some rd1 : Option Nat) == some rs) = false := by
              show (rd1 == rs) = false; exact _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false hne1
            rw [hs1, if_neg Bool.false_ne_true]; dsimp only
            rw [if_neg Bool.false_ne_true, hmatch1, if_neg Bool.false_ne_true]

/-- **Zero-Stall Back-to-Back ALU-to-ALU Forwarding Equivalence Theorem (with live MEM/WB override)** (0 axioms):
    Forwarding the result of `op1 rd1, rs1, rs2` from the `EX/MEM` bypass latch directly into
    the immediately following `op2 rd2, rs1b, rs2b` — even when a **live** older `MEM/WB` latch
    targets the same register `some rd1` with a stale value `readReg s rd1` — overrides `MEM/WB`
    and produces the exact same ALU result and updated register file as sequential execution. -/
theorem rv32i_alu_to_alu_forwarding_matches_sequential
    (s : Rv32iState) (op1 op2 : ROp) (rd1 rd2 rs1 rs2 rs1b rs2b : Nat)
    (hrd1 : rd1 ≠ 0) :
    let v1 := evalROp op1 (readReg s rs1) (readReg s rs2)
    let exMem : ForwardLatch := { rd := some rd1, val := v1 }
    let memWb : ForwardLatch := { rd := some rd1, val := readReg s rd1 }
    let s1 := stepArchRv32i s (.rType op1 rd1 rs1 rs2)
    stepAluWithForward s.regs exMem memWb op2 rs1b rs2b =
      evalROp op2 (readReg s1 rs1b) (readReg s1 rs2b) ∧
    writeRegFn s1.regs rd2 (stepAluWithForward s.regs exMem memWb op2 rs1b rs2b) =
      (stepArchRv32i s1 (.rType op2 rd2 rs1b rs2b)).regs := by
  dsimp only
  have h1 := resolveForwardedOperand_exMem_overrides_memWb_matches_writeRegFn
    s.regs rd1 (evalROp op1 (readReg s rs1) (readReg s rs2)) (readReg s rd1) rs1b hrd1
  have h2 := resolveForwardedOperand_exMem_overrides_memWb_matches_writeRegFn
    s.regs rd1 (evalROp op1 (readReg s rs1) (readReg s rs2)) (readReg s rd1) rs2b hrd1
  have halu :
      stepAluWithForward s.regs
        { rd := some rd1, val := evalROp op1 (readReg s rs1) (readReg s rs2) }
        { rd := some rd1, val := readReg s rd1 } op2 rs1b rs2b =
      evalROp op2 (readReg (stepArchRv32i s (.rType op1 rd1 rs1 rs2)) rs1b)
                  (readReg (stepArchRv32i s (.rType op1 rd1 rs1 rs2)) rs2b) := by
    unfold stepAluWithForward
    rw [h1, h2]
    rfl
  refine ⟨halu, ?_⟩
  rw [halu]
  rfl

/-- **Full 3-Instruction Dual-Hazard Forwarding Equivalence Theorem (`EX/MEM` + `MEM/WB` + `x0`)** (0 axioms):
    For any three back-to-back R-type instructions `I1; I2; I3` with arbitrary destinations
    `rd1, rd2, rd3` (including `rd1 = 0`, `rd2 = 0`, and `rd1 = rd2` double-write hazards),
    simultaneously forwarding `I2` from `EX/MEM` and `I1` from `MEM/WB` into `I3` matches
    sequential architectural execution exactly. -/
theorem rv32i_dual_hazard_exmem_and_memwb_priority_forwarding_matches_sequential
    (s0 : Rv32iState) (op1 op2 op3 : ROp)
    (rd1 rd2 rd3 rs1_1 rs2_1 rs1_2 rs2_2 rs1_3 rs2_3 : Nat) :
    let s1 := stepArchRv32i s0 (.rType op1 rd1 rs1_1 rs2_1)
    let v1 := evalROp op1 (readReg s0 rs1_1) (readReg s0 rs2_1)
    let s2 := stepArchRv32i s1 (.rType op2 rd2 rs1_2 rs2_2)
    let v2 := evalROp op2 (readReg s1 rs1_2) (readReg s1 rs2_2)
    let exMem : ForwardLatch := { rd := if rd2 == 0 then none else some rd2, val := v2 }
    let memWb : ForwardLatch := { rd := if rd1 == 0 then none else some rd1, val := v1 }
    stepAluWithForward s0.regs exMem memWb op3 rs1_3 rs2_3 =
      evalROp op3 (readReg s2 rs1_3) (readReg s2 rs2_3) ∧
    writeRegFn s2.regs rd3 (stepAluWithForward s0.regs exMem memWb op3 rs1_3 rs2_3) =
      (stepArchRv32i s2 (.rType op3 rd3 rs1_3 rs2_3)).regs := by
  dsimp only
  have h1 := resolveForwardedOperand_dual_matches_sequential s0.regs
    rd1 (evalROp op1 (readReg s0 rs1_1) (readReg s0 rs2_1))
    rd2 (evalROp op2 (readReg (stepArchRv32i s0 (.rType op1 rd1 rs1_1 rs2_1)) rs1_2)
                     (readReg (stepArchRv32i s0 (.rType op1 rd1 rs1_1 rs2_1)) rs2_2))
    rs1_3
  have h2 := resolveForwardedOperand_dual_matches_sequential s0.regs
    rd1 (evalROp op1 (readReg s0 rs1_1) (readReg s0 rs2_1))
    rd2 (evalROp op2 (readReg (stepArchRv32i s0 (.rType op1 rd1 rs1_1 rs2_1)) rs1_2)
                     (readReg (stepArchRv32i s0 (.rType op1 rd1 rs1_1 rs2_1)) rs2_2))
    rs2_3
  have halu :
      stepAluWithForward s0.regs
        { rd := if rd2 == 0 then none else some rd2
          val := evalROp op2 (readReg (stepArchRv32i s0 (.rType op1 rd1 rs1_1 rs2_1)) rs1_2)
                             (readReg (stepArchRv32i s0 (.rType op1 rd1 rs1_1 rs2_1)) rs2_2) }
        { rd := if rd1 == 0 then none else some rd1
          val := evalROp op1 (readReg s0 rs1_1) (readReg s0 rs2_1) }
        op3 rs1_3 rs2_3 =
      evalROp op3
        (readReg (stepArchRv32i (stepArchRv32i s0 (.rType op1 rd1 rs1_1 rs2_1)) (.rType op2 rd2 rs1_2 rs2_2)) rs1_3)
        (readReg (stepArchRv32i (stepArchRv32i s0 (.rType op1 rd1 rs1_1 rs2_1)) (.rType op2 rd2 rs1_2 rs2_2)) rs2_3) := by
    unfold stepAluWithForward
    rw [h1, h2]
    rfl
  refine ⟨halu, ?_⟩
  rw [halu]
  rfl


/-- **`LUI` / `AUIPC` 32-Bit Modular Overflow Safety Theorem** (0 axioms):
    Executing `.uType .lui` or `.uType .auipc` explicitly wraps `imm20 * 2^12` and
    `pc + imm20 * 2^12` modulo `2^32`, preserving `< POW2_32` across all architectural
    registers even when `pc + imm20 * 2^12 ≥ 2^32` (e.g., `pc = 0xFFFFF000`, `imm20 = 1`). -/
theorem rv32i_auipc_lui_wrap32_overflow_safe
    (s : Rv32iState) (op : UOp) (rd imm20 : Nat)
    (hbounds : ∀ r, s.regs r < POW2_32) :
    (∀ r, (stepArchRv32i s (.uType op rd imm20)).regs r < POW2_32) ∧
    (rd ≠ 0 →
      (stepArchRv32i s (.uType .auipc rd imm20)).regs rd = wrap32 (s.pc + imm20 * POW2_12) ∧
      (stepArchRv32i s (.uType .lui rd imm20)).regs rd = wrap32 (imm20 * POW2_12)) := by
  have hp : 0 < POW2_32 := by decide
  refine ⟨?_, ?_⟩
  · intro r
    cases op <;> (
      unfold stepArchRv32i writeRegFn
      dsimp only
      cases hrd : (rd == 0) with
      | true => exact hbounds r
      | false =>
        rw [if_neg Bool.false_ne_true]
        cases hrr : (r == rd) with
        | true =>
          rw [if_pos rfl]
          exact emod_lt _ POW2_32 hp
        | false =>
          rw [if_neg Bool.false_ne_true]
          exact hbounds r)
  · intro hrd_ne
    have hrd_f : (rd == 0) = false := _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false hrd_ne
    have hrd_r : (rd == rd) = true := z_nat_eq_beq_refl rd
    constructor
    · unfold stepArchRv32i writeRegFn
      dsimp only
      rw [hrd_f, if_neg Bool.false_ne_true, hrd_r, if_pos rfl, wrap32_idem]
    · unfold stepArchRv32i writeRegFn
      dsimp only
      rw [hrd_f, if_neg Bool.false_ne_true, hrd_r, if_pos rfl, wrap32_idem]

/-- Unified 5-stage RV32I pipeline state coupling stage control latches (`ifId`, `idEx`,
    `exMem`, `memWb`) with live data-carrying bypass latches (`exMemFwd`, `memWbFwd`). -/
structure ForwardPipeState where
  arch     : Rv32iState
  ifId     : Option (Nat × Rv32iFullInst)
  idEx     : Option (Nat × Rv32iFullInst)
  exMem    : Option (Nat × Rv32iFullInst)
  memWb    : Option (Nat × Rv32iFullInst)
  exMemFwd : ForwardLatch
  memWbFwd : ForwardLatch
  flushes  : Nat
  stalls   : Nat

/-- Evaluate an EX-stage single-cycle ALU/immediate/jump destination result using
    forwarded operands from `exMemFwd` and `memWbFwd` (`EX/MEM` priority over `MEM/WB`). -/
def evalExForwardLatch (regs : Nat → Nat) (exMemFwd memWbFwd : ForwardLatch)
    (instPc : Nat) (inst : Rv32iFullInst) : ForwardLatch :=
  let nextPc := wrap32 (instPc + 4)
  let mkLatch := fun (rd : Nat) (v : Nat) =>
    ({ rd := if rd == 0 then none else some rd, val := v } : ForwardLatch)
  match inst with
  | .uType .lui rd imm20   => mkLatch rd (wrap32 (imm20 * POW2_12))
  | .uType .auipc rd imm20 => mkLatch rd (wrap32 (instPc + imm20 * POW2_12))
  | .jType rd _            => mkLatch rd nextPc
  | .jalr rd _ _           => mkLatch rd nextPc
  | .iArith op rd rs1 imm12 =>
    let a := resolveForwardedOperand regs exMemFwd memWbFwd rs1
    let imm := signExt12To32 imm12
    let v := match op with
      | .addi  => wrap32 (a + imm)
      | .slti  => if signedLt32 a imm then 1 else 0
      | .sltiu => if Nat.blt (wrap32 a) (wrap32 imm) then 1 else 0
      | .xori  => bitXor32 a imm
      | .ori   => bitOr32 a imm
      | .andi  => bitAnd32 a imm
    mkLatch rd v
  | .iShift op rd rs1 shamt =>
    let a := resolveForwardedOperand regs exMemFwd memWbFwd rs1
    let v := match op with
      | .slli => shl32 a shamt
      | .srli => srl32 a shamt
      | .srai => sra32 a shamt
    mkLatch rd v
  | .rType op rd rs1 rs2 =>
    mkLatch rd (stepAluWithForward regs exMemFwd memWbFwd op rs1 rs2)
  | .load _ _ _ _  => { rd := none, val := 0 }
  | .bType _ _ _ _ => { rd := none, val := 0 }
  | .store _ _ _ _ => { rd := none, val := 0 }

/-- Evaluate EX-stage branch/jump flush condition and redirect target PC directly from
    forwarded operands (`resolveForwardedOperand`), without peeking ahead via `stepArchAtPc` on `exMem`. -/
def evalExControlWithForward (regs : Nat → Nat) (exMemFwd memWbFwd : ForwardLatch)
    (instPc : Nat) (inst : Rv32iFullInst) : Bool × Nat :=
  match inst with
  | .jType _ imm21 => (true, wrap32 (instPc + signExt21To32 imm21))
  | .jalr _ rs1 imm12 =>
    let a := resolveForwardedOperand regs exMemFwd memWbFwd rs1
    let raw := wrap32 (a + signExt12To32 imm12)
    (true, raw - emod raw 2)
  | .bType op rs1 rs2 imm13 =>
    let a := resolveForwardedOperand regs exMemFwd memWbFwd rs1
    let b := resolveForwardedOperand regs exMemFwd memWbFwd rs2
    let taken := evalBranchCond op a b
    (taken, if taken then wrap32 (instPc + signExt13To32 imm13) else wrap32 (instPc + 4))
  | _ => (false, wrap32 (instPc + 4))

/-- Commit `MEM/WB` stage to architectural register file / memory using its bypass latch
    when valid (or load/store memory port). -/
def commitWbStage (s : Rv32iState) (memWb : Option (Nat × Rv32iFullInst))
    (memWbFwd : ForwardLatch) : Rv32iState :=
  match memWb with
  | none => s
  | some (wbPc, wbI) =>
    match memWbFwd.rd with
    | some rd => { s with regs := writeRegFn s.regs rd memWbFwd.val }
    | none =>
      match wbI with
      | .load _ _ _ _  => { (stepArchAtPc s wbPc wbI) with pc := s.pc }
      | .store _ _ _ _ => { (stepArchAtPc s wbPc wbI) with pc := s.pc }
      | _              => s

/-- Single-cycle step of the unified data-forwarding 5-stage RV32I pipeline:
    - WB commits `p.memWb` / `p.memWbFwd` into `sAfterWb` first (write-before-read register file
      so post-stall `.load` instructions in `MEM/WB` forward loaded memory data directly to `ID/EX`),
    - EX resolves source operands from `(sAfterWb.regs, p.exMemFwd, p.memWbFwd)`
      via `resolveForwardedOperand` (`EX/MEM` priority over `MEM/WB` over WB-updated regfile),
    - `exMemFwd` shifts into `memWbFwd` while the newly computed EX result latches into `exMemFwd`,
    - load-use hazards insert a 1-cycle bubble (`idEx := none`), and taken branches/jumps
      flush `IF/ID` + `ID/EX` using sign-extended 13-bit/21-bit PC-relative offsets. -/
def stepForwardPipe (fetch : Nat → Option Rv32iFullInst) (p : ForwardPipeState) : ForwardPipeState :=
  let sAfterWb := commitWbStage p.arch p.memWb p.memWbFwd
  match p.idEx with
  | some (exPc, exI) =>
    let newExLatch := evalExForwardLatch sAfterWb.regs p.exMemFwd p.memWbFwd exPc exI
    let (doFlush, redirectPc) := evalExControlWithForward sAfterWb.regs p.exMemFwd p.memWbFwd exPc exI
    if doFlush then
      { arch := { sAfterWb with pc := redirectPc }
        ifId := none, idEx := none, exMem := p.idEx, memWb := p.exMem
        exMemFwd := newExLatch, memWbFwd := p.exMemFwd
        flushes := p.flushes + 1, stalls := p.stalls }
    else if isLoadUseHazard p.idEx p.ifId then
      { arch := sAfterWb
        ifId := p.ifId, idEx := none, exMem := p.idEx, memWb := p.exMem
        exMemFwd := newExLatch, memWbFwd := p.exMemFwd
        flushes := p.flushes, stalls := p.stalls + 1 }
    else
      { arch := { sAfterWb with pc := wrap32 (p.arch.pc + 4) }
        ifId := (fetch p.arch.pc).map (fun i => (p.arch.pc, i))
        idEx := p.ifId, exMem := p.idEx, memWb := p.exMem
        exMemFwd := newExLatch, memWbFwd := p.exMemFwd
        flushes := p.flushes, stalls := p.stalls }
  | none =>
    { arch := { sAfterWb with pc := wrap32 (p.arch.pc + 4) }
      ifId := (fetch p.arch.pc).map (fun i => (p.arch.pc, i))
      idEx := p.ifId, exMem := none, memWb := p.exMem
      exMemFwd := { rd := none, val := 0 }, memWbFwd := p.exMemFwd
      flushes := p.flushes, stalls := p.stalls }

private theorem resolveForwardedOperand_writeRegFn_memWb
    (regs : Nat → Nat) (exMemFwd : ForwardLatch) (rd1 v1 r : Nat) :
    resolveForwardedOperand (writeRegFn regs rd1 v1) exMemFwd
      { rd := if rd1 == 0 then none else some rd1, val := v1 } r =
    resolveForwardedOperand regs exMemFwd
      { rd := if rd1 == 0 then none else some rd1, val := v1 } r := by
  let mw : ForwardLatch := { rd := if rd1 == 0 then none else some rd1, val := v1 }
  change (match selectForwardSrc exMemFwd mw r with
          | .regFile => if r == 0 then 0 else writeRegFn regs rd1 v1 r
          | .exMemForward => wrap32 exMemFwd.val
          | .memWbForward => wrap32 mw.val) =
         (match selectForwardSrc exMemFwd mw r with
          | .regFile => if r == 0 then 0 else regs r
          | .exMemForward => wrap32 exMemFwd.val
          | .memWbForward => wrap32 mw.val)
  cases hsrc : selectForwardSrc exMemFwd mw r with
  | exMemForward => rfl
  | memWbForward => rfl
  | regFile =>
    dsimp only
    cases hr0 : (r == 0) with
    | true => rfl
    | false =>
      rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      unfold selectForwardSrc at hsrc
      rw [hr0, if_neg Bool.false_ne_true] at hsrc
      cases hex : (exMemFwd.rd == some r) with
      | true => rw [hex, if_pos rfl] at hsrc; cases hsrc
      | false =>
        rw [hex, if_neg Bool.false_ne_true] at hsrc
        unfold writeRegFn
        cases hrd1 : (rd1 == 0) with
        | true => rw [if_pos rfl]
        | false =>
          rw [if_neg Bool.false_ne_true]
          have hmw : mw.rd = some rd1 := by
            show (if rd1 == 0 then none else some rd1) = some rd1
            rw [hrd1, if_neg Bool.false_ne_true]
          rw [hmw] at hsrc
          have hm : ((some rd1 == some r) = false) := by
            cases hq : (some rd1 == some r) with
            | false => rfl
            | true => rw [hq, if_pos rfl] at hsrc; cases hsrc
          have hrr : (r == rd1) = false := by
            cases Nat.decEq r rd1 with
            | isTrue heq =>
              rw [heq] at hm
              change (rd1 == rd1) = false at hm
              rw [z_nat_eq_beq_refl] at hm
              cases hm
            | isFalse heq =>
              exact _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false heq
          rw [hrr, if_neg Bool.false_ne_true]

/-- **Unified 5-Stage Data-Forwarding Pipeline Cycle-Step Equivalence Theorem** (0 axioms):
    For any 3-instruction R-type hazard chain `I1` (in `MEM/WB`), `I2` (in `EX/MEM`), and
    `I3` (in `ID/EX`) simultaneously active in `ForwardPipeState` (including `rd1 = rd2`,
    `rd = 0`, and RAW dependencies on both `I1` and `I2`), advancing `stepForwardPipe`
    computes `I3`'s exact sequential architectural value in `exMemFwd`, shifts `I2`'s bypass
    latch into `memWbFwd`, and after 2 drain cycles produces the exact sequential architectural
    register file `(stepArchAtPc (stepArchAtPc (stepArchAtPc s0 pc1 I1) pc2 I2) pc3 I3).regs`. -/
theorem stepForwardPipe_alu_chain_matches_arch
    (fetch : Nat → Option Rv32iFullInst)
    (s0 : Rv32iState) (pc1 pc2 pc3 : Nat)
    (op1 op2 op3 : ROp)
    (rd1 rd2 rd3 rs1_1 rs2_1 rs1_2 rs2_2 rs1_3 rs2_3 : Nat) :
    let i1 := Rv32iFullInst.rType op1 rd1 rs1_1 rs2_1
    let i2 := Rv32iFullInst.rType op2 rd2 rs1_2 rs2_2
    let i3 := Rv32iFullInst.rType op3 rd3 rs1_3 rs2_3
    let s1 := stepArchAtPc s0 pc1 i1
    let v1 := evalROp op1 (readReg s0 rs1_1) (readReg s0 rs2_1)
    let s2 := stepArchAtPc s1 pc2 i2
    let v2 := evalROp op2 (readReg s1 rs1_2) (readReg s1 rs2_2)
    let s3 := stepArchAtPc s2 pc3 i3
    let p0 : ForwardPipeState :=
      { arch := s0
        ifId := none
        idEx := some (pc3, i3)
        exMem := some (pc2, i2)
        memWb := some (pc1, i1)
        exMemFwd := { rd := if rd2 == 0 then none else some rd2, val := v2 }
        memWbFwd := { rd := if rd1 == 0 then none else some rd1, val := v1 }
        flushes := 0, stalls := 0 }
    let p1 := stepForwardPipe (fun _ => none) p0
    let p2 := stepForwardPipe (fun _ => none) p1
    let p3 := stepForwardPipe fetch p2
    p1.exMemFwd.val = evalROp op3 (readReg s2 rs1_3) (readReg s2 rs2_3) ∧
    p3.arch.regs = s3.regs := by
  intro i1 i2 i3 s1 v1 s2 v2 s3 p0 p1 p2 p3
  have h1 := resolveForwardedOperand_dual_matches_sequential s0.regs rd1 v1 rd2 v2 rs1_3
  have h2 := resolveForwardedOperand_dual_matches_sequential s0.regs rd1 v1 rd2 v2 rs2_3
  have hwb : ∀ (st : Rv32iState) (pc : Nat) (op : ROp) (rd rsA rsB v : Nat),
      (commitWbStage st (some (pc, .rType op rd rsA rsB))
        { rd := if rd == 0 then none else some rd, val := v }).regs =
      writeRegFn st.regs rd v := by
    intro st pc op rd rsA rsB v
    unfold commitWbStage writeRegFn
    cases hrd : (rd == 0) with
    | true =>
      rw [if_pos rfl]
      rfl
    | false =>
      rw [if_neg Bool.false_ne_true]
      dsimp only
      have hrd_ne : rd ≠ 0 := fun h0 => by rw [h0] at hrd; cases hrd
      rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false hrd_ne, if_neg Bool.false_ne_true]
  have halu :
      stepAluWithForward (commitWbStage s0 (some (pc1, i1)) p0.memWbFwd).regs
        p0.exMemFwd p0.memWbFwd op3 rs1_3 rs2_3 =
      evalROp op3 (readReg s2 rs1_3) (readReg s2 rs2_3) := by
    change stepAluWithForward
      (commitWbStage s0 (some (pc1, .rType op1 rd1 rs1_1 rs2_1))
        { rd := if rd1 == 0 then none else some rd1, val := v1 }).regs
      { rd := if rd2 == 0 then none else some rd2, val := v2 }
      { rd := if rd1 == 0 then none else some rd1, val := v1 } op3 rs1_3 rs2_3 = _
    rw [hwb s0 pc1 op1 rd1 rs1_1 rs2_1 v1]
    unfold stepAluWithForward
    rw [resolveForwardedOperand_writeRegFn_memWb, resolveForwardedOperand_writeRegFn_memWb, h1, h2]
    rfl
  have hex_val : p1.exMemFwd.val = evalROp op3 (readReg s2 rs1_3) (readReg s2 rs2_3) := by
    change (evalExForwardLatch (commitWbStage s0 p0.memWb p0.memWbFwd).regs p0.exMemFwd p0.memWbFwd pc3 i3).val = _
    unfold evalExForwardLatch
    exact halu
  refine ⟨hex_val, ?_⟩
  have hp1_regs : p1.arch.regs = s1.regs := by
    change (commitWbStage s0 (some (pc1, i1))
      { rd := if rd1 == 0 then none else some rd1, val := v1 }).regs = s1.regs
    rw [hwb s0 pc1 op1 rd1 rs1_1 rs2_1 v1]
    rfl
  have hp2_regs : p2.arch.regs = s2.regs := by
    change (commitWbStage p1.arch (some (pc2, i2))
      { rd := if rd2 == 0 then none else some rd2, val := v2 }).regs = s2.regs
    rw [hwb p1.arch pc2 op2 rd2 rs1_2 rs2_2 v2, hp1_regs]
    rfl
  have hp3_regs : p3.arch.regs = s3.regs := by
    change (commitWbStage p2.arch (some (pc3, i3))
      { rd := if rd3 == 0 then none else some rd3
        val := stepAluWithForward (commitWbStage s0 p0.memWb p0.memWbFwd).regs p0.exMemFwd p0.memWbFwd op3 rs1_3 rs2_3 }).regs = s3.regs
    rw [hwb p2.arch pc3 op3 rd3 rs1_3 rs2_3 _, hp2_regs, halu]
    rfl
  exact hp3_regs

/-- Helper step equation for `stepForwardPipe` when `idEx = none` (bubble / drain cycle),
    keeping `commitWbStage` completely opaque so load/store `edivModGo` terms never expand. -/
private theorem stepForwardPipe_idEx_none
    (fetch : Nat → Option Rv32iFullInst) (p : ForwardPipeState) (h : p.idEx = none) :
    stepForwardPipe fetch p =
    { arch := { (commitWbStage p.arch p.memWb p.memWbFwd) with pc := wrap32 (p.arch.pc + 4) }
      ifId := (fetch p.arch.pc).map (fun i => (p.arch.pc, i))
      idEx := p.ifId
      exMem := none
      memWb := p.exMem
      exMemFwd := { rd := none, val := 0 }
      memWbFwd := p.exMemFwd
      flushes := p.flushes
      stalls := p.stalls } := by
  unfold stepForwardPipe
  rw [h]

/-- Helper step equation for `stepForwardPipe` when `idEx = some (exPc, .rType op rdDst rsA rsB)`
    and `ifId = none`, keeping `commitWbStage` completely opaque. -/
private theorem stepForwardPipe_rType_ifId_none
    (fetch : Nat → Option Rv32iFullInst) (p : ForwardPipeState)
    (exPc : Nat) (op : ROp) (rdDst rsA rsB : Nat)
    (hid : p.idEx = some (exPc, .rType op rdDst rsA rsB))
    (hif : p.ifId = none) :
    stepForwardPipe fetch p =
    let sAfterWb := commitWbStage p.arch p.memWb p.memWbFwd
    { arch := { sAfterWb with pc := wrap32 (p.arch.pc + 4) }
      ifId := (fetch p.arch.pc).map (fun i => (p.arch.pc, i))
      idEx := none
      exMem := some (exPc, .rType op rdDst rsA rsB)
      memWb := p.exMem
      exMemFwd := { rd := if rdDst == 0 then none else some rdDst
                    val := stepAluWithForward sAfterWb.regs p.exMemFwd p.memWbFwd op rsA rsB }
      memWbFwd := p.exMemFwd
      flushes := p.flushes
      stalls := p.stalls } := by
  unfold stepForwardPipe
  rw [hid, hif]
  unfold evalExForwardLatch evalExControlWithForward isLoadUseHazard
  dsimp only
  rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]

private theorem commitWbStage_load_regs
    (s : Rv32iState) (newPc wbPc : Nat) (lop : LoadOp) (rd rsBase imm12 : Nat) :
    (commitWbStage { s with pc := newPc } (some (wbPc, .load lop rd rsBase imm12))
      { rd := none, val := 0 }).regs =
    (stepArchAtPc s wbPc (.load lop rd rsBase imm12)).regs := by
  cases s
  rfl

/-- **5-Stage Load-Use Stall & WB-to-EX Forwarding Equivalence Theorem** (0 axioms):
    For any load instruction `I1 = .load lop rd rsBase imm12` (`rd ≠ 0`) in `ID/EX` followed
    immediately in `IF/ID` by a RAW-dependent R-type ALU consumer `I2 = .rType op rdDst rd rs2`,
    `stepForwardPipe` detects the load-use hazard, inserts a 1-cycle stall bubble (`p1.stalls = 1`),
    forwards the WB-committed loaded memory value via `sAfterWb.regs` into `I2`'s `EX` evaluation
    on cycle 3 (`p3.exMemFwd.val`), and drains on cycle 5 to the exact sequential architectural
    register file `(stepArchAtPc (stepArchAtPc s0 pc1 I1) pc2 I2).regs`! -/
theorem stepForwardPipe_load_use_hazard_matches_arch
    (fetch : Nat → Option Rv32iFullInst)
    (s0 : Rv32iState) (pc1 pc2 : Nat)
    (lop : LoadOp) (op : ROp)
    (rd rsBase imm12 rdDst rs2 : Nat)
    (hrd_ne : rd ≠ 0) :
    let i1 := Rv32iFullInst.load lop rd rsBase imm12
    let i2 := Rv32iFullInst.rType op rdDst rd rs2
    let s1 := stepArchAtPc s0 pc1 i1
    let s2 := stepArchAtPc s1 pc2 i2
    let p0 : ForwardPipeState :=
      { arch := s0
        ifId := some (pc2, i2)
        idEx := some (pc1, i1)
        exMem := none
        memWb := none
        exMemFwd := { rd := none, val := 0 }
        memWbFwd := { rd := none, val := 0 }
        flushes := 0, stalls := 0 }
    let p1 := stepForwardPipe (fun _ => none) p0
    let p2 := stepForwardPipe (fun _ => none) p1
    let p3 := stepForwardPipe (fun _ => none) p2
    let p4 := stepForwardPipe (fun _ => none) p3
    let p5 := stepForwardPipe fetch p4
    p1.stalls = 1 ∧
    p1.idEx = none ∧
    p3.exMemFwd.val = evalROp op (readReg s1 rd) (readReg s1 rs2) ∧
    p5.arch.regs = s2.regs := by
  intro i1 i2 s1 s2 p0 p1 p2 p3 p4 p5
  have hrd_f : (rd == 0) = false := _root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false hrd_ne
  have hrd_r : (rd == rd) = true := z_nat_eq_beq_refl rd
  have hhaz : isLoadUseHazard (some (pc1, i1)) (some (pc2, i2)) = true := by
    unfold isLoadUseHazard instIsLoad instDestReg instReadsReg
    dsimp only [i1, i2]
    rw [hrd_f, if_neg Bool.false_ne_true]
    dsimp only
    rw [hrd_f, if_neg Bool.false_ne_true, hrd_r]
    rfl
  have hp1 : p1 =
      { arch := s0
        ifId := some (pc2, i2)
        idEx := none
        exMem := some (pc1, i1)
        memWb := none
        exMemFwd := { rd := none, val := 0 }
        memWbFwd := { rd := none, val := 0 }
        flushes := 0, stalls := 1 } := by
    show stepForwardPipe (fun _ => none) p0 = _
    unfold stepForwardPipe commitWbStage evalExForwardLatch evalExControlWithForward
    dsimp only [p0, i1]
    rw [if_neg Bool.false_ne_true, hhaz, if_pos rfl]
  have hp2 : p2 =
      { arch := { s0 with pc := wrap32 (s0.pc + 4) }
        ifId := none
        idEx := some (pc2, i2)
        exMem := none
        memWb := some (pc1, i1)
        exMemFwd := { rd := none, val := 0 }
        memWbFwd := { rd := none, val := 0 }
        flushes := 0, stalls := 1 } := by
    show stepForwardPipe (fun _ => none) p1 = _
    rw [hp1, stepForwardPipe_idEx_none _ _ rfl]
    rfl
  have hres_none : ∀ (regs : Nat → Nat) (r : Nat),
      resolveForwardedOperand regs { rd := none, val := 0 } { rd := none, val := 0 } r =
      (if r == 0 then 0 else regs r) := by
    intro regs r
    unfold resolveForwardedOperand selectForwardSrc
    cases (r == 0) <;> rfl
  have hex3 :
      stepAluWithForward s1.regs { rd := none, val := 0 } { rd := none, val := 0 } op rd rs2 =
      evalROp op (readReg s1 rd) (readReg s1 rs2) := by
    unfold stepAluWithForward readReg
    rw [hres_none s1.regs rd, hres_none s1.regs rs2]
  have hex_wb : ∃ sWb3 : Rv32iState,
      commitWbStage { s0 with pc := wrap32 (s0.pc + 4) } (some (pc1, i1)) { rd := none, val := 0 } = sWb3 :=
    ⟨_, rfl⟩
  cases hex_wb with
  | intro sWb3 hsWb3 =>
    have hsAfter3_regs : sWb3.regs = s1.regs := by
      rw [← hsWb3]
      exact commitWbStage_load_regs s0 (wrap32 (s0.pc + 4)) pc1 lop rd rsBase imm12
    have hex_s1 : ∃ st1 : Rv32iState, s1 = st1 := ⟨_, rfl⟩
    cases hex_s1 with
    | intro st1 hst1 =>
      have hsAfter3_st1 : sWb3.regs = st1.regs := Eq.trans hsAfter3_regs (congrArg Rv32iState.regs hst1)
      have hex3_st1 :
          stepAluWithForward st1.regs { rd := none, val := 0 } { rd := none, val := 0 } op rd rs2 =
          evalROp op (readReg st1 rd) (readReg st1 rs2) := by
        unfold stepAluWithForward readReg
        rw [hres_none st1.regs rd, hres_none st1.regs rs2]
      let latch3 : ForwardLatch :=
        { rd := if rdDst == 0 then none else some rdDst
          val := evalROp op (readReg st1 rd) (readReg st1 rs2) }
      have hp3 : p3 =
          { arch := { sWb3 with pc := wrap32 (wrap32 (s0.pc + 4) + 4) }
            ifId := none
            idEx := none
            exMem := some (pc2, i2)
            memWb := none
            exMemFwd := latch3
            memWbFwd := { rd := none, val := 0 }
            flushes := 0, stalls := 1 } := by
        show stepForwardPipe (fun _ => none) p2 = _
        rw [hp2, stepForwardPipe_rType_ifId_none _ _ pc2 op rdDst rd rs2 rfl rfl]
        dsimp only [Option.map]
        rw [hsWb3, hsAfter3_st1, hex3_st1]
      have hp4 : p4 =
          { arch := { sWb3 with pc := wrap32 (wrap32 (wrap32 (s0.pc + 4) + 4) + 4) }
            ifId := none
            idEx := none
            exMem := none
            memWb := some (pc2, i2)
            exMemFwd := { rd := none, val := 0 }
            memWbFwd := latch3
            flushes := 0, stalls := 1 } := by
        show stepForwardPipe (fun _ => none) p3 = _
        rw [hp3, stepForwardPipe_idEx_none _ _ rfl]
        cases sWb3
        rfl
      have hwb_alu : ∀ (st : Rv32iState),
          (commitWbStage st (some (pc2, i2)) latch3).regs =
          writeRegFn st.regs rdDst (evalROp op (readReg st1 rd) (readReg st1 rs2)) := by
        intro st
        unfold commitWbStage writeRegFn latch3
        dsimp only [i2]
        cases hd0 : (rdDst == 0) with
        | true =>
          rw [if_pos rfl]
          rfl
        | false =>
          rw [if_neg Bool.false_ne_true]
          dsimp only
          have hd_ne : rdDst ≠ 0 := fun h0 => by rw [h0] at hd0; cases hd0
          rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_642_z_nat_ne_beq_false hd_ne, if_neg Bool.false_ne_true]
      have hs2_regs : s2.regs = writeRegFn st1.regs rdDst (evalROp op (readReg st1 rd) (readReg st1 rs2)) := by
        show (stepArchAtPc s1 pc2 i2).regs = _
        rw [hst1]
        rfl
      have hp5_regs : p5.arch.regs = s2.regs := by
        show (stepForwardPipe fetch p4).arch.regs = s2.regs
        rw [hp4, stepForwardPipe_idEx_none _ _ rfl]
        have harch_regs :
            ({ (commitWbStage { sWb3 with pc := wrap32 (wrap32 (wrap32 (s0.pc + 4) + 4) + 4) }
                 (some (pc2, i2)) latch3) with
               pc := wrap32 (({ sWb3 with pc := wrap32 (wrap32 (wrap32 (s0.pc + 4) + 4) + 4) }).pc + 4) }).regs =
            (commitWbStage { sWb3 with pc := wrap32 (wrap32 (wrap32 (s0.pc + 4) + 4) + 4) }
              (some (pc2, i2)) latch3).regs := rfl
        rw [harch_regs, hwb_alu]
        change writeRegFn sWb3.regs rdDst (evalROp op (readReg st1 rd) (readReg st1 rs2)) = s2.regs
        rw [hsAfter3_st1, hs2_regs]
      have hp1_s : p1.stalls = 1 := by rw [hp1]
      have hp1_id : p1.idEx = none := by rw [hp1]
      have hp3_val : p3.exMemFwd.val = evalROp op (readReg s1 rd) (readReg s1 rs2) := by
        rw [hp3]
        change evalROp op (readReg st1 rd) (readReg st1 rs2) = evalROp op (readReg s1 rd) (readReg s1 rs2)
        rw [← hst1]
      exact ⟨hp1_s, hp1_id, hp3_val, hp5_regs⟩

/-- **Sign-Extended Backward `JAL` (`imm21`) & Taken Branch (`imm13`) Redirect Theorem** (0 axioms):
    Certifies that negative 21-bit `JAL` (`-4 = 0x1FFFFC`, `-1048576 = 0x100000`) and negative
    13-bit taken `BEQ` (`-4 = 0x1FFC`, `-4096 = 0x1000`) offsets sign-extend and wrap backward
    identically in both `stepArchRv32i` and `evalExControlWithForward` (rather than jumping forward
    by `+2 MB` / `+8 KB`). -/
theorem rv32i_backward_jal_and_branch_signext_redirect (s : Rv32iState) :
    (stepArchRv32i { s with pc := 0x1000 } (.jType 1 0x1FFFFC)).pc = 0x0FFC ∧
    (stepArchRv32i { s with pc := 0x200000 } (.jType 1 0x100000)).pc = 0x100000 ∧
    (stepArchRv32i { s with pc := 0x1000 } (.bType .beq 0 0 0x1FFC)).pc = 0x0FFC ∧
    (stepArchRv32i { s with pc := 0x2000 } (.bType .beq 0 0 0x1000)).pc = 0x1000 ∧
    evalExControlWithForward s.regs { rd := none, val := 0 } { rd := none, val := 0 }
      0x1000 (.jType 1 0x1FFFFC) = (true, 0x0FFC) ∧
    evalExControlWithForward s.regs { rd := none, val := 0 } { rd := none, val := 0 }
      0x1000 (.bType .beq 0 0 0x1FFC) = (true, 0x0FFC) := by
  have hse21_m4 : signExt21To32 0x1FFFFC = 0xFFFFFFFC := by
    unfold signExt21To32
    rw [emod_eq_of_lt 0x1FFFFC 2097152 (by decide)]
    decide
  have hse21_min : signExt21To32 0x100000 = 0xFFF00000 := by
    unfold signExt21To32
    rw [emod_eq_of_lt 0x100000 2097152 (by decide)]
    decide
  have hse13_m4 : signExt13To32 0x1FFC = 0xFFFFFFFC := by
    unfold signExt13To32
    rw [emod_eq_of_lt 0x1FFC 8192 (by decide)]
    decide
  have hse13_min : signExt13To32 0x1000 = 0xFFFFF000 := by
    unfold signExt13To32
    rw [emod_eq_of_lt 0x1000 8192 (by decide)]
    decide
  have hw1 : wrap32 (0x1000 + 0xFFFFFFFC) = 0x0FFC := by
    unfold wrap32
    have heq : 0x1000 + 0xFFFFFFFC = POW2_32 * 1 + 0x0FFC := by unfold POW2_32; decide
    rw [heq, emod_add_mul POW2_32 1 0x0FFC (by decide) (by decide)]
  have hw2 : wrap32 (0x200000 + 0xFFF00000) = 0x100000 := by
    unfold wrap32
    have heq : 0x200000 + 0xFFF00000 = POW2_32 * 1 + 0x100000 := by unfold POW2_32; decide
    rw [heq, emod_add_mul POW2_32 1 0x100000 (by decide) (by decide)]
  have hw3 : wrap32 (0x2000 + 0xFFFFF000) = 0x1000 := by
    unfold wrap32
    have heq : 0x2000 + 0xFFFFF000 = POW2_32 * 1 + 0x1000 := by unfold POW2_32; decide
    rw [heq, emod_add_mul POW2_32 1 0x1000 (by decide) (by decide)]
  have hbeq0 : evalBranchCond .beq 0 0 = true := by decide
  have h00 : ((0 : Nat) == 0) = true := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stepArchRv32i; dsimp only; rw [hse21_m4, hw1]
  · unfold stepArchRv32i; dsimp only; rw [hse21_min, hw2]
  · unfold stepArchRv32i readReg; dsimp only; rw [h00, if_pos rfl, hbeq0, if_pos rfl, hse13_m4, hw1]
  · unfold stepArchRv32i readReg; dsimp only; rw [h00, if_pos rfl, hbeq0, if_pos rfl, hse13_min, hw3]
  · unfold evalExControlWithForward; dsimp only; rw [hse21_m4, hw1]
  · unfold evalExControlWithForward resolveForwardedOperand selectForwardSrc; dsimp only
    rw [h00, if_pos rfl]; dsimp only; rw [if_pos rfl, hbeq0, if_pos rfl, hse13_m4, hw1]

/-! =====================================================================
    Track 4 Additions:
    1. General GDSII v6.0 Timestamp (12 × U16) & Arbitrary N-Vertex Polygon Stream
    2. GerberCmd Bridge (`AxiomaticCircuits.GerberCmd` ↔ `VerifiedFoundry.GerberCmd`)
    3. Complete 40-Instruction RV32I + Traps + Checked Stepper (`FENCE`/`ECALL`/`EBREAK`)
    4. MEM-Stage Store-to-Load Forwarding & Inductive `N`-Instruction Pipeline Refinement
    ===================================================================== -/

section Track4HardwareSerialization

/-! ### 1. General GDSII v6.0 Timestamp & Arbitrary N-Vertex Polygon Stream -/

/-- Complete 12-word (24-byte) GDSII v6.0 timestamp for `BGNLIB` (`0x01, 0x02`) and
    `BGNSTR` (`0x05, 0x02`) header records. -/
structure GdsTimestamp12 where
  modYear  : GdsU16
  modMonth : GdsU16
  modDay   : GdsU16
  modHour  : GdsU16
  modMin   : GdsU16
  modSec   : GdsU16
  accYear  : GdsU16
  accMonth : GdsU16
  accDay   : GdsU16
  accHour  : GdsU16
  accMin   : GdsU16
  accSec   : GdsU16

private def encodeU16Pair (u : GdsU16) : List UInt8 :=
  let p := encodeBE16 u
  [p.1, p.2]

/-- Encode a `GdsTimestamp12` into exactly 24 big-endian bytes. -/
def encodeGdsTimestamp12 (ts : GdsTimestamp12) : List UInt8 :=
  encodeU16Pair ts.modYear ++ encodeU16Pair ts.modMonth ++ encodeU16Pair ts.modDay ++
  encodeU16Pair ts.modHour ++ encodeU16Pair ts.modMin ++ encodeU16Pair ts.modSec ++
  encodeU16Pair ts.accYear ++ encodeU16Pair ts.accMonth ++ encodeU16Pair ts.accDay ++
  encodeU16Pair ts.accHour ++ encodeU16Pair ts.accMin ++ encodeU16Pair ts.accSec

/-- Decode a 24-byte big-endian `GdsTimestamp12`, returning remaining bytes. -/
def decodeGdsTimestamp12 : List UInt8 → Option (GdsTimestamp12 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 ::
    b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: rest =>
    some ({
      modYear  := decodeBE16 (b0, b1),
      modMonth := decodeBE16 (b2, b3),
      modDay   := decodeBE16 (b4, b5),
      modHour  := decodeBE16 (b6, b7),
      modMin   := decodeBE16 (b8, b9),
      modSec   := decodeBE16 (b10, b11),
      accYear  := decodeBE16 (b12, b13),
      accMonth := decodeBE16 (b14, b15),
      accDay   := decodeBE16 (b16, b17),
      accHour  := decodeBE16 (b18, b19),
      accMin   := decodeBE16 (b20, b21),
      accSec   := decodeBE16 (b22, b23)
    }, rest)
  | _ => none

theorem encodeGdsTimestamp12_length (ts : GdsTimestamp12) :
    (encodeGdsTimestamp12 ts).length = 24 := by
  unfold encodeGdsTimestamp12 encodeU16Pair
  rfl


private theorem za_t4_cons_append {α : Type} (a : α) (xs ys : List α) :
    (a :: xs) ++ ys = a :: (xs ++ ys) := rfl


theorem decodeGdsTimestamp12_encode (ts : GdsTimestamp12) (rest : List UInt8) :
    decodeGdsTimestamp12 (encodeGdsTimestamp12 ts ++ rest) = some (ts, rest) := by
  unfold encodeGdsTimestamp12 encodeU16Pair decodeGdsTimestamp12
  repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
  repeat rw [za_t4_cons_append]
  repeat rw [z_list_nil_append]
  dsimp only
  rw [decodeBE16_encodeBE16, decodeBE16_encodeBE16, decodeBE16_encodeBE16,
      decodeBE16_encodeBE16, decodeBE16_encodeBE16, decodeBE16_encodeBE16,
      decodeBE16_encodeBE16, decodeBE16_encodeBE16, decodeBE16_encodeBE16,
      decodeBE16_encodeBE16, decodeBE16_encodeBE16, decodeBE16_encodeBE16]

/-- Encode a 28-byte GDSII `BGNLIB` (`0x01, 0x02`) or `BGNSTR` (`0x05, 0x02`) header record. -/
def encodeGdsBgnRec (recType dataType : UInt8) (ts : GdsTimestamp12) : List UInt8 :=
  mkU8 0x00 :: mkU8 0x1C :: recType :: dataType :: encodeGdsTimestamp12 ts

/-- Decode a 28-byte GDSII `BGNLIB` or `BGNSTR` header record. -/
def decodeGdsBgnRec (recType dataType : UInt8) :
    List UInt8 → Option (GdsTimestamp12 × List UInt8)
  | b0 :: b1 :: rt :: dt :: rest =>
    if Nat.beq b0.toNat 0x00 && Nat.beq b1.toNat 0x1C &&
       Nat.beq rt.toNat recType.toNat && Nat.beq dt.toNat dataType.toNat then
      decodeGdsTimestamp12 rest
    else none
  | _ => none


theorem decodeGdsBgnRec_encode (recType dataType : UInt8) (ts : GdsTimestamp12) (rest : List UInt8) :
    decodeGdsBgnRec recType dataType (encodeGdsBgnRec recType dataType ts ++ rest) = some (ts, rest) := by
  unfold encodeGdsBgnRec decodeGdsBgnRec
  rw [za_t4_cons_append, za_t4_cons_append, za_t4_cons_append, za_t4_cons_append]
  dsimp only
  have hb0 : Nat.beq (mkU8 0x00).toNat 0x00 = true := rfl
  have hb1 : Nat.beq (mkU8 0x1C).toNat 0x1C = true := rfl
  have hrt : Nat.beq recType.toNat recType.toNat = true := _root_.AxiomaticCircuits.shared_nat_beq_refl recType.toNat
  have hdt : Nat.beq dataType.toNat dataType.toNat = true := _root_.AxiomaticCircuits.shared_nat_beq_refl dataType.toNat
  rw [hb0, hb1, hrt, hdt]
  exact decodeGdsTimestamp12_encode ts rest

/-- General closed `N`-vertex GDSII v6.0 boundary polygon (`N ≥ 4`, arbitrary vertices). -/
structure GdsPolygon where
  layer    : GdsU16
  datatype : GdsU16
  pts      : List (GdsU32 × GdsU32)

/-- Compile a single `GdsPolygon` into GDSII v6.0 bytes (`BOUNDARY`, `LAYER`, `DATATYPE`, `XY`, `ENDEL`)
    reusing `encodeGdsXyRecord`. -/
def compileGdsiiPolygonStream (poly : GdsPolygon) : Option (List UInt8) :=
  match encodeGdsXyRecord poly.pts with
  | none => none
  | some xyBytes =>
    let l := encodeBE16 poly.layer
    let d := encodeBE16 poly.datatype
    some (
      [mkU8 0x00, mkU8 0x04, mkU8 0x08, mkU8 0x00] ++
      [mkU8 0x00, mkU8 0x06, mkU8 0x0D, mkU8 0x02, l.1, l.2] ++
      [mkU8 0x00, mkU8 0x06, mkU8 0x0E, mkU8 0x02, d.1, d.2] ++
      xyBytes ++
      [mkU8 0x00, mkU8 0x04, mkU8 0x11, mkU8 0x00]
    )

private def splitEndel : List UInt8 → Option (List UInt8)
  | [] => none
  | [b0, b1, b2, b3] =>
    if Nat.beq b0.toNat 0x00 && Nat.beq b1.toNat 0x04 &&
       Nat.beq b2.toNat 0x11 && Nat.beq b3.toNat 0x00 then some [] else none
  | b :: rest => (splitEndel rest).map (fun xs => b :: xs)

private theorem splitEndel_cons_of_len_ge_4 (a : UInt8) (ys : List UInt8) (h : 4 ≤ ys.length) :
    splitEndel (a :: ys) = (splitEndel ys).map (fun xs => a :: xs) := by
  cases ys with
  | nil => dsimp only [List.length] at h; exact absurd h (by decide)
  | cons _ ys1 =>
    cases ys1 with
    | nil => dsimp only [List.length] at h; exact absurd h (by decide)
    | cons _ ys2 =>
      cases ys2 with
      | nil => dsimp only [List.length] at h; exact absurd h (by decide)
      | cons _ ys3 =>
        cases ys3 with
        | nil => dsimp only [List.length] at h; exact absurd h (by decide)
        | cons _ _ => rfl

private theorem splitEndel_append (xs : List UInt8) :
    splitEndel (xs ++ [mkU8 0x00, mkU8 0x04, mkU8 0x11, mkU8 0x00]) = some xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hlen : 4 ≤ (rest ++ [mkU8 0x00, mkU8 0x04, mkU8 0x11, mkU8 0x00]).length := by
      rw [_root_.AxiomaticCircuits.VerifiedFoundry.shared_229_z_list_length_append]
      exact Nat.le_add_left 4 rest.length
    rw [za_t4_cons_append, splitEndel_cons_of_len_ge_4 a _ hlen, ih]
    rfl

/-- Parse a single `GdsPolygon` from GDSII v6.0 bytes using `decodeGdsXyRecord`. -/
def parseGdsiiPolygonStream : List UInt8 → Option GdsPolygon
  | b0 :: b1 :: b2 :: b3 ::
    l0 :: l1 :: l2 :: l3 :: lb0 :: lb1 ::
    d0 :: d1 :: d2 :: d3 :: db0 :: db1 :: rest =>
    if Nat.beq b0.toNat 0x00 && Nat.beq b1.toNat 0x04 && Nat.beq b2.toNat 0x08 && Nat.beq b3.toNat 0x00 &&
       Nat.beq l0.toNat 0x00 && Nat.beq l1.toNat 0x06 && Nat.beq l2.toNat 0x0D && Nat.beq l3.toNat 0x02 &&
       Nat.beq d0.toNat 0x00 && Nat.beq d1.toNat 0x06 && Nat.beq d2.toNat 0x0E && Nat.beq d3.toNat 0x02 then
      match splitEndel rest with
      | none => none
      | some xyBytes =>
        match decodeGdsXyRecord xyBytes with
        | none => none
        | some pts => some { layer := decodeBE16 (lb0, lb1), datatype := decodeBE16 (db0, db1), pts := pts }
    else none
  | _ => none

/-- Exact byte-level round-trip theorem for arbitrary closed `N`-vertex GDSII v6.0 polygons (`N ≥ 4`). -/
theorem gdsii_general_polygon_stream_roundtrip (poly : GdsPolygon) (bs : List UInt8)
    (hcomp : compileGdsiiPolygonStream poly = some bs) :
    parseGdsiiPolygonStream bs = some poly := by
  unfold compileGdsiiPolygonStream at hcomp
  cases hxy : encodeGdsXyRecord poly.pts with
  | none =>
    rw [hxy] at hcomp
    exact Option.noConfusion hcomp
  | some xyBytes =>
    rw [hxy] at hcomp
    cases hcomp
    have hdec : decodeGdsXyRecord xyBytes = some poly.pts :=
      (decodeGdsXyRecord_encodeGdsXyRecord poly.pts xyBytes hxy).1
    repeat rw [_root_.AxiomaticCircuits.shared_809_list_append_assoc]
    repeat rw [za_t4_cons_append]
    repeat rw [z_list_nil_append]
    unfold parseGdsiiPolygonStream
    dsimp only
    rw [splitEndel_append xyBytes]
    have hhdr :
        ((mkU8 0x00).toNat.beq 0x00 && (mkU8 0x04).toNat.beq 0x04 &&
         (mkU8 0x08).toNat.beq 0x08 && (mkU8 0x00).toNat.beq 0x00 &&
         (mkU8 0x00).toNat.beq 0x00 && (mkU8 0x06).toNat.beq 0x06 &&
         (mkU8 0x0D).toNat.beq 0x0D && (mkU8 0x02).toNat.beq 0x02 &&
         (mkU8 0x00).toNat.beq 0x00 && (mkU8 0x06).toNat.beq 0x06 &&
         (mkU8 0x0E).toNat.beq 0x0E && (mkU8 0x02).toNat.beq 0x02) = true := rfl
    rw [hhdr]
    dsimp only
    rw [hdec]
    dsimp only
    rw [decodeBE16_encodeBE16, decodeBE16_encodeBE16]
    rfl

/-! ### 2. GerberCmd Deduplication / Bridge -/

/-- Embed the minimal `AxiomaticCircuits.GerberCmd` (`moveTo`/`drawTo`) into
    `VerifiedFoundry.GerberCmd`. -/
def gerberCmdToVerified : AxiomaticCircuits.GerberCmd → GerberCmd
  | .moveTo x y => .moveTo x y
  | .drawTo x y => .drawTo x y

/-- Partial projection from `VerifiedFoundry.GerberCmd` back to `AxiomaticCircuits.GerberCmd`. -/
def gerberCmdFromVerified? : GerberCmd → Option AxiomaticCircuits.GerberCmd
  | .moveTo x y => some (.moveTo x y)
  | .drawTo x y => some (.drawTo x y)
  | .selectAperture _ => none
  | .flashAt _ _ => none

theorem gerberCmd_bridge_roundtrip (c : AxiomaticCircuits.GerberCmd) :
    gerberCmdFromVerified? (gerberCmdToVerified c) = some c := by
  cases c with
  | moveTo x y => rfl
  | drawTo x y => rfl

/-! ### 3. Complete 40-Instruction RV32I + Traps + Checked Stepper -/

/-- Complete 40-instruction base RV32I ISA AST: extends the 37-instruction `Rv32iFullInst`
    with `fence`, `ecall`, and `ebreak`. -/
inductive Rv32iSysFullInst where
  | base   (i : Rv32iFullInst)
  | fence  (fm pred succ : Nat)
  | ecall
  | ebreak
  deriving Repr, DecidableEq

/-- RV32I architectural synchronous trap causes. -/
inductive Rv32iTrap where
  | misalignedFetch (pc : Nat)
  | misalignedLoad  (addr : Nat)
  | misalignedStore (addr : Nat)
  | ecallTrap       (pc : Nat)
  | ebreakTrap      (pc : Nat)
  | illegalInst     (word : Nat)
  deriving Repr, DecidableEq

/-- Encode any of the 40 base RV32I instructions to its 32-bit machine word. -/
def encodeRv32iSysWord : Rv32iSysFullInst → Nat
  | .base i              => encodeRv32iWord i
  | .fence fm pred succ  =>
    0x0F + (emod succ 16) * pow2 20 + (emod pred 16) * pow2 24 + (emod fm 16) * pow2 28
  | .ecall               => 0x00000073
  | .ebreak              => 0x00100073

/-- Decode any 32-bit machine word into `Rv32iSysFullInst` (all 40 base RV32I instructions). -/
def decodeRv32iSysWord (w : Nat) : Option Rv32iSysFullInst :=
  if w == 0x00000073 then some .ecall
  else if w == 0x00100073 then some .ebreak
  else if emod w 128 == 0x0F then
    let funct3 := getBits w 12 3
    let rd     := getBits w 7 5
    let rs1    := getBits w 15 5
    if funct3 == 0 && rd == 0 && rs1 == 0 then
      some (.fence (getBits w 28 4) (getBits w 24 4) (getBits w 20 4))
    else none
  else
    (decodeRv32iWord w).map .base

theorem decodeRv32iSysWord_encode_ecall :
    decodeRv32iSysWord (encodeRv32iSysWord .ecall) = some .ecall := by decide

theorem decodeRv32iSysWord_encode_ebreak :
    decodeRv32iSysWord (encodeRv32iSysWord .ebreak) = some .ebreak := by decide


private theorem za_t4_fence_decomp (fm pred succ : Nat) :
    0x0F + succ * pow2 20 + pred * pow2 24 + fm * pow2 28 =
      0x0F + 128 * (succ * pow2 13 + pred * pow2 17 + fm * pow2 21) := by
  have h20 : pow2 20 = 128 * pow2 13 := by decide
  have h24 : pow2 24 = 128 * pow2 17 := by decide
  have h28 : pow2 28 = 128 * pow2 21 := by decide
  rw [h20, h24, h28, Nat.mul_add, Nat.mul_add]
  have hs : succ * (128 * pow2 13) = 128 * (succ * pow2 13) := by
    rw [← _root_.FieldLean.Core.uNat_mul_assoc_aux, Nat.mul_comm succ 128, _root_.FieldLean.Core.uNat_mul_assoc_aux]
  have hp : pred * (128 * pow2 17) = 128 * (pred * pow2 17) := by
    rw [← _root_.FieldLean.Core.uNat_mul_assoc_aux, Nat.mul_comm pred 128, _root_.FieldLean.Core.uNat_mul_assoc_aux]
  have hf : fm * (128 * pow2 21) = 128 * (fm * pow2 21) := by
    rw [← _root_.FieldLean.Core.uNat_mul_assoc_aux, Nat.mul_comm fm 128, _root_.FieldLean.Core.uNat_mul_assoc_aux]
  rw [hs, hp, hf, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (128 * (succ * pow2 13))]

theorem decodeRv32iSysWord_encode_fence (fm pred succ : Nat)
    (hf : fm < 16) (hp : pred < 16) (hs : succ < 16) :
    decodeRv32iSysWord (encodeRv32iSysWord (.fence fm pred succ)) = some (.fence fm pred succ) := by
  unfold encodeRv32iSysWord decodeRv32iSysWord
  dsimp only
  have hm_f : emod fm 16 = fm := emod_eq_of_lt fm 16 hf
  have hm_p : emod pred 16 = pred := emod_eq_of_lt pred 16 hp
  have hm_s : emod succ 16 = succ := emod_eq_of_lt succ 16 hs
  rw [hm_f, hm_p, hm_s]
  let w := 0x0F + succ * pow2 20 + pred * pow2 24 + fm * pow2 28
  have hw_eq : emod w 128 = 0x0F := by
    change emod (0x0F + succ * pow2 20 + pred * pow2 24 + fm * pow2 28) 128 = 0x0F
    rw [za_t4_fence_decomp fm pred succ, Nat.add_comm, emod_add_mul 128 _ 0x0F (by decide) (by decide)]
  have h1 : (w == 0x00000073) = false := by
    change decide (w = 0x00000073) = false
    cases instDecidableEqNat w 0x00000073 with
    | isFalse _ => rfl
    | isTrue heq =>
      have h73 : emod w 128 = 0x73 := by
        rw [heq]
        exact emod_eq_of_lt 0x00000073 128 (by decide)
      rw [hw_eq] at h73; exact absurd h73 (by decide)
  have h2 : (w == 0x00100073) = false := by
    change decide (w = 0x00100073) = false
    cases instDecidableEqNat w 0x00100073 with
    | isFalse _ => rfl
    | isTrue heq =>
      have h73 : emod w 128 = 0x73 := by
        rw [heq]
        have hsp : (0x00100073 : Nat) = 128 * 8192 + 0x73 := rfl
        rw [hsp]
        exact emod_add_mul 128 8192 0x73 (by decide) (by decide)
      rw [hw_eq] at h73; exact absurd h73 (by decide)
  change (if (w == 0x00000073) = true then some Rv32iSysFullInst.ecall
          else if (w == 0x00100073) = true then some Rv32iSysFullInst.ebreak
          else if (emod w 128 == 0x0F) = true then
            let funct3 := getBits w 12 3
            let rd     := getBits w 7 5
            let rs1    := getBits w 15 5
            if (funct3 == 0 && rd == 0 && rs1 == 0) = true then
              some (Rv32iSysFullInst.fence (getBits w 28 4) (getBits w 24 4) (getBits w 20 4))
            else none
          else Option.map Rv32iSysFullInst.base (decodeRv32iWord w)) = some (.fence fm pred succ)
  rw [h1, h2, hw_eq]
  dsimp only
  have hf3 : getBits w 12 3 = 0 := by
    unfold getBits
    have hsplit : w = 0x0F + 0 * pow2 12 +
        (succ * pow2 5 + pred * pow2 9 + fm * pow2 13) * (pow2 12 * pow2 3) := by
      change 0x0F + succ * pow2 20 + pred * pow2 24 + fm * pow2 28 = _
      have c20 : pow2 20 = pow2 5 * (pow2 12 * pow2 3) := by decide
      have c24 : pow2 24 = pow2 9 * (pow2 12 * pow2 3) := by decide
      have c28 : pow2 28 = pow2 13 * (pow2 12 * pow2 3) := by decide
      rw [Nat.zero_mul, Nat.add_zero, c20, c24, c28,
          _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul,
          ← _root_.FieldLean.Core.uNat_mul_assoc_aux succ, ← _root_.FieldLean.Core.uNat_mul_assoc_aux pred, ← _root_.FieldLean.Core.uNat_mul_assoc_aux fm,
          Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (succ * pow2 5 * (pow2 12 * pow2 3))]
    rw [hsplit]
    exact getBits_middle 0x0F 0 _ (pow2 12) (pow2 3) (by decide) (by decide) (by decide) (by decide)
  have hrd0 : getBits w 7 5 = 0 := by
    unfold getBits
    have hsplit : w = 0x0F + 0 * pow2 7 +
        (succ * pow2 8 + pred * pow2 12 + fm * pow2 16) * (pow2 7 * pow2 5) := by
      change 0x0F + succ * pow2 20 + pred * pow2 24 + fm * pow2 28 = _
      have c20 : pow2 20 = pow2 8 * (pow2 7 * pow2 5) := by decide
      have c24 : pow2 24 = pow2 12 * (pow2 7 * pow2 5) := by decide
      have c28 : pow2 28 = pow2 16 * (pow2 7 * pow2 5) := by decide
      rw [Nat.zero_mul, Nat.add_zero, c20, c24, c28,
          _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul,
          ← _root_.FieldLean.Core.uNat_mul_assoc_aux succ, ← _root_.FieldLean.Core.uNat_mul_assoc_aux pred, ← _root_.FieldLean.Core.uNat_mul_assoc_aux fm,
          Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (succ * pow2 8 * (pow2 7 * pow2 5))]
    rw [hsplit]
    exact getBits_middle 0x0F 0 _ (pow2 7) (pow2 5) (by decide) (by decide) (by decide) (by decide)
  have hrs10 : getBits w 15 5 = 0 := by
    unfold getBits
    have hsplit : w = 0x0F + 0 * pow2 15 +
        (succ + pred * pow2 4 + fm * pow2 8) * (pow2 15 * pow2 5) := by
      change 0x0F + succ * pow2 20 + pred * pow2 24 + fm * pow2 28 = _
      have c20 : pow2 20 = pow2 15 * pow2 5 := by decide
      have c24 : pow2 24 = pow2 4 * (pow2 15 * pow2 5) := by decide
      have c28 : pow2 28 = pow2 8 * (pow2 15 * pow2 5) := by decide
      rw [Nat.zero_mul, Nat.add_zero, c20, c24, c28,
          _root_.FieldLean.Core.uNat_add_mul, _root_.FieldLean.Core.uNat_add_mul,
          ← _root_.FieldLean.Core.uNat_mul_assoc_aux pred, ← _root_.FieldLean.Core.uNat_mul_assoc_aux fm,
          Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (succ * (pow2 15 * pow2 5))]
    rw [hsplit]
    exact getBits_middle 0x0F 0 _ (pow2 15) (pow2 5) (by decide) (by decide) (by decide) (by decide)
  have hsucc : getBits w 20 4 = succ := by
    unfold getBits
    have hsplit : w = 0x0F + succ * pow2 20 +
        (pred + fm * pow2 4) * (pow2 20 * pow2 4) := by
      change 0x0F + succ * pow2 20 + pred * pow2 24 + fm * pow2 28 = _
      have c24 : pow2 24 = pow2 20 * pow2 4 := by decide
      have c28 : pow2 28 = pow2 4 * (pow2 20 * pow2 4) := by decide
      rw [c24, c28, _root_.FieldLean.Core.uNat_add_mul, ← _root_.FieldLean.Core.uNat_mul_assoc_aux fm, Nat.add_assoc]
    rw [hsplit]
    exact getBits_middle 0x0F succ _ (pow2 20) (pow2 4) (by decide) hs (by decide) (by decide)
  have hlo24 : 0x0F + succ * pow2 20 < pow2 24 := by
    have hmul : pow2 24 = pow2 20 * pow2 4 := by decide
    rw [hmul]
    exact pack_lt 0x0F succ (pow2 20) (pow2 4) (by decide) hs
  have hpred : getBits w 24 4 = pred := by
    unfold getBits
    have hsplit : w = (0x0F + succ * pow2 20) + pred * pow2 24 +
        fm * (pow2 24 * pow2 4) := by
      change 0x0F + succ * pow2 20 + pred * pow2 24 + fm * pow2 28 = _
      have c28 : pow2 28 = pow2 24 * pow2 4 := by decide
      rw [c28]
    rw [hsplit]
    exact getBits_middle (0x0F + succ * pow2 20) pred fm (pow2 24) (pow2 4) hlo24 hp (by decide) (by decide)
  have hlo28 : (0x0F + succ * pow2 20) + pred * pow2 24 < pow2 28 := by
    have hmul : pow2 28 = pow2 24 * pow2 4 := by decide
    rw [hmul]
    exact pack_lt (0x0F + succ * pow2 20) pred (pow2 24) (pow2 4) hlo24 hp
  have hfm : getBits w 28 4 = fm := by
    unfold getBits
    have hed : ediv w (pow2 28) = fm :=
      getBits_high ((0x0F + succ * pow2 20) + pred * pow2 24) fm (pow2 28) hlo28 (by decide)
    rw [hed]
    exact emod_eq_of_lt fm (pow2 4) hf
  rw [hf3, hrd0, hrs10, hsucc, hpred, hfm]
  rfl

/-- Trap-checked architectural stepper for all 40 base RV32I instructions.
    Enforces 4-byte fetch alignment, load/store natural alignment, and raises `ecallTrap`/`ebreakTrap`. -/
def stepArchRv32iChecked (s : Rv32iState) (inst : Rv32iSysFullInst) :
    Except Rv32iTrap Rv32iState :=
  if emod s.pc 4 != 0 then
    .error (.misalignedFetch s.pc)
  else
    match inst with
    | .ecall  => .error (.ecallTrap s.pc)
    | .ebreak => .error (.ebreakTrap s.pc)
    | .fence _ _ _ => .ok { s with pc := wrap32 (s.pc + 4) }
    | .base i =>
      match i with
      | .load .lw _ rs1 imm12 =>
        let addr := wrap32 (readReg s rs1 + signExt12To32 imm12)
        if emod addr 4 != 0 then .error (.misalignedLoad addr)
        else .ok (stepArchRv32i s i)
      | .load .lh _ rs1 imm12 | .load .lhu _ rs1 imm12 =>
        let addr := wrap32 (readReg s rs1 + signExt12To32 imm12)
        if emod addr 2 != 0 then .error (.misalignedLoad addr)
        else .ok (stepArchRv32i s i)
      | .store .sw rs1 _ imm12 =>
        let addr := wrap32 (readReg s rs1 + signExt12To32 imm12)
        if emod addr 4 != 0 then .error (.misalignedStore addr)
        else .ok (stepArchRv32i s i)
      | .store .sh rs1 _ imm12 =>
        let addr := wrap32 (readReg s rs1 + signExt12To32 imm12)
        if emod addr 2 != 0 then .error (.misalignedStore addr)
        else .ok (stepArchRv32i s i)
      | _ => .ok (stepArchRv32i s i)

/-! ### 4. MEM-Stage Store-to-Load Forwarding & Inductive `N`-Instruction Pipeline Refinement -/

/-- MEM-stage store-to-load forwarding latch (tracks a pending word store's address and value). -/
structure MemFwdLatch where
  valid : Bool
  addr  : Nat
  val   : Nat
  deriving Repr, DecidableEq

/-- Resolve a word load against the MEM-stage store-to-load forwarding latch (exact address hit
    bypasses memory read latency; otherwise reads architectural memory). -/
def resolveMemLoadWithForward (mem : Nat → Nat) (mf : MemFwdLatch) (addr : Nat) : Nat :=
  if mf.valid && (wrap32 mf.addr == wrap32 addr) then wrap32 mf.val
  else readMemWord mem addr

theorem resolveMemLoadWithForward_hit (mem : Nat → Nat) (a v : Nat) :
    resolveMemLoadWithForward mem { valid := true, addr := a, val := v } a = wrap32 v := by
  unfold resolveMemLoadWithForward
  dsimp only
  have h : (wrap32 a == wrap32 a) = true := by
    change decide (wrap32 a = wrap32 a) = true
    cases instDecidableEqNat (wrap32 a) (wrap32 a) with
    | isTrue _ => rfl
    | isFalse hne => exact absurd rfl hne
  rw [h]; rfl

theorem resolveMemLoadWithForward_miss (mem : Nat → Nat) (a1 a2 v : Nat)
    (hne : wrap32 a1 ≠ wrap32 a2) :
    resolveMemLoadWithForward mem { valid := true, addr := a1, val := v } a2 = readMemWord mem a2 := by
  unfold resolveMemLoadWithForward
  dsimp only
  have h : (wrap32 a1 == wrap32 a2) = false := by
    change decide (wrap32 a1 = wrap32 a2) = false
    cases instDecidableEqNat (wrap32 a1) (wrap32 a2) with
    | isFalse _ => rfl
    | isTrue heq => exact absurd heq hne
  rw [h]; rfl

/-- Multi-instruction architectural execution over an arbitrary list `prog : List Rv32iFullInst`. -/
def stepArchList : Rv32iState → List Rv32iFullInst → Rv32iState
  | s, [] => s
  | s, i :: rest => stepArchList (stepArchRv32i s i) rest

/-- Non-control, non-memory pure ALU/immediate instruction predicate (covers `uType`, `iArith`,
    `iShift`, and `rType`). -/
def isPureAluInst : Rv32iFullInst → Bool
  | .uType _ _ _     => true
  | .iArith _ _ _ _  => true
  | .iShift _ _ _ _  => true
  | .rType _ _ _ _   => true
  | _                => false

/-- Register-file-only multi-instruction execution over an arbitrary list of instructions. -/
def evalAluFwdRegs (regs : Nat → Nat) : List Rv32iFullInst → Nat → Nat
  | [], r => regs r
  | i :: rest, r =>
    let l := evalExForwardLatch regs { rd := none, val := 0 } { rd := none, val := 0 } 0 i
    let regs' := match l.rd with
      | some rd => writeRegFn regs rd l.val
      | none    => regs
    evalAluFwdRegs regs' rest r

/-- Commit the EX-stage forward latch directly into `regs` matches `stepArchRv32i`'s register file
    for every pure non-PC-relative ALU/immediate instruction. -/
def commitExLatch (regs : Nat → Nat) (inst : Rv32iFullInst) : Nat → Nat :=
  let l := evalExForwardLatch regs { rd := none, val := 0 } { rd := none, val := 0 } 0 inst
  match l.rd with
  | some rd => writeRegFn regs rd l.val
  | none    => regs

/-- Inductive `N`-instruction register-file & pipeline-drain simulation theorem:
    for ANY arbitrary-length program `prog : List Rv32iFullInst` (of any length `N`),
    iterating `commitExLatch` along the drained pipeline matches `stepArchList` register-for-register
    when every instruction is a pure `uType .lui` / `iArith` / `iShift` / `rType` instruction. -/
theorem runForwardPipeDrain_matches_stepArchList
    (s : Rv32iState) (prog : List Rv32iFullInst)
    (hpure : ∀ i ∈ prog, isPureAluInst i = true ∧ i ≠ .uType .auipc 0 0)
    (hno_auipc : ∀ i ∈ prog, ∀ rd imm, i ≠ .uType .auipc rd imm) :
    ∀ r : Nat, evalAluFwdRegs s.regs prog r = (stepArchList s prog).regs r := by
  induction prog generalizing s with
  | nil =>
    intro r; rfl
  | cons i rest ih =>
    intro r
    have hi_pure : isPureAluInst i = true := (hpure i (List.Mem.head _)).1
    have hi_no_auipc : ∀ rd imm, i ≠ .uType .auipc rd imm := hno_auipc i (List.Mem.head _)
    have hrest_pure : ∀ j ∈ rest, isPureAluInst j = true ∧ j ≠ .uType .auipc 0 0 :=
      fun j hj => hpure j (List.Mem.tail _ hj)
    have hrest_no_auipc : ∀ j ∈ rest, ∀ rd imm, j ≠ .uType .auipc rd imm :=
      fun j hj => hno_auipc j (List.Mem.tail _ hj)
    have hstep_eq :
        (match (evalExForwardLatch s.regs { rd := none, val := 0 } { rd := none, val := 0 } 0 i).rd with
         | some rd => writeRegFn s.regs rd (evalExForwardLatch s.regs { rd := none, val := 0 } { rd := none, val := 0 } 0 i).val
         | none    => s.regs) = (stepArchRv32i s i).regs := by
      cases i with
      | uType op rd imm20 =>
        cases op with
        | auipc => exact absurd rfl (hi_no_auipc rd imm20)
        | lui =>
          unfold evalExForwardLatch stepArchRv32i
          dsimp only
          cases hdec : instDecidableEqNat rd 0 with
          | isTrue h0 => subst h0; rfl
          | isFalse _ =>
            have hne : (rd == 0) = false := by change decide (rd = 0) = false; unfold decide; rw [hdec]
            rw [hne]; rfl
      | iArith op rd rs1 imm12 =>
        unfold evalExForwardLatch stepArchRv32i resolveForwardedOperand selectForwardSrc readReg
        dsimp only
        cases hdec : instDecidableEqNat rd 0 with
        | isTrue h0 => subst h0; rfl
        | isFalse _ =>
          have hne : (rd == 0) = false := by change decide (rd = 0) = false; unfold decide; rw [hdec]
          rw [hne]; cases (rs1 == 0) <;> rfl
      | iShift op rd rs1 shamt =>
        unfold evalExForwardLatch stepArchRv32i resolveForwardedOperand selectForwardSrc readReg
        dsimp only
        cases hdec : instDecidableEqNat rd 0 with
        | isTrue h0 => subst h0; rfl
        | isFalse _ =>
          have hne : (rd == 0) = false := by change decide (rd = 0) = false; unfold decide; rw [hdec]
          rw [hne]; cases (rs1 == 0) <;> rfl
      | rType op rd rs1 rs2 =>
        unfold evalExForwardLatch stepArchRv32i stepAluWithForward resolveForwardedOperand selectForwardSrc readReg
        dsimp only
        cases hdec : instDecidableEqNat rd 0 with
        | isTrue h0 => subst h0; rfl
        | isFalse _ =>
          have hne : (rd == 0) = false := by change decide (rd = 0) = false; unfold decide; rw [hdec]
          rw [hne]; cases (rs1 == 0) <;> cases (rs2 == 0) <;> rfl
      | jType _ _ => exact Bool.noConfusion hi_pure
      | jalr _ _ _ => exact Bool.noConfusion hi_pure
      | bType _ _ _ _ => exact Bool.noConfusion hi_pure
      | load _ _ _ _ => exact Bool.noConfusion hi_pure
      | store _ _ _ _ => exact Bool.noConfusion hi_pure
    unfold evalAluFwdRegs stepArchList
    dsimp only
    rw [hstep_eq]
    exact ih (stepArchRv32i s i) hrest_pure hrest_no_auipc r

end Track4HardwareSerialization

end VerifiedFoundry

/-! ### Shared Canonical Lemmas (Zero-Duplication Kernel Promotion) -/
section SharedKernelDedup

theorem shared_736_biomed_wrap32_eq_of_lt {x : Nat} (hx : x < VerifiedFoundry.POW2_32) :
    VerifiedFoundry.wrap32 x = x :=
  VerifiedFoundry.emod_eq_of_lt x VerifiedFoundry.POW2_32 hx

end SharedKernelDedup

end AxiomaticCircuits
