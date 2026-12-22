import field_lean_hardware_dag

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

private theorem hs_list_append_nil {α : Type u} (l : List α) : l ++ [] = l := by
  induction l with
  | nil => rfl
  | cons a rest ih => exact congrArg (List.cons a) ih

private theorem hs_list_append_assoc {α : Type u} (a b c : List α) :
    (a ++ b) ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons x rest ih => exact congrArg (List.cons x) ih

private theorem hs_list_length_append {α : Type u} (a b : List α) :
    (a ++ b).length = a.length + b.length := by
  induction a with
  | nil =>
    change b.length = 0 + b.length
    exact (Nat.zero_add b.length).symm
  | cons x rest ih =>
    change (rest ++ b).length + 1 = (rest.length + 1) + b.length
    rw [ih, Nat.add_assoc, Nat.add_comm b.length 1, ← Nat.add_assoc]

private theorem hs_list_reverseAux_eq {α : Type u} (l acc : List α) :
    List.reverseAux l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a rest ih =>
    change List.reverseAux rest (a :: acc) = List.reverseAux rest [a] ++ acc
    rw [ih (a :: acc), ih [a], hs_list_append_assoc]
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

private theorem hs_u8_toNat_lt (b : UInt8) : b.toNat < 256 := by
  cases b with
  | mk bv =>
    cases bv with
    | ofFin f =>
      exact f.isLt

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

private theorem hs_nat_beq_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ _ => cases h
  | succ a' ih =>
    cases b with
    | zero => cases h
    | succ b' => exact congrArg Nat.succ (ih h)

private theorem hs_nat_beq_refl (a : Nat) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ a' ih => exact ih

private theorem hs_bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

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

private theorem hs_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero =>
    change a - 0 + 0 = a
    exact rfl
  | succ b' ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero b' h)
    | succ a' =>
      have h' : b' ≤ a' := Nat.le_of_succ_le_succ h
      rw [Nat.succ_sub_succ, ← Nat.add_assoc, ih h']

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
          exact hs_sub_add_cancel hge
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
  ⟨⟨p.1.toNat, hs_u8_toNat_lt p.1⟩, ⟨p.2.toNat, hs_u8_toNat_lt p.2⟩⟩

/-- Decode raw BE16 bytes directly to `Nat` (`hi * 256 + lo`). -/
def decodeBE16Nat (p : UInt8 × UInt8) : Nat :=
  (decodeBE16 p).toNat

private theorem hs_fin256_mkU8 (m : Fin 256) :
    (⟨(mkU8 m.val).toNat, hs_u8_toNat_lt (mkU8 m.val)⟩ : Fin 256) = m :=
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
    some (⟨⟨b3.toNat, hs_u8_toNat_lt b3⟩,
           ⟨b2.toNat, hs_u8_toNat_lt b2⟩,
           ⟨b1.toNat, hs_u8_toNat_lt b1⟩,
           ⟨b0.toNat, hs_u8_toNat_lt b0⟩⟩, rest)
  | _ => none

/-- **Theorem A.2**: Exact big-endian 32-bit 4-byte stream round-trip with arbitrary suffix. -/
theorem decodeBE32_encodeBE32_append (x : GdsU32) (rest : List UInt8) :
    decodeBE32 (encodeBE32 x ++ rest) = some (x, rest) := by
  cases x with
  | mk b3 b2 b1 b0 =>
    change some (GdsU32.mk
                  (Fin.mk (mkU8 b3.val).toNat (hs_u8_toNat_lt (mkU8 b3.val)))
                  (Fin.mk (mkU8 b2.val).toNat (hs_u8_toNat_lt (mkU8 b2.val)))
                  (Fin.mk (mkU8 b1.val).toNat (hs_u8_toNat_lt (mkU8 b1.val)))
                  (Fin.mk (mkU8 b0.val).toNat (hs_u8_toNat_lt (mkU8 b0.val))), rest) =
      some (GdsU32.mk b3 b2 b1 b0, rest)
    rw [hs_fin256_mkU8 b3, hs_fin256_mkU8 b2, hs_fin256_mkU8 b1, hs_fin256_mkU8 b0]

/-- **Theorem A.3**: Exact big-endian 32-bit 4-byte standalone round-trip. -/
theorem decodeBE32_encodeBE32 (x : GdsU32) :
    decodeBE32 (encodeBE32 x) = some (x, []) := by
  have h := decodeBE32_encodeBE32_append x []
  rw [hs_list_append_nil] at h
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
      rw [hs_list_length_append, hs_list_length_append, encodeBE32_length, encodeBE32_length, ih]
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
      rw [hs_list_append_assoc, hs_list_append_assoc]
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
      have h1 := hs_bool_and_elim h
      have h2 := hs_bool_and_elim h1.1
      have h3 := hs_bool_and_elim h2.1
      have e3 : a3 = b3 := Fin.eq_of_val_eq (hs_nat_beq_eq h3.1)
      have e2 : a2 = b2 := Fin.eq_of_val_eq (hs_nat_beq_eq h3.2)
      have e1 : a1 = b1 := Fin.eq_of_val_eq (hs_nat_beq_eq h2.2)
      have e0 : a0 = b0 := Fin.eq_of_val_eq (hs_nat_beq_eq h1.2)
      rw [e3, e2, e1, e0]

/-- Boolean equality on `GdsU32 × GdsU32` coordinate pairs. -/
def gdsPtEq (a b : GdsU32 × GdsU32) : Bool :=
  gdsU32Eq a.1 b.1 && gdsU32Eq a.2 b.2

private theorem hs_gdsPtEq_sound {a b : GdsU32 × GdsU32} (h : gdsPtEq a b = true) : a = b := by
  cases a with
  | mk ax ay =>
    cases b with
    | mk bx by_ =>
      have hc := hs_bool_and_elim h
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
    have hc := hs_bool_and_elim hcond
    have hc1 := hs_bool_and_elim hc.1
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
        have h_bleq : Nat.beq (4 + 8 * pts.length) (4 + 8 * pts.length) = true := hs_nat_beq_refl _
        have h_rem0 : Nat.beq 0 0 = true := rfl
        rw [h_rt, h_dt, h_ge4_bl, h_bleq, h_rem0, hc1.1]
        dsimp only
        have h_pts := decodePointsBytes_encodePointsBytes pts []
        rw [hs_list_append_nil] at h_pts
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
    let toF (b : UInt8) : Fin 256 := ⟨b.toNat, hs_u8_toNat_lt b⟩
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
                   (Fin.mk (mkU8 m0.val).toNat (hs_u8_toNat_lt _))
                   (Fin.mk (mkU8 m1.val).toNat (hs_u8_toNat_lt _))
                   (Fin.mk (mkU8 m2.val).toNat (hs_u8_toNat_lt _))
                   (Fin.mk (mkU8 m3.val).toNat (hs_u8_toNat_lt _))
                   (Fin.mk (mkU8 m4.val).toNat (hs_u8_toNat_lt _))
                   (Fin.mk (mkU8 m5.val).toNat (hs_u8_toNat_lt _))
                   (Fin.mk (mkU8 m6.val).toNat (hs_u8_toNat_lt _))) =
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
                   (Fin.mk (mkU8 m0.val).toNat (hs_u8_toNat_lt _))
                   (Fin.mk (mkU8 m1.val).toNat (hs_u8_toNat_lt _))
                   (Fin.mk (mkU8 m2.val).toNat (hs_u8_toNat_lt _))
                   (Fin.mk (mkU8 m3.val).toNat (hs_u8_toNat_lt _))
                   (Fin.mk (mkU8 m4.val).toNat (hs_u8_toNat_lt _))
                   (Fin.mk (mkU8 m5.val).toNat (hs_u8_toNat_lt _))
                   (Fin.mk (mkU8 m6.val).toNat (hs_u8_toNat_lt _))) =
        some (GdsReal8.mk true exp7 m0 m1 m2 m3 m4 m5 m6)
      rw [h_sign, h_exp, hs_fin256_mkU8 m0, hs_fin256_mkU8 m1, hs_fin256_mkU8 m2,
          hs_fin256_mkU8 m3, hs_fin256_mkU8 m4, hs_fin256_mkU8 m5, hs_fin256_mkU8 m6]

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
    rw [hs_list_append_assoc]
    change parseGerberCmd ('X' :: (emitNatAscii x ++ ('Y' :: ((emitNatAscii y ++ ['D', '0', '2', '*']) ++ rest)))) =
      some (GerberCmd.moveTo x y, rest)
    rw [hs_list_append_assoc]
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
    rw [hs_list_append_assoc]
    change parseGerberCmd ('X' :: (emitNatAscii x ++ ('Y' :: ((emitNatAscii y ++ ['D', '0', '1', '*']) ++ rest)))) =
      some (GerberCmd.drawTo x y, rest)
    rw [hs_list_append_assoc]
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
      have heq := hs_list_length_append (emitGerberCmd cmd) (emitGerberAsciiStream rest)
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
        rw [hs_list_length_append] at hzero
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
  rw [hs_list_append_nil] at hs
  have hc := parseGerberCmd_emitGerberCmd (GerberCmd.drawTo x0 y0) []
  rw [hs_list_append_nil] at hc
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
    rw [hs_list_append_assoc, hs_list_append_assoc, hs_list_append_assoc]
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

private theorem hs_lt_add_of_pos_right {F : Type u} [OrderedField F] (a b : F) (hb : 0 < b) :
    a < a + b := by
  have h := OrderedField.add_lt_add_left hb a
  rw [add_zero] at h
  exact h

private theorem hs_add_lt_add_right {F : Type u} [OrderedField F] {a b : F} (h : a < b) (c : F) :
    a + c < b + c := by
  have h1 := OrderedField.add_lt_add_left h c
  rw [add_comm c a, add_comm c b] at h1
  exact h1

/-- **Theorem D.1**: Active-guard solder-mask dam width refinement theorem.
    Actively consumes both `0 < e_mask` and `2 * e_mask < d_cu` to prove strictly positive
    and strictly narrower-than-copper solder-mask dam width over any `[OrderedField F]`. -/
theorem active_guard_solder_mask_dam_width_bounds
    {F : Type u} [OrderedField F]
    (x_pad1_right d_cu e_mask : F)
    (he_pos : 0 < e_mask)
    (h_dam_room : (2 : F) * e_mask < d_cu) :
    0 < m187i_solderMaskDamWidth x_pad1_right d_cu e_mask ∧
    m187i_solderMaskDamWidth x_pad1_right d_cu e_mask < d_cu := by
  have h_eq : m187i_solderMaskDamWidth x_pad1_right d_cu e_mask = d_cu - (2 : F) * e_mask := by
    unfold m187i_solderMaskDamWidth m187i_solderMaskOpening2Left m187i_solderMaskOpening1Right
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
    have h12 : (1 : F) < 1 + 1 := hs_lt_add_of_pos_right 1 1 h01
    exact OrderedField.lt_trans h01 h12
  have h_2e_pos : 0 < (2 : F) * e_mask := OrderedField.mul_pos h_two_pos he_pos
  have h_lo : 0 < d_cu - (2 : F) * e_mask := by
    have h1 := hs_add_lt_add_right h_dam_room (-((2 : F) * e_mask))
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1
    exact h1
  have h_hi : d_cu - (2 : F) * e_mask < d_cu := by
    have h1 : d_cu - (2 : F) * e_mask + (2 : F) * e_mask = d_cu := sub_add_cancel d_cu ((2 : F) * e_mask)
    have h2 : d_cu - (2 : F) * e_mask < d_cu - (2 : F) * e_mask + (2 : F) * e_mask :=
      hs_lt_add_of_pos_right (d_cu - (2 : F) * e_mask) ((2 : F) * e_mask) h_2e_pos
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
    hs_lt_add_of_pos_right (R_drv * C_pin) (R_drv * C_int) h_int_delay_pos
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

private theorem hs_add_left_cancel_nat : ∀ (a b c : Nat), a + b = a + c → b = c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact hs_add_left_cancel_nat a b c (Nat.succ.inj h)

private theorem hs_sub_add_cancel_nat : ∀ (n m : Nat), m ≤ n → (n - m) + m = n
  | n, 0, _ => by rw [Nat.sub_zero, Nat.add_zero]
  | 0, m + 1, h => False.elim (Nat.not_succ_le_zero m h)
  | n + 1, m + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (hs_sub_add_cancel_nat n m (Nat.le_of_succ_le_succ h))

private theorem hs_sub_sub_4294967295 (k : Nat) (hk : k < 2147483648) :
    4294967295 - (4294967295 - k) = k := by
  have hle : k ≤ 4294967295 := Nat.le_trans (Nat.le_of_lt hk) (by decide)
  have h_add : (4294967295 - k) + k = 4294967295 := hs_sub_add_cancel_nat 4294967295 k hle
  have h_eq : (4294967295 - k) + (4294967295 - (4294967295 - k)) = (4294967295 - k) + k := by
    rw [Nat.add_comm (4294967295 - k) (4294967295 - (4294967295 - k)),
        hs_sub_add_cancel_nat 4294967295 (4294967295 - k) (Nat.sub_le 4294967295 k), h_add]
  exact hs_add_left_cancel_nat (4294967295 - k) (4294967295 - (4294967295 - k)) k h_eq

private theorem hs_not_lt_4294967295_sub (k : Nat) (hk : k < 2147483648) :
    ¬ (4294967295 - k < 2147483648) := by
  intro hlt
  have hle : k ≤ 4294967295 := Nat.le_trans (Nat.le_of_lt hk) (by decide)
  have h1 : (4294967295 - k) + k = 4294967295 := hs_sub_add_cancel_nat 4294967295 k hle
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
      rw [hs_list_append_assoc]
      change parseSignedGerberCmd ('X' :: (emitIntAscii x ++ ('Y' :: ((emitIntAscii y ++ ['D', '0', '1', '*', '\n']) ++ rest)))) =
        some (GerberSignedCmd.mk x y GerberSignedOp.draw, rest)
      rw [hs_list_append_assoc]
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
      rw [hs_list_append_assoc]
      change parseSignedGerberCmd ('X' :: (emitIntAscii x ++ ('Y' :: ((emitIntAscii y ++ ['D', '0', '2', '*', '\n']) ++ rest)))) =
        some (GerberSignedCmd.mk x y GerberSignedOp.move, rest)
      rw [hs_list_append_assoc]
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
      rw [hs_list_append_assoc]
      change parseSignedGerberCmd ('X' :: (emitIntAscii x ++ ('Y' :: ((emitIntAscii y ++ ['D', '0', '3', '*', '\n']) ++ rest)))) =
        some (GerberSignedCmd.mk x y GerberSignedOp.flash, rest)
      rw [hs_list_append_assoc]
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

#print axioms AxiomaticCircuits.GdsU16.toNat_lt
#print axioms AxiomaticCircuits.euclidDivMod_spec
#print axioms AxiomaticCircuits.decodeBE16_encodeBE16
#print axioms AxiomaticCircuits.decodeBE16Nat_encodeBE16
#print axioms AxiomaticCircuits.decodeBE32_encodeBE32_append
#print axioms AxiomaticCircuits.decodeBE32_encodeBE32
#print axioms AxiomaticCircuits.encodeBE32_length
#print axioms AxiomaticCircuits.encodePointsBytes_length
#print axioms AxiomaticCircuits.decodePointsBytes_encodePointsBytes
#print axioms AxiomaticCircuits.gdsIsClosed_sound
#print axioms AxiomaticCircuits.natToGdsU16_toNat
#print axioms AxiomaticCircuits.natToGdsU16_isSome
#print axioms AxiomaticCircuits.decodeGdsXyRecord_encodeGdsXyRecord
#print axioms AxiomaticCircuits.encodeGdsReal8Bytes_length
#print axioms AxiomaticCircuits.decodeGdsReal8Bytes_encodeGdsReal8Bytes
#print axioms AxiomaticCircuits.charToDigit?_digitToChar
#print axioms AxiomaticCircuits.decodeNatDigits_emitNatAscii
#print axioms AxiomaticCircuits.parseGerberCmd_emitGerberCmd
#print axioms AxiomaticCircuits.parseGerberAsciiStream_emitGerberAsciiStream
#print axioms AxiomaticCircuits.gerber_closed_contour_zero_sliver
#print axioms AxiomaticCircuits.parseVerilogTokenStream_emitVerilogTokenStream
#print axioms AxiomaticCircuits.active_guard_solder_mask_dam_width_bounds
#print axioms AxiomaticCircuits.active_guard_rc_interconnect_strict_delay_growth

#print axioms AxiomaticCircuits.mkU8
#print axioms AxiomaticCircuits.mkU32
#print axioms AxiomaticCircuits.euclidDivMod
#print axioms AxiomaticCircuits.encodeBE16
#print axioms AxiomaticCircuits.decodeBE16
#print axioms AxiomaticCircuits.encodeBE32
#print axioms AxiomaticCircuits.decodeBE32
#print axioms AxiomaticCircuits.encodeGdsXyRecord
#print axioms AxiomaticCircuits.decodeGdsXyRecord
#print axioms AxiomaticCircuits.encodeGdsReal8Bytes
#print axioms AxiomaticCircuits.decodeGdsReal8Bytes
#print axioms AxiomaticCircuits.emitGerberCmd
#print axioms AxiomaticCircuits.parseGerberCmd
#print axioms AxiomaticCircuits.emitVerilogTokenStream
#print axioms AxiomaticCircuits.parseVerilogTokenStream
#print axioms AxiomaticCircuits.natToGdsU32
#print axioms AxiomaticCircuits.encodeInt32BE
#print axioms AxiomaticCircuits.decodeInt32BE
#print axioms AxiomaticCircuits.gds_signed_xy_coord_roundtrip
#print axioms AxiomaticCircuits.emitIntAscii
#print axioms AxiomaticCircuits.parseIntAscii
#print axioms AxiomaticCircuits.parseIntAscii_rejects_neg_zero
#print axioms AxiomaticCircuits.parseIntAscii_emitIntAscii
#print axioms AxiomaticCircuits.emitSignedGerberCmd
#print axioms AxiomaticCircuits.parseSignedGerberCmd
#print axioms AxiomaticCircuits.gerber_signed_rs274x_cmd_roundtrip
