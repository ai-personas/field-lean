/-!
================================================================================
MODULE M141: EMERGENT CONSTANT-RESISTANCE DUAL-REACTANCE ABSORPTIVE
REFLECTIONLESS NOTCH & ALL-FREQUENCY ZERO-S11 DIPLEXER DUALITY
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(2-tuple real phasor branch Ohm's law and local node KCL) over an arbitrary
`OrderedField F` (`Init`-only, zero external imports, zero custom `axiom`,
zero `sorry`, zero `Classical.choice`, zero `propext`, zero `Quot.sound`,
zero `simp`, zero `funext`, zero `instance : OfNat` declarations).
================================================================================
-/

section M141AbsorptiveReflectionlessNotchDiplexerModule

def m141_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ k => x * m141_powF x k

def m141_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m141_natF k + 1

-- Real 2-tuple sinusoidal steady-state phasor / complex impedance operations (zero Complex imports)
def m141_cAdd {F : Type u} [OrderedField F] (z1 z2 : F × F) : F × F :=
  (z1.1 + z2.1, z1.2 + z2.2)

def m141_cSub {F : Type u} [OrderedField F] (z1 z2 : F × F) : F × F :=
  (z1.1 - z2.1, z1.2 - z2.2)

def m141_cNeg {F : Type u} [OrderedField F] (z : F × F) : F × F :=
  (-z.1, -z.2)

def m141_cConj {F : Type u} [OrderedField F] (z : F × F) : F × F :=
  (z.1, -z.2)

def m141_cScale {F : Type u} [OrderedField F] (k : F) (z : F × F) : F × F :=
  (k * z.1, k * z.2)

def m141_cMul {F : Type u} [OrderedField F] (z1 z2 : F × F) : F × F :=
  (z1.1 * z2.1 - z1.2 * z2.2, z1.1 * z2.2 + z1.2 * z2.1)

def m141_normSq {F : Type u} [OrderedField F] (z : F × F) : F :=
  sq z.1 + sq z.2

def m141_cInv {F : Type u} [OrderedField F] (z : F × F) : F × F :=
  (z.1 / m141_normSq z, (-z.2) / m141_normSq z)

def m141_cDiv {F : Type u} [OrderedField F] (z1 z2 : F × F) : F × F :=
  m141_cMul z1 (m141_cInv z2)

def m141_cPow {F : Type u} [OrderedField F] (z : F × F) : Nat → F × F
  | 0 => (1, 0)
  | Nat.succ k => m141_cMul z (m141_cPow z k)

/-- Sinusoidal steady-state active branch power `Re(V · conj(I))` for RMS phasors `V, I`. -/
def m141_activePower {F : Type u} [OrderedField F] (V I : F × F) : F :=
  (m141_cMul V (m141_cConj I)).1

/-- 1-port reflection coefficient `S11 = (Z - R0) / (Z + R0)` against reference `R0`. -/
def m141_reflectionCoeff {F : Type u} [OrderedField F] (Z : F × F) (R0 : F) : F × F :=
  m141_cDiv (m141_cSub Z (R0, 0)) (m141_cAdd Z (R0, 0))

-- Zobel-Boucherot constant-resistance LP+HP diplexer primitives
def m141_diplexerZLP {F : Type u} [OrderedField F] (R0 u : F) : F × F :=
  (R0, R0 * u)

def m141_diplexerZHP {F : Type u} [OrderedField F] (R0 u : F) : F × F :=
  (R0, -(R0 / u))

def m141_diplexerYIn {F : Type u} [OrderedField F] (R0 u : F) : F × F :=
  m141_cAdd (m141_cInv (m141_diplexerZLP R0 u)) (m141_cInv (m141_diplexerZHP R0 u))

def m141_diplexerZIn {F : Type u} [OrderedField F] (R0 u : F) : F × F :=
  m141_cInv (m141_diplexerYIn R0 u)

def m141_diplexerS11 {F : Type u} [OrderedField F] (R0 u : F) : F × F :=
  m141_reflectionCoeff (m141_diplexerZIn R0 u) R0

def m141_diplexerPLP_norm {F : Type u} [OrderedField F] (u : F) : F :=
  1 / (1 + sq u)

def m141_diplexerPHP_norm {F : Type u} [OrderedField F] (u : F) : F :=
  sq u / (1 + sq u)

-- Conventional lossless shunt series-LC notch trap primitives
def m141_shuntTrapS11 {F : Type u} [OrderedField F] (R0 Xs : F) : F × F :=
  m141_cDiv (-R0, 0) (R0, 2 * Xs)

def m141_shuntTrapS21 {F : Type u} [OrderedField F] (R0 Xs : F) : F × F :=
  m141_cDiv (0, 2 * Xs) (R0, 2 * Xs)

-- Symmetric 3-node, 6-branch Bridged-T dual-resonator absorptive notch network
structure m141_BridgedTState (F : Type u) where
  V1  : F × F
  V2  : F × F
  V3  : F × F
  I1  : F × F
  I13 : F × F
  I32 : F × F
  Ia  : F × F
  Ib  : F × F
  IL  : F × F

/-- Raw physical branch Ohm's law and interior 3-node KCL of a symmetric Bridged-T network
    driven at Port 1 by Thevenin source `(Vs, R0)` and terminated at Port 2 in matched `R0`,
    with shunt series-resonator impedance `Z_b = (0, R0 * xb)` and bridge parallel-resonator
    admittance `Y_a = (0, ba / R0)`. -/
structure m141_IsBridgedTSolution {F : Type u} [OrderedField F]
    (R0 xb ba : F) (Vs : F × F) (s : m141_BridgedTState F) : Prop where
  source_ohm : m141_cSub Vs s.V1 = m141_cScale R0 s.I1
  arm13_ohm  : m141_cSub s.V1 s.V3 = m141_cScale R0 s.I13
  arm32_ohm  : m141_cSub s.V3 s.V2 = m141_cScale R0 s.I32
  bridge_ohm : s.Ia = m141_cMul (0, ba / R0) (m141_cSub s.V1 s.V2)
  shunt_ohm  : s.V3 = m141_cMul (0, R0 * xb) s.Ib
  load_ohm   : s.V2 = m141_cScale R0 s.IL
  kcl_node1  : s.I1 = m141_cAdd s.I13 s.Ia
  kcl_node2  : m141_cAdd s.I32 s.Ia = s.IL
  kcl_node3  : s.I13 = m141_cAdd s.I32 s.Ib

/-- Reverse Port-2-driven raw KCL + Ohm's law (Port 2 driven by `(Vs, R0)`, Port 1 terminated in `R0`). -/
structure m141_IsBridgedTReverseSolution {F : Type u} [OrderedField F]
    (R0 xb ba : F) (Vs : F × F) (s : m141_BridgedTState F) : Prop where
  load1_ohm   : s.V1 = m141_cScale R0 s.I1
  arm13_ohm   : m141_cSub s.V1 s.V3 = m141_cScale R0 s.I13
  arm32_ohm   : m141_cSub s.V3 s.V2 = m141_cScale R0 s.I32
  bridge_ohm  : s.Ia = m141_cMul (0, ba / R0) (m141_cSub s.V1 s.V2)
  shunt_ohm   : s.V3 = m141_cMul (0, R0 * xb) s.Ib
  source2_ohm : m141_cSub Vs s.V2 = m141_cScale R0 s.IL
  kcl_node1   : m141_cAdd s.I1 s.I13 = m141_cNeg s.Ia
  kcl_node2   : s.IL = m141_cNeg (m141_cAdd s.I32 s.Ia)
  kcl_node3   : s.I13 = m141_cAdd s.I32 s.Ib

def m141_bridgedTDenom {F : Type u} [OrderedField F] (xb ba : F) : F × F :=
  m141_cMul (1, xb) (1, ba)

def m141_bridgedTS11Gen {F : Type u} [OrderedField F] (xb ba : F) : F × F :=
  m141_cDiv (0, (xb - ba) / 2) (m141_bridgedTDenom xb ba)

def m141_bridgedTS21Gen {F : Type u} [OrderedField F] (xb ba : F) : F × F :=
  m141_cDiv (-(xb * ba), (xb + ba) / 2) (m141_bridgedTDenom xb ba)

def m141_absorptiveNotchS21 {F : Type u} [OrderedField F] (x : F) : F × F :=
  m141_cDiv (0, x) (1, x)

def m141_absorptiveDumpNorm {F : Type u} [OrderedField F] (x : F) : F :=
  1 / (1 + sq x)

/-- Constructive 3-node Bridged-T solver valid across all `xb, ba : F` (zero singularity at `xb = ba = 0`). -/
def m141_solveBridgedT {F : Type u} [OrderedField F]
    (R0 xb ba : F) (Vs : F × F) : m141_BridgedTState F :=
  let hVs := m141_cScale (1 / 2) Vs
  let v3  := m141_cMul (m141_cDiv (0, xb) (1, xb)) hVs
  let vSum := m141_cAdd hVs v3
  let vDiff := m141_cDiv hVs (1, ba)
  let v1 := m141_cScale (1 / 2) (m141_cAdd vSum vDiff)
  let v2 := m141_cScale (1 / 2) (m141_cSub vSum vDiff)
  { V1  := v1
    V2  := v2
    V3  := v3
    I1  := m141_cScale (1 / R0) (m141_cSub Vs v1)
    I13 := m141_cScale (1 / R0) (m141_cSub v1 v3)
    I32 := m141_cScale (1 / R0) (m141_cSub v3 v2)
    Ia  := m141_cMul (0, ba / R0) (m141_cSub v1 v2)
    Ib  := m141_cScale (1 / R0) (m141_cDiv hVs (1, xb))
    IL  := m141_cScale (1 / R0) v2 }

def m141_swapPortsBridgedT {F : Type u} [OrderedField F]
    (s : m141_BridgedTState F) : m141_BridgedTState F :=
  { V1  := s.V2
    V2  := s.V1
    V3  := s.V3
    I1  := s.IL
    I13 := m141_cNeg s.I32
    I32 := m141_cNeg s.I13
    Ia  := m141_cNeg s.Ia
    Ib  := s.Ib
    IL  := s.I1 }

/-- Raw two-port cell interior KCL + Ohm's law for multi-stage port-to-port chaining. -/
structure m141_IsBridgedTCellPort {F : Type u} [OrderedField F]
    (R0 x : F) (s : m141_BridgedTState F) : Prop where
  arm13_ohm  : m141_cSub s.V1 s.V3 = m141_cScale R0 s.I13
  arm32_ohm  : m141_cSub s.V3 s.V2 = m141_cScale R0 s.I32
  bridge_ohm : s.Ia = m141_cMul (0, x / R0) (m141_cSub s.V1 s.V2)
  shunt_ohm  : s.V3 = m141_cMul (0, R0 * x) s.Ib
  kcl_node1  : s.I1 = m141_cAdd s.I13 s.Ia
  kcl_node2  : m141_cAdd s.I32 s.Ia = s.IL
  kcl_node3  : s.I13 = m141_cAdd s.I32 s.Ib

def m141_IsCascadedNotchChain {F : Type u} [OrderedField F]
    (R0 x : F) : (N : Nat) → (Nat → m141_BridgedTState F) → (F × F) → (F × F) → Prop
  | 0, _, V0, I0 => V0 = m141_cScale R0 I0
  | Nat.succ k, stages, V0, I0 =>
      m141_IsBridgedTCellPort R0 x (stages k) ∧
      (stages k).V1 = V0 ∧
      (stages k).I1 = I0 ∧
      m141_IsCascadedNotchChain R0 x k stages (stages k).V2 (stages k).IL

def m141_cascadeOutV {F : Type u} [OrderedField F]
    : (N : Nat) → (Nat → m141_BridgedTState F) → (F × F) → (F × F)
  | 0, _, V0 => V0
  | Nat.succ k, stages, _ => m141_cascadeOutV k stages (stages k).V2

-- ============================================================================
-- PRIVATE PURE-RW ALGEBRAIC HELPERS OVER `OrderedField F` (ZERO AXIOMS)
-- ============================================================================

private theorem m141_pair_ext {α β : Type u} {p q : α × β}
    (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := by
  cases p with
  | mk p1 p2 =>
    cases q with
    | mk q1 q2 =>
      dsimp only at h1 h2
      rw [h1, h2]

private theorem m141_zero_sub {F : Type u} [OrderedField F] (a : F) :
    (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem m141_two_mul {F : Type u} [OrderedField F] (a : F) :
    (2 : F) * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem m141_mul_two {F : Type u} [OrderedField F] (a : F) :
    a * (2 : F) = a + a := by
  rw [mul_comm, m141_two_mul]

private theorem m141_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m141_natF (a + b) : F) = m141_natF a + m141_natF b
  | 0 => by
      have h0 : (m141_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m141_natF (a + Nat.succ b) : F) = m141_natF (a + b) + 1 := rfl
      have hsb : (m141_natF (Nat.succ b) : F) = m141_natF b + 1 := rfl
      rw [hs, hsb, m141_natF_add a b, add_assoc]

private theorem m141_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m141_natF (a * b) : F) = m141_natF a * m141_natF b
  | 0 => by
      have h0 : (m141_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m141_natF (a * Nat.succ b) : F) = m141_natF (a * b + a) := rfl
      have hsb : (m141_natF (Nat.succ b) : F) = m141_natF b + 1 := rfl
      rw [hm, m141_natF_add (a * b) a, m141_natF_mul a b, hsb, mul_add, mul_one]

private theorem m141_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m141_natF (Nat.succ k)
  | 0 => by
      have h1 : (m141_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m141_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m141_one_add_sq_pos {F : Type u} [OrderedField F] (x : F) :
    (0 : F) < 1 + sq x :=
  add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg x)

private theorem m141_one_add_sq_ne_zero {F : Type u} [OrderedField F] (x : F) :
    1 + sq x ≠ 0 :=
  ne_of_gt (m141_one_add_sq_pos x)

private theorem m141_normSq_one_x_eq {F : Type u} [OrderedField F] (x : F) :
    m141_normSq (1, x) = 1 + sq x := by
  dsimp only [m141_normSq, sq]
  rw [mul_one]

private theorem m141_normSq_one_x_ne_zero {F : Type u} [OrderedField F] (x : F) :
    m141_normSq (1, x) ≠ 0 := by
  rw [m141_normSq_one_x_eq]
  exact m141_one_add_sq_ne_zero x

private theorem m141_add_div_same {F : Type u} [OrderedField F] {d : F} (a b : F) :
    a / d + b / d = (a + b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]

private theorem m141_sub_div_same {F : Type u} [OrderedField F] {d : F} (a b : F) :
    a / d - b / d = (a - b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]

private theorem m141_neg_div {F : Type u} [OrderedField F] (a d : F) :
    (-a) / d = -(a / d) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

private theorem m141_zero_div {F : Type u} [OrderedField F] (d : F) :
    (0 : F) / d = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m141_div_self {F : Type u} [OrderedField F] {d : F} (hd : d ≠ 0) :
    d / d = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel hd]

private theorem m141_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m141_div_mul_assoc {F : Type u} [OrderedField F] (a b c : F) :
    (a / b) * c = (a * c) / b := by
  rw [mul_comm (a / b) c, m141_mul_div_assoc, mul_comm c a]

private theorem m141_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m141_div_div_eq_div_mul {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hc)).mpr
  calc
    (b * c) * ((a / b) / c)
      = b * (c * ((a / b) / c)) := by rw [mul_assoc]
    _ = b * (a / b) := by rw [mul_div_cancel_left (a / b) hc]
    _ = a := mul_div_cancel_left a hb

private theorem m141_mul_div_mul_left {F : Type u} [OrderedField F]
    {c b : F} (a : F) (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by
  apply (eq_div_iff_mul_eq hb).mpr
  apply eq_of_mul_right_cancel hc
  calc
    (b * ((c * a) / (c * b))) * c
      = (c * b) * ((c * a) / (c * b)) := by
          rw [mul_comm _ c, ← mul_assoc c b _]
    _ = c * a := mul_div_cancel_left (c * a) (mul_ne_zero hc hb)
    _ = a * c := mul_comm c a

private theorem m141_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m141_div_mul_div a a hb hb

private theorem m141_sq_mul {F : Type u} [OrderedField F] (a b : F) :
    sq (a * b) = sq a * sq b := by
  dsimp only [sq]
  exact mul_mul_mul_comm a b a b

private theorem m141_sq_neg {F : Type u} [OrderedField F] (a : F) :
    sq (-a) = sq a := by
  dsimp only [sq]
  exact neg_mul_neg a a

private theorem m141_sq_zero {F : Type u} [OrderedField F] :
    sq (0 : F) = 0 := by
  dsimp only [sq]
  exact mul_zero 0

private theorem m141_sq_one {F : Type u} [OrderedField F] :
    sq (1 : F) = 1 := by
  dsimp only [sq]
  exact mul_one 1

private theorem m141_sq_two {F : Type u} [OrderedField F] :
    sq (2 : F) = 4 := by
  dsimp only [sq]
  show ((1 : F) + 1) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [add_mul, one_mul]

private theorem m141_mul_le_mul_of_nonneg_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  apply hyst_sub_nonneg_iff.mp
  rw [← sub_mul]
  exact mul_nonneg (hyst_sub_nonneg_iff.mpr hab) hc

-- Phasor 2-tuple ring & Brahmagupta-Fibonacci identities
private theorem m141_cAdd_assoc {F : Type u} [OrderedField F] (a b c : F × F) :
    m141_cAdd (m141_cAdd a b) c = m141_cAdd a (m141_cAdd b c) := by
  apply m141_pair_ext
  · exact add_assoc a.1 b.1 c.1
  · exact add_assoc a.2 b.2 c.2

private theorem m141_cSub_self {F : Type u} [OrderedField F] (a : F × F) :
    m141_cSub a a = (0, 0) := by
  apply m141_pair_ext
  · exact sub_self a.1
  · exact sub_self a.2

private theorem m141_cSub_eq_zero_iff {F : Type u} [OrderedField F] {a b : F × F} :
    m141_cSub a b = (0, 0) ↔ a = b := by
  constructor
  · intro h
    have h1 : a.1 - b.1 = 0 := congrArg Prod.fst h
    have h2 : a.2 - b.2 = 0 := congrArg Prod.snd h
    exact m141_pair_ext (sub_eq_zero_iff.mp h1) (sub_eq_zero_iff.mp h2)
  · intro h
    rw [h]
    exact m141_cSub_self b

private theorem m141_cMul_comm {F : Type u} [OrderedField F] (a b : F × F) :
    m141_cMul a b = m141_cMul b a := by
  apply m141_pair_ext
  · dsimp only [m141_cMul]
    rw [mul_comm a.1 b.1, mul_comm a.2 b.2]
  · dsimp only [m141_cMul]
    rw [mul_comm a.1 b.2, mul_comm a.2 b.1, add_comm]

private theorem m141_cMul_one {F : Type u} [OrderedField F] (a : F × F) :
    m141_cMul a (1, 0) = a := by
  apply m141_pair_ext
  · dsimp only [m141_cMul]
    rw [mul_one, mul_zero, sub_zero]
  · dsimp only [m141_cMul]
    rw [mul_zero, mul_one, zero_add]

private theorem m141_one_cMul {F : Type u} [OrderedField F] (a : F × F) :
    m141_cMul (1, 0) a = a := by
  rw [m141_cMul_comm, m141_cMul_one]

private theorem m141_zero_cMul {F : Type u} [OrderedField F] (a : F × F) :
    m141_cMul (0, 0) a = (0, 0) := by
  apply m141_pair_ext
  · dsimp only [m141_cMul]
    rw [zero_mul, zero_mul, sub_zero]
  · dsimp only [m141_cMul]
    rw [zero_mul, zero_mul, add_zero]

private theorem m141_cMul_zero {F : Type u} [OrderedField F] (a : F × F) :
    m141_cMul a (0, 0) = (0, 0) := by
  rw [m141_cMul_comm, m141_zero_cMul]

private theorem m141_cScale_eq_cMul {F : Type u} [OrderedField F] (k : F) (z : F × F) :
    m141_cScale k z = m141_cMul (k, 0) z := by
  apply m141_pair_ext
  · dsimp only [m141_cScale, m141_cMul]
    rw [zero_mul, sub_zero]
  · dsimp only [m141_cScale, m141_cMul]
    rw [zero_mul, add_zero]

private theorem m141_cScale_cScale {F : Type u} [OrderedField F] (a b : F) (z : F × F) :
    m141_cScale a (m141_cScale b z) = m141_cScale (a * b) z := by
  apply m141_pair_ext
  · dsimp only [m141_cScale]
    rw [mul_assoc]
  · dsimp only [m141_cScale]
    rw [mul_assoc]

private theorem m141_cScale_one {F : Type u} [OrderedField F] (z : F × F) :
    m141_cScale 1 z = z := by
  apply m141_pair_ext
  · dsimp only [m141_cScale]
    exact one_mul z.1
  · dsimp only [m141_cScale]
    exact one_mul z.2

private theorem m141_cScale_zero_vec {F : Type u} [OrderedField F] (k : F) :
    m141_cScale k (0, 0) = (0, 0) := by
  apply m141_pair_ext
  · exact mul_zero k
  · exact mul_zero k

private theorem m141_cScale_add {F : Type u} [OrderedField F] (k : F) (a b : F × F) :
    m141_cScale k (m141_cAdd a b) = m141_cAdd (m141_cScale k a) (m141_cScale k b) := by
  apply m141_pair_ext
  · dsimp only [m141_cScale, m141_cAdd]
    exact mul_add k a.1 b.1
  · dsimp only [m141_cScale, m141_cAdd]
    exact mul_add k a.2 b.2

private theorem m141_cScale_sub {F : Type u} [OrderedField F] (k : F) (a b : F × F) :
    m141_cScale k (m141_cSub a b) = m141_cSub (m141_cScale k a) (m141_cScale k b) := by
  apply m141_pair_ext
  · dsimp only [m141_cScale, m141_cSub]
    exact mul_sub k a.1 b.1
  · dsimp only [m141_cScale, m141_cSub]
    exact mul_sub k a.2 b.2

private theorem m141_cScale_cMul_right {F : Type u} [OrderedField F] (k : F) (a b : F × F) :
    m141_cMul a (m141_cScale k b) = m141_cScale k (m141_cMul a b) := by
  apply m141_pair_ext
  · dsimp only [m141_cMul, m141_cScale]
    rw [mul_sub]
    have h1 : a.1 * (k * b.1) = k * (a.1 * b.1) := by
      rw [← mul_assoc a.1 k b.1, mul_comm a.1 k, mul_assoc]
    have h2 : a.2 * (k * b.2) = k * (a.2 * b.2) := by
      rw [← mul_assoc a.2 k b.2, mul_comm a.2 k, mul_assoc]
    rw [h1, h2]
  · dsimp only [m141_cMul, m141_cScale]
    rw [mul_add]
    have h1 : a.1 * (k * b.2) = k * (a.1 * b.2) := by
      rw [← mul_assoc a.1 k b.2, mul_comm a.1 k, mul_assoc]
    have h2 : a.2 * (k * b.1) = k * (a.2 * b.1) := by
      rw [← mul_assoc a.2 k b.1, mul_comm a.2 k, mul_assoc]
    rw [h1, h2]

private theorem m141_cScale_cMul_left {F : Type u} [OrderedField F] (k : F) (a b : F × F) :
    m141_cMul (m141_cScale k a) b = m141_cScale k (m141_cMul a b) := by
  rw [m141_cMul_comm (m141_cScale k a) b, m141_cScale_cMul_right, m141_cMul_comm b a]

private theorem m141_cMul_add {F : Type u} [OrderedField F] (a b c : F × F) :
    m141_cMul a (m141_cAdd b c) = m141_cAdd (m141_cMul a b) (m141_cMul a c) := by
  apply m141_pair_ext
  · dsimp only [m141_cMul, m141_cAdd]
    rw [mul_add, mul_add, sub_add_sub_comm]
  · dsimp only [m141_cMul, m141_cAdd]
    rw [mul_add, mul_add, add_add_add_comm]

private theorem m141_add_cMul {F : Type u} [OrderedField F] (a b c : F × F) :
    m141_cMul (m141_cAdd a b) c = m141_cAdd (m141_cMul a c) (m141_cMul b c) := by
  rw [m141_cMul_comm, m141_cMul_add, m141_cMul_comm c a, m141_cMul_comm c b]

private theorem m141_cMul_sub {F : Type u} [OrderedField F] (a b c : F × F) :
    m141_cMul a (m141_cSub b c) = m141_cSub (m141_cMul a b) (m141_cMul a c) := by
  apply m141_pair_ext
  · dsimp only [m141_cMul, m141_cSub]
    rw [mul_sub, mul_sub]
    rw [sub_eq_add_neg (a.1 * b.1 - a.2 * b.2) (a.1 * c.1 - a.2 * c.2)]
    rw [sub_eq_add_neg (a.1 * b.1) (a.2 * b.2), sub_eq_add_neg (a.1 * c.1) (a.2 * c.2)]
    rw [neg_add, neg_neg, add_add_add_comm]
    rw [← sub_eq_add_neg (a.1 * b.1) (a.1 * c.1)]
    rw [add_comm (-(a.2 * b.2)) (a.2 * c.2), ← sub_eq_add_neg (a.2 * c.2) (a.2 * b.2)]
    rw [← neg_sub (a.2 * b.2) (a.2 * c.2), ← sub_eq_add_neg]
  · dsimp only [m141_cMul, m141_cSub]
    rw [mul_sub, mul_sub, sub_add_sub_comm]

private theorem m141_sub_cMul {F : Type u} [OrderedField F] (a b c : F × F) :
    m141_cMul (m141_cSub a b) c = m141_cSub (m141_cMul a c) (m141_cMul b c) := by
  rw [m141_cMul_comm, m141_cMul_sub, m141_cMul_comm c a, m141_cMul_comm c b]

private theorem m141_cMul_assoc {F : Type u} [OrderedField F] (a b c : F × F) :
    m141_cMul (m141_cMul a b) c = m141_cMul a (m141_cMul b c) := by
  apply m141_pair_ext
  · dsimp only [m141_cMul]
    rw [sub_mul, add_mul, mul_sub, mul_add]
    rw [mul_assoc a.1 b.1 c.1, mul_assoc a.2 b.2 c.1, mul_assoc a.1 b.2 c.2, mul_assoc a.2 b.1 c.2]
    rw [sub_eq_add_neg (a.1 * (b.1 * c.1) - a.2 * (b.2 * c.1)) _]
    rw [sub_eq_add_neg (a.1 * (b.1 * c.1)) (a.2 * (b.2 * c.1))]
    rw [neg_add, add_add_add_comm]
    rw [← sub_eq_add_neg (a.1 * (b.1 * c.1)) (a.1 * (b.2 * c.2))]
    rw [add_comm (-(a.2 * (b.2 * c.1))) (-(a.2 * (b.1 * c.2))), ← neg_add, ← sub_eq_add_neg]
  · dsimp only [m141_cMul]
    rw [sub_mul, add_mul, mul_add, mul_sub]
    rw [mul_assoc a.1 b.1 c.2, mul_assoc a.2 b.2 c.2, mul_assoc a.1 b.2 c.1, mul_assoc a.2 b.1 c.1]
    rw [sub_eq_add_neg (a.1 * (b.1 * c.2)) (a.2 * (b.2 * c.2))]
    rw [sub_eq_add_neg (a.2 * (b.1 * c.1)) (a.2 * (b.2 * c.2))]
    rw [add_add_add_comm (a.1 * (b.1 * c.2)) (-(a.2 * (b.2 * c.2))) (a.1 * (b.2 * c.1)) (a.2 * (b.1 * c.1))]
    rw [add_comm (-(a.2 * (b.2 * c.2))) (a.2 * (b.1 * c.1))]

/-- Exact Brahmagupta-Fibonacci two-square multiplicativity over any `OrderedField F`. -/
private theorem m141_normSq_cMul {F : Type u} [OrderedField F] (z1 z2 : F × F) :
    m141_normSq (m141_cMul z1 z2) = m141_normSq z1 * m141_normSq z2 := by
  dsimp only [m141_normSq, m141_cMul, sq]
  have h1 : (z1.1 * z2.1 - z1.2 * z2.2) * (z1.1 * z2.1 - z1.2 * z2.2) =
      ((z1.1 * z1.1) * (z2.1 * z2.1) + (z1.2 * z1.2) * (z2.2 * z2.2)) -
        ((z1.1 * z1.2) * (z2.1 * z2.2) + (z1.1 * z1.2) * (z2.1 * z2.2)) := by
    rw [sub_mul, mul_sub, mul_sub]
    have p11 : (z1.1 * z2.1) * (z1.1 * z2.1) = (z1.1 * z1.1) * (z2.1 * z2.1) := by
      rw [mul_mul_mul_comm]
    have p22 : (z1.2 * z2.2) * (z1.2 * z2.2) = (z1.2 * z1.2) * (z2.2 * z2.2) := by
      rw [mul_mul_mul_comm]
    have p12 : (z1.1 * z2.1) * (z1.2 * z2.2) = (z1.1 * z1.2) * (z2.1 * z2.2) := by
      rw [mul_mul_mul_comm]
    have p21 : (z1.2 * z2.2) * (z1.1 * z2.1) = (z1.1 * z1.2) * (z2.1 * z2.2) := by
      rw [mul_mul_mul_comm, mul_comm z1.2 z1.1, mul_comm z2.2 z2.1]
    rw [p11, p22, p12, p21]
    rw [sub_eq_add_neg (_ - _) _, sub_eq_add_neg ((z1.1 * z1.1) * _) _, sub_eq_add_neg ((z1.1 * z1.2) * _) _]
    rw [neg_add, neg_neg]
    rw [add_assoc ((z1.1 * z1.1) * (z2.1 * z2.1)) (-((z1.1 * z1.2) * (z2.1 * z2.2))) _]
    rw [← add_assoc (-((z1.1 * z1.2) * (z2.1 * z2.2))) (-((z1.1 * z1.2) * (z2.1 * z2.2))) _]
    rw [add_comm (-((z1.1 * z1.2) * (z2.1 * z2.2)) + -((z1.1 * z1.2) * (z2.1 * z2.2))) _]
    rw [← add_assoc ((z1.1 * z1.1) * (z2.1 * z2.1)) ((z1.2 * z1.2) * (z2.2 * z2.2)) _]
    rw [← neg_add, ← sub_eq_add_neg]
  have h2 : (z1.1 * z2.2 + z1.2 * z2.1) * (z1.1 * z2.2 + z1.2 * z2.1) =
      ((z1.1 * z1.1) * (z2.2 * z2.2) + (z1.2 * z1.2) * (z2.1 * z2.1)) +
        ((z1.1 * z1.2) * (z2.1 * z2.2) + (z1.1 * z1.2) * (z2.1 * z2.2)) := by
    rw [add_mul, mul_add, mul_add]
    have q11 : (z1.1 * z2.2) * (z1.1 * z2.2) = (z1.1 * z1.1) * (z2.2 * z2.2) := by
      rw [mul_mul_mul_comm]
    have q22 : (z1.2 * z2.1) * (z1.2 * z2.1) = (z1.2 * z1.2) * (z2.1 * z2.1) := by
      rw [mul_mul_mul_comm]
    have q12 : (z1.1 * z2.2) * (z1.2 * z2.1) = (z1.1 * z1.2) * (z2.1 * z2.2) := by
      rw [mul_mul_mul_comm, mul_comm z2.2 z2.1]
    have q21 : (z1.2 * z2.1) * (z1.1 * z2.2) = (z1.1 * z1.2) * (z2.1 * z2.2) := by
      rw [mul_mul_mul_comm, mul_comm z1.2 z1.1]
    rw [q11, q22, q12, q21]
    rw [add_comm ((z1.1 * z1.2) * (z2.1 * z2.2)) ((z1.2 * z1.2) * (z2.1 * z2.1))]
    rw [add_add_add_comm]
  rw [h1, h2]
  have hCancel : ∀ (A B C : F), (A - C) + (B + C) = A + B := by
    intro A B C
    calc
      (A - C) + (B + C) = ((A - C) + C) + B := by
        rw [add_comm B C, ← add_assoc]
      _ = A + B := by rw [sub_add_cancel]
  rw [hCancel]
  rw [add_mul, mul_add, mul_add]
  rw [add_add_add_comm ((z1.1 * z1.1) * (z2.1 * z2.1)) ((z1.2 * z1.2) * (z2.2 * z2.2))
      ((z1.1 * z1.1) * (z2.2 * z2.2)) ((z1.2 * z1.2) * (z2.1 * z2.1))]
  rw [add_comm ((z1.2 * z1.2) * (z2.2 * z2.2)) ((z1.2 * z1.2) * (z2.1 * z2.1))]

private theorem m141_cMul_cInv {F : Type u} [OrderedField F] {z : F × F}
    (hz : m141_normSq z ≠ 0) :
    m141_cMul z (m141_cInv z) = (1, 0) := by
  apply m141_pair_ext
  · dsimp only [m141_cMul, m141_cInv]
    rw [m141_mul_div_assoc, m141_mul_div_assoc, mul_neg, m141_neg_div]
    rw [sub_eq_add_neg, neg_neg, m141_add_div_same]
    exact m141_div_self hz
  · dsimp only [m141_cMul, m141_cInv]
    rw [m141_mul_div_assoc, m141_mul_div_assoc, mul_neg, m141_neg_div]
    rw [mul_comm z.2 z.1, neg_add_cancel]

private theorem m141_cInv_cMul {F : Type u} [OrderedField F] {z : F × F}
    (hz : m141_normSq z ≠ 0) :
    m141_cMul (m141_cInv z) z = (1, 0) := by
  rw [m141_cMul_comm, m141_cMul_cInv hz]

private theorem m141_cInv_eq_of_cMul_eq_one {F : Type u} [OrderedField F] {z w : F × F}
    (h : m141_cMul z w = (1, 0)) :
    m141_cInv z = w := by
  have hNorm : m141_normSq z * m141_normSq w = 1 := by
    rw [← m141_normSq_cMul, h]
    dsimp only [m141_normSq]
    rw [m141_sq_one, m141_sq_zero, add_zero]
  have hz : m141_normSq z ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hNorm
    exact ne_of_gt OrderedField.zero_lt_one hNorm.symm
  calc
    m141_cInv z = m141_cMul (m141_cInv z) (1, 0) := (m141_cMul_one _).symm
    _ = m141_cMul (m141_cInv z) (m141_cMul z w) := by rw [h]
    _ = m141_cMul (m141_cMul (m141_cInv z) z) w := (m141_cMul_assoc _ _ _).symm
    _ = m141_cMul (1, 0) w := by rw [m141_cInv_cMul hz]
    _ = w := m141_one_cMul w

private theorem m141_cDiv_mul_cancel {F : Type u} [OrderedField F] {z2 : F × F}
    (z1 : F × F) (hz2 : m141_normSq z2 ≠ 0) :
    m141_cMul (m141_cDiv z1 z2) z2 = z1 := by
  dsimp only [m141_cDiv]
  rw [m141_cMul_assoc, m141_cInv_cMul hz2, m141_cMul_one]

private theorem m141_cMul_cDiv_cancel {F : Type u} [OrderedField F] {z2 : F × F}
    (z1 : F × F) (hz2 : m141_normSq z2 ≠ 0) :
    m141_cDiv (m141_cMul z1 z2) z2 = z1 := by
  dsimp only [m141_cDiv]
  rw [m141_cMul_assoc, m141_cMul_cInv hz2, m141_cMul_one]

private theorem m141_eq_cDiv_iff {F : Type u} [OrderedField F] {a b c : F × F}
    (hc : m141_normSq c ≠ 0) :
    a = m141_cDiv b c ↔ m141_cMul a c = b := by
  constructor
  · intro h
    rw [h]
    exact m141_cDiv_mul_cancel b hc
  · intro h
    rw [← h]
    exact (m141_cMul_cDiv_cancel a hc).symm

private theorem m141_zero_cDiv {F : Type u} [OrderedField F] (z : F × F) :
    m141_cDiv (0, 0) z = (0, 0) :=
  m141_zero_cMul (m141_cInv z)

private theorem m141_normSq_cInv {F : Type u} [OrderedField F] {z : F × F}
    (hz : m141_normSq z ≠ 0) :
    m141_normSq (m141_cInv z) = 1 / m141_normSq z := by
  apply (eq_div_iff_mul_eq hz).mpr
  rw [← m141_normSq_cMul z (m141_cInv z), m141_cMul_cInv hz]
  dsimp only [m141_normSq]
  rw [m141_sq_one, m141_sq_zero, add_zero]

private theorem m141_normSq_cDiv {F : Type u} [OrderedField F] {z2 : F × F}
    (z1 : F × F) (hz2 : m141_normSq z2 ≠ 0) :
    m141_normSq (m141_cDiv z1 z2) = m141_normSq z1 / m141_normSq z2 := by
  dsimp only [m141_cDiv]
  rw [m141_normSq_cMul, m141_normSq_cInv hz2, m141_mul_div_assoc, mul_one]

private theorem m141_normSq_cScale {F : Type u} [OrderedField F] (k : F) (z : F × F) :
    m141_normSq (m141_cScale k z) = sq k * m141_normSq z := by
  rw [m141_cScale_eq_cMul, m141_normSq_cMul]
  dsimp only [m141_normSq]
  rw [m141_sq_zero, add_zero]

private theorem m141_normSq_cPow {F : Type u} [OrderedField F] (z : F × F) :
    ∀ (N : Nat), m141_normSq (m141_cPow z N) = m141_powF (m141_normSq z) N
  | 0 => by
      dsimp only [m141_cPow, m141_powF, m141_normSq]
      rw [m141_sq_one, m141_sq_zero, add_zero]
  | Nat.succ k => by
      dsimp only [m141_cPow, m141_powF]
      rw [m141_normSq_cMul, m141_normSq_cPow z k]

private theorem m141_activePower_resistor {F : Type u} [OrderedField F]
    {R0 : F} {V I : F × F} (hR0 : R0 ≠ 0) (hOhm : V = m141_cScale R0 I) :
    m141_activePower V I = m141_normSq V / R0 := by
  rw [hOhm]
  dsimp only [m141_activePower, m141_cScale, m141_cMul, m141_cConj, m141_normSq, sq]
  rw [mul_neg, sub_eq_add_neg (_ * I.1) _, neg_neg]
  apply (eq_div_iff_mul_eq hR0).mpr
  rw [mul_add]
  have h1 : (R0 * I.1) * (R0 * I.1) = R0 * ((R0 * I.1) * I.1) := by
    rw [mul_mul_mul_comm R0 I.1 R0 I.1, mul_assoc R0 R0 (I.1 * I.1), ← mul_assoc R0 I.1 I.1]
  have h2 : (R0 * I.2) * (R0 * I.2) = R0 * ((R0 * I.2) * I.2) := by
    rw [mul_mul_mul_comm R0 I.2 R0 I.2, mul_assoc R0 R0 (I.2 * I.2), ← mul_assoc R0 I.2 I.2]
  rw [h1, h2]

-- ============================================================================
-- THEOREM 1: EMERGENT 2-TUPLE PHASOR OHM INVERSION & REACTIVE ZERO ACTIVE POWER
-- ============================================================================
theorem m141_emergent_phasor_ohm_inversion_and_reactive_zero_power
    {F : Type u} [OrderedField F]
    (Z V I : F × F) (X B : F) :
    m141_normSq (m141_cMul V I) = m141_normSq V * m141_normSq I ∧
    (V = m141_cMul Z I → m141_normSq Z ≠ 0 → I = m141_cMul (m141_cInv Z) V) ∧
    (V = m141_cMul Z I → m141_activePower V I = Z.1 * m141_normSq I) ∧
    (V = m141_cMul (0, X) I → m141_activePower V I = 0) ∧
    (I = m141_cMul (0, B) V → m141_activePower V I = 0) := by
  have hInv : V = m141_cMul Z I → m141_normSq Z ≠ 0 → I = m141_cMul (m141_cInv Z) V := by
    intro hOhm hZ
    rw [hOhm, ← m141_cMul_assoc, m141_cInv_cMul hZ, m141_one_cMul]
  have hPwrGen : ∀ (W : F × F), m141_activePower (m141_cMul W I) I = W.1 * m141_normSq I := by
    intro W
    dsimp only [m141_activePower, m141_cMul, m141_cConj, m141_normSq, sq]
    rw [mul_neg, sub_eq_add_neg (_ * I.1) _, neg_neg]
    rw [sub_mul, add_mul]
    rw [mul_assoc W.1 I.1 I.1, mul_assoc W.2 I.2 I.1, mul_assoc W.1 I.2 I.2, mul_assoc W.2 I.1 I.2]
    rw [mul_comm I.2 I.1]
    have hCancel : (W.1 * (I.1 * I.1) - W.2 * (I.1 * I.2)) + (W.1 * (I.2 * I.2) + W.2 * (I.1 * I.2)) =
        W.1 * (I.1 * I.1) + W.1 * (I.2 * I.2) := by
      calc
        (W.1 * (I.1 * I.1) - W.2 * (I.1 * I.2)) + (W.1 * (I.2 * I.2) + W.2 * (I.1 * I.2))
          = ((W.1 * (I.1 * I.1) - W.2 * (I.1 * I.2)) + W.2 * (I.1 * I.2)) + W.1 * (I.2 * I.2) := by
              rw [add_comm (W.1 * (I.2 * I.2)) (W.2 * (I.1 * I.2)), ← add_assoc]
        _ = W.1 * (I.1 * I.1) + W.1 * (I.2 * I.2) := by rw [sub_add_cancel]
    rw [hCancel, ← mul_add]
  have hPwr : V = m141_cMul Z I → m141_activePower V I = Z.1 * m141_normSq I := by
    intro hOhm
    rw [hOhm]
    exact hPwrGen Z
  have hReactZ : V = m141_cMul (0, X) I → m141_activePower V I = 0 := by
    intro hX
    rw [hX, hPwrGen (0, X)]
    dsimp only
    exact zero_mul (m141_normSq I)
  have hReactY : I = m141_cMul (0, B) V → m141_activePower V I = 0 := by
    intro hB
    rw [hB]
    dsimp only [m141_activePower, m141_cMul, m141_cConj]
    rw [zero_mul, m141_zero_sub, zero_mul, zero_add]
    rw [mul_neg, mul_neg, sub_eq_add_neg, neg_neg]
    have hL : V.1 * (B * V.2) = B * (V.1 * V.2) := by
      rw [← mul_assoc V.1 B V.2, mul_comm V.1 B, mul_assoc]
    have hR : V.2 * (B * V.1) = B * (V.1 * V.2) := by
      rw [← mul_assoc V.2 B V.1, mul_comm V.2 B, mul_assoc, mul_comm V.2 V.1]
    rw [hL, hR]
    exact neg_add_cancel (B * (V.1 * V.2))
  exact ⟨m141_normSq_cMul V I, hInv, hPwr, hReactZ, hReactY⟩

-- Private helper: exact branch admittances of Zobel-Boucherot LP and HP arms
private theorem m141_diplexer_branch_admittances {F : Type u} [OrderedField F]
    {R0 u : F} (hR0 : R0 ≠ 0) (hu : u ≠ 0) :
    m141_cInv (m141_diplexerZLP R0 u) =
      (1 / (R0 * (1 + sq u)), (-u) / (R0 * (1 + sq u))) ∧
    m141_cInv (m141_diplexerZHP R0 u) =
      (sq u / (R0 * (1 + sq u)), u / (R0 * (1 + sq u))) := by
  have h1u : 1 + sq u ≠ 0 := m141_one_add_sq_ne_zero u
  have hLP : m141_cInv (m141_diplexerZLP R0 u) =
      (1 / (R0 * (1 + sq u)), (-u) / (R0 * (1 + sq u))) := by
    apply m141_cInv_eq_of_cMul_eq_one
    apply m141_pair_ext
    · dsimp only [m141_diplexerZLP, m141_cMul]
      rw [m141_mul_div_assoc R0 1 (R0 * (1 + sq u))]
      rw [m141_mul_div_mul_left 1 hR0 h1u]
      have h2 : (R0 * u) * ((-u) / (R0 * (1 + sq u))) = (-(sq u)) / (1 + sq u) := by
        rw [m141_mul_div_assoc (R0 * u) (-u) (R0 * (1 + sq u))]
        rw [mul_assoc R0 u (-u), m141_mul_div_mul_left (u * (-u)) hR0 h1u]
        rw [mul_neg]
        rfl
      rw [h2, m141_neg_div, sub_eq_add_neg, neg_neg, m141_add_div_same]
      exact m141_div_self h1u
    · dsimp only [m141_diplexerZLP, m141_cMul]
      rw [m141_mul_div_assoc R0 (-u) (R0 * (1 + sq u)), m141_mul_div_mul_left (-u) hR0 h1u]
      rw [m141_mul_div_assoc (R0 * u) 1 (R0 * (1 + sq u)), mul_one, m141_mul_div_mul_left u hR0 h1u]
      rw [m141_neg_div, neg_add_cancel]
  have hHP : m141_cInv (m141_diplexerZHP R0 u) =
      (sq u / (R0 * (1 + sq u)), u / (R0 * (1 + sq u))) := by
    apply m141_cInv_eq_of_cMul_eq_one
    apply m141_pair_ext
    · dsimp only [m141_diplexerZHP, m141_cMul]
      rw [m141_mul_div_assoc R0 (sq u) (R0 * (1 + sq u)), m141_mul_div_mul_left (sq u) hR0 h1u]
      have h2 : (-(R0 / u)) * (u / (R0 * (1 + sq u))) = -(1 / (1 + sq u)) := by
        rw [neg_mul, m141_mul_div_assoc (R0 / u) u (R0 * (1 + sq u))]
        rw [div_mul_cancel R0 hu]
        have hR0one : R0 = R0 * 1 := (mul_one R0).symm
        calc
          -(R0 / (R0 * (1 + sq u)))
            = -((R0 * 1) / (R0 * (1 + sq u))) := by rw [← hR0one]
          _ = -(1 / (1 + sq u)) := by rw [m141_mul_div_mul_left 1 hR0 h1u]
      rw [h2, sub_eq_add_neg, neg_neg, m141_add_div_same, add_comm (sq u) 1]
      exact m141_div_self h1u
    · dsimp only [m141_diplexerZHP, m141_cMul]
      rw [m141_mul_div_assoc R0 u (R0 * (1 + sq u)), m141_mul_div_mul_left u hR0 h1u]
      have h2 : (-(R0 / u)) * (sq u / (R0 * (1 + sq u))) = -(u / (1 + sq u)) := by
        rw [neg_mul, m141_mul_div_assoc (R0 / u) (sq u) (R0 * (1 + sq u))]
        have hRu : (R0 / u) * sq u = R0 * u := by
          dsimp only [sq]
          rw [← mul_assoc (R0 / u) u u, div_mul_cancel R0 hu]
        rw [hRu, m141_mul_div_mul_left u hR0 h1u]
      rw [h2, add_neg_cancel]
  exact ⟨hLP, hHP⟩

-- ============================================================================
-- THEOREM 2: ZOBEL-BOUCHEROT DIPLEXER ALL-FREQUENCY CONSTANT INPUT IMPEDANCE
-- ============================================================================
theorem m141_dual_reactance_diplexer_all_frequency_constant_input_impedance
    {F : Type u} [OrderedField F]
    {R0 w L C u : F} {Vin ILP IHP Iin : F × F}
    (hR0 : (0 : F) < R0) (hw : w ≠ 0) (hC : C ≠ 0)
    (hZobel : L = sq R0 * C) (hu_def : u = w * R0 * C)
    (hOhmLP : Vin = m141_cMul (R0, w * L) ILP)
    (hOhmHP : Vin = m141_cMul (R0, -(1 / (w * C))) IHP)
    (hKCL : Iin = m141_cAdd ILP IHP) :
    u ≠ 0 ∧
    (R0, w * L) = m141_diplexerZLP R0 u ∧
    (R0, -(1 / (w * C))) = m141_diplexerZHP R0 u ∧
    m141_diplexerYIn R0 u = (1 / R0, 0) ∧
    m141_diplexerZIn R0 u = (R0, 0) ∧
    Iin = m141_cMul (1 / R0, 0) Vin ∧
    Vin = m141_cMul (R0, 0) Iin ∧
    m141_diplexerS11 R0 u = (0, 0) ∧
    m141_normSq (m141_diplexerS11 R0 u) = 0 := by
  have hR0ne : R0 ≠ 0 := ne_of_gt hR0
  have hu : u ≠ 0 := by
    rw [hu_def]
    exact mul_ne_zero (mul_ne_zero hw hR0ne) hC
  have hwL : w * L = R0 * u := by
    rw [hZobel, hu_def]
    dsimp only [sq]
    rw [← mul_assoc w (R0 * R0) C, ← mul_assoc w R0 R0]
    rw [mul_comm (w * R0) R0, mul_assoc R0 (w * R0) C]
  have hwCne : w * C ≠ 0 := mul_ne_zero hw hC
  have hwC : 1 / (w * C) = R0 / u := by
    apply (eq_div_iff_mul_eq hu).mpr
    calc
      u * (1 / (w * C))
        = ((w * R0) * C) * (1 / (w * C)) := by rw [hu_def]
      _ = R0 * ((w * C) * (1 / (w * C))) := by
            rw [mul_comm w R0, mul_assoc R0 w C, mul_assoc R0 (w * C) _]
      _ = R0 * 1 := by rw [mul_div_cancel_left 1 hwCne]
      _ = R0 := mul_one R0
  have hZLP_eq : (R0, w * L) = m141_diplexerZLP R0 u := by
    dsimp only [m141_diplexerZLP]
    rw [hwL]
  have hZHP_eq : (R0, -(1 / (w * C))) = m141_diplexerZHP R0 u := by
    dsimp only [m141_diplexerZHP]
    rw [hwC]
  have hAdm := m141_diplexer_branch_admittances hR0ne hu
  have h1u : 1 + sq u ≠ 0 := m141_one_add_sq_ne_zero u
  have hYIn : m141_diplexerYIn R0 u = (1 / R0, 0) := by
    dsimp only [m141_diplexerYIn]
    rw [hAdm.1, hAdm.2]
    apply m141_pair_ext
    · dsimp only [m141_cAdd]
      rw [m141_add_div_same]
      have hOneMul : 1 + sq u = (1 + sq u) * 1 := (mul_one (1 + sq u)).symm
      calc
        (1 + sq u) / (R0 * (1 + sq u))
          = ((1 + sq u) * 1) / ((1 + sq u) * R0) := by
              rw [← hOneMul, mul_comm R0 (1 + sq u)]
        _ = 1 / R0 := m141_mul_div_mul_left 1 h1u hR0ne
    · dsimp only [m141_cAdd]
      rw [m141_neg_div, neg_add_cancel]
  have hZIn : m141_diplexerZIn R0 u = (R0, 0) := by
    dsimp only [m141_diplexerZIn]
    rw [hYIn]
    apply m141_cInv_eq_of_cMul_eq_one
    apply m141_pair_ext
    · dsimp only [m141_cMul]
      rw [zero_mul, sub_zero, div_mul_cancel 1 hR0ne]
    · dsimp only [m141_cMul]
      rw [mul_zero, zero_mul, add_zero]
  have hZLP_nz : m141_normSq (m141_diplexerZLP R0 u) ≠ 0 := by
    dsimp only [m141_diplexerZLP, m141_normSq]
    exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hR0ne) (sq_nonneg (R0 * u)))
  have hZHP_nz : m141_normSq (m141_diplexerZHP R0 u) ≠ 0 := by
    dsimp only [m141_diplexerZHP, m141_normSq]
    exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hR0ne) (sq_nonneg (-(R0 / u))))
  have hILP : ILP = m141_cMul (m141_cInv (m141_diplexerZLP R0 u)) Vin := by
    rw [hZLP_eq] at hOhmLP
    exact (m141_emergent_phasor_ohm_inversion_and_reactive_zero_power
      (m141_diplexerZLP R0 u) Vin ILP 0 0).2.1 hOhmLP hZLP_nz
  have hIHP : IHP = m141_cMul (m141_cInv (m141_diplexerZHP R0 u)) Vin := by
    rw [hZHP_eq] at hOhmHP
    exact (m141_emergent_phasor_ohm_inversion_and_reactive_zero_power
      (m141_diplexerZHP R0 u) Vin IHP 0 0).2.1 hOhmHP hZHP_nz
  have hIin : Iin = m141_cMul (1 / R0, 0) Vin := by
    rw [hKCL, hILP, hIHP, ← m141_add_cMul]
    change m141_cMul (m141_diplexerYIn R0 u) Vin = m141_cMul (1 / R0, 0) Vin
    rw [hYIn]
  have hVin : Vin = m141_cMul (R0, 0) Iin := by
    rw [hIin, ← m141_cMul_assoc]
    have hMulOne : m141_cMul (R0, 0) (1 / R0, 0) = (1, 0) := by
      apply m141_pair_ext
      · dsimp only [m141_cMul]
        rw [zero_mul, sub_zero, mul_div_cancel_left 1 hR0ne]
      · dsimp only [m141_cMul]
        rw [mul_zero, zero_mul, add_zero]
    rw [hMulOne, m141_one_cMul]
  have hS11 : m141_diplexerS11 R0 u = (0, 0) := by
    dsimp only [m141_diplexerS11, m141_reflectionCoeff]
    rw [hZIn, m141_cSub_self, m141_zero_cDiv]
  have hS11_norm : m141_normSq (m141_diplexerS11 R0 u) = 0 := by
    rw [hS11]
    dsimp only [m141_normSq]
    rw [m141_sq_zero, add_zero]
  exact ⟨hu, hZLP_eq, hZHP_eq, hYIn, hZIn, hIin, hVin, hS11, hS11_norm⟩

-- ============================================================================
-- THEOREM 3: DIPLEXER COMPLEMENTARY POWER PARTITION & EXACT -3 dB CROSSOVER
-- ============================================================================
theorem m141_diplexer_complementary_power_partition_and_crossover
    {F : Type u} [OrderedField F]
    {R0 u : F} {Vin ILP IHP Iin : F × F}
    (hR0 : (0 : F) < R0) (hu : u ≠ 0)
    (hOhmLP : Vin = m141_cMul (m141_diplexerZLP R0 u) ILP)
    (hOhmHP : Vin = m141_cMul (m141_diplexerZHP R0 u) IHP)
    (hKCL : Iin = m141_cAdd ILP IHP) :
    R0 * m141_normSq ILP = (m141_normSq Vin / R0) * m141_diplexerPLP_norm u ∧
    R0 * m141_normSq IHP = (m141_normSq Vin / R0) * m141_diplexerPHP_norm u ∧
    m141_diplexerPLP_norm u + m141_diplexerPHP_norm u = 1 ∧
    R0 * m141_normSq ILP + R0 * m141_normSq IHP = m141_activePower Vin Iin ∧
    m141_diplexerPLP_norm (1 : F) = 1 / 2 ∧
    m141_diplexerPHP_norm (1 : F) = 1 / 2 := by
  have hR0ne : R0 ≠ 0 := ne_of_gt hR0
  have h1u : 1 + sq u ≠ 0 := m141_one_add_sq_ne_zero u
  have hSqR0 : sq R0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hR0ne)
  have hNormLP : m141_normSq (m141_diplexerZLP R0 u) = sq R0 * (1 + sq u) := by
    dsimp only [m141_diplexerZLP, m141_normSq]
    rw [m141_sq_mul, mul_add, mul_one]
  have hNormLP_ne : m141_normSq (m141_diplexerZLP R0 u) ≠ 0 := by
    rw [hNormLP]
    exact mul_ne_zero hSqR0 h1u
  have hPLP : R0 * m141_normSq ILP = (m141_normSq Vin / R0) * m141_diplexerPLP_norm u := by
    have hEq := congrArg m141_normSq hOhmLP
    rw [m141_normSq_cMul, hNormLP] at hEq
    dsimp only [m141_diplexerPLP_norm]
    rw [m141_div_mul_div _ _ hR0ne h1u, mul_one]
    apply (eq_div_iff_mul_eq (mul_ne_zero hR0ne h1u)).mpr
    rw [hEq]
    dsimp only [sq]
    rw [← mul_assoc (R0 * (1 + u * u)) R0 (m141_normSq ILP)]
    rw [mul_comm (R0 * (1 + u * u)) R0, ← mul_assoc R0 R0 (1 + u * u)]
  have hAdm := m141_diplexer_branch_admittances hR0ne hu
  have hZHP_ne : m141_normSq (m141_diplexerZHP R0 u) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hR0ne) (sq_nonneg (-(R0 / u))))
  have hIHP_eq : IHP = m141_cMul (m141_cInv (m141_diplexerZHP R0 u)) Vin :=
    (m141_emergent_phasor_ohm_inversion_and_reactive_zero_power
      (m141_diplexerZHP R0 u) Vin IHP 0 0).2.1 hOhmHP hZHP_ne
  have hNormInvHP : m141_normSq (m141_cInv (m141_diplexerZHP R0 u)) =
      sq u / (sq R0 * (1 + sq u)) := by
    rw [hAdm.2]
    dsimp only [m141_normSq]
    have hDenNe : R0 * (1 + sq u) ≠ 0 := mul_ne_zero hR0ne h1u
    rw [m141_sq_div (sq u) hDenNe, m141_sq_div u hDenNe, m141_add_div_same]
    have hNum : sq (sq u) + sq u = (1 + sq u) * sq u := by
      dsimp only [sq]
      rw [add_mul, one_mul, add_comm]
    have hDen : sq (R0 * (1 + sq u)) = (1 + sq u) * (sq R0 * (1 + sq u)) := by
      rw [m141_sq_mul]
      dsimp only [sq]
      rw [← mul_assoc (R0 * R0) (1 + u * u) (1 + u * u), mul_comm (R0 * R0) (1 + u * u), mul_assoc]
      rw [mul_comm (1 + u * u) (R0 * R0)]
    rw [hNum, hDen]
    exact m141_mul_div_mul_left (sq u) h1u (mul_ne_zero hSqR0 h1u)
  have hPHP : R0 * m141_normSq IHP = (m141_normSq Vin / R0) * m141_diplexerPHP_norm u := by
    rw [hIHP_eq, m141_normSq_cMul, hNormInvHP]
    dsimp only [m141_diplexerPHP_norm]
    rw [m141_div_mul_div _ _ hR0ne h1u]
    rw [← mul_assoc R0 (sq u / (sq R0 * (1 + sq u))) (m141_normSq Vin)]
    have hR0Cancel : R0 * (sq u / (sq R0 * (1 + sq u))) = sq u / (R0 * (1 + sq u)) := by
      rw [m141_mul_div_assoc]
      have hDenSplit : sq R0 * (1 + sq u) = R0 * (R0 * (1 + sq u)) := by
        dsimp only [sq]
        rw [mul_assoc]
      rw [hDenSplit]
      exact m141_mul_div_mul_left (sq u) hR0ne (mul_ne_zero hR0ne h1u)
    rw [hR0Cancel, m141_div_mul_assoc, mul_comm (sq u) (m141_normSq Vin)]
  have hPartOne : m141_diplexerPLP_norm u + m141_diplexerPHP_norm u = 1 := by
    dsimp only [m141_diplexerPLP_norm, m141_diplexerPHP_norm]
    rw [m141_add_div_same]
    exact m141_div_self h1u
  have hILP_eq : ILP = m141_cMul (m141_cInv (m141_diplexerZLP R0 u)) Vin :=
    (m141_emergent_phasor_ohm_inversion_and_reactive_zero_power
      (m141_diplexerZLP R0 u) Vin ILP 0 0).2.1 hOhmLP hNormLP_ne
  have hYIn : m141_diplexerYIn R0 u = (1 / R0, 0) := by
    dsimp only [m141_diplexerYIn]
    rw [hAdm.1, hAdm.2]
    apply m141_pair_ext
    · dsimp only [m141_cAdd]
      rw [m141_add_div_same]
      have hOneMul : 1 + sq u = (1 + sq u) * 1 := (mul_one (1 + sq u)).symm
      calc
        (1 + sq u) / (R0 * (1 + sq u))
          = ((1 + sq u) * 1) / ((1 + sq u) * R0) := by
              rw [← hOneMul, mul_comm R0 (1 + sq u)]
        _ = 1 / R0 := m141_mul_div_mul_left 1 h1u hR0ne
    · dsimp only [m141_cAdd]
      rw [m141_neg_div, neg_add_cancel]
  have hPin : m141_activePower Vin Iin = m141_normSq Vin / R0 := by
    rw [hKCL, hILP_eq, hIHP_eq, ← m141_add_cMul]
    change m141_activePower Vin (m141_cMul (m141_diplexerYIn R0 u) Vin) = m141_normSq Vin / R0
    rw [hYIn]
    dsimp only [m141_activePower, m141_cMul, m141_cConj, m141_normSq, sq]
    rw [zero_mul, sub_zero, zero_mul, add_zero]
    rw [mul_neg, sub_eq_add_neg (_ * _) _, neg_neg]
    rw [m141_div_mul_assoc 1 R0 Vin.1, m141_div_mul_assoc 1 R0 Vin.2, one_mul, one_mul]
    rw [m141_mul_div_assoc Vin.1 Vin.1 R0, m141_mul_div_assoc Vin.2 Vin.2 R0, m141_add_div_same]
  have hTotPwr : R0 * m141_normSq ILP + R0 * m141_normSq IHP = m141_activePower Vin Iin := by
    rw [hPLP, hPHP, ← mul_add, hPartOne, mul_one, hPin]
  have hHalfLP : m141_diplexerPLP_norm (1 : F) = 1 / 2 := by
    dsimp only [m141_diplexerPLP_norm]
    rw [m141_sq_one]
    rfl
  have hHalfHP : m141_diplexerPHP_norm (1 : F) = 1 / 2 := by
    dsimp only [m141_diplexerPHP_norm]
    rw [m141_sq_one]
    rfl
  exact ⟨hPLP, hPHP, hPartOne, hTotPwr, hHalfLP, hHalfHP⟩

-- ============================================================================
-- THEOREM 4: CONVENTIONAL LOSSLESS SHUNT LC TRAP TOTAL REFLECTION HAZARD
-- ============================================================================
theorem m141_reflective_lc_trap_total_reflection_hazard
    {F : Type u} [OrderedField F]
    {R0 Xs : F} {Vs Vp I1 Itrap IL : F × F}
    (hR0 : (0 : F) < R0) (hVs : m141_normSq Vs ≠ 0)
    (hSrc : m141_cSub Vs Vp = m141_cScale R0 I1)
    (hTrap : Vp = m141_cMul (0, Xs) Itrap)
    (hLoad : Vp = m141_cScale R0 IL)
    (hKCL : I1 = m141_cAdd Itrap IL) :
    m141_cDiv (m141_cSub (m141_cScale 2 Vp) Vs) Vs = m141_shuntTrapS11 R0 Xs ∧
    m141_cDiv (m141_cScale 2 Vp) Vs = m141_shuntTrapS21 R0 Xs ∧
    m141_normSq (m141_shuntTrapS11 R0 Xs) + m141_normSq (m141_shuntTrapS21 R0 Xs) = 1 ∧
    m141_shuntTrapS21 R0 0 = (0, 0) ∧
    m141_shuntTrapS11 R0 0 = (-1, 0) ∧
    m141_normSq (m141_shuntTrapS11 R0 0) = 1 ∧
    (∀ (S11 S21 : F × F), m141_normSq S11 + m141_normSq S21 = 1 →
      S21 = (0, 0) → m141_normSq S11 = 1) := by
  have hR0ne : R0 ≠ 0 := ne_of_gt hR0
  have hDenNe : m141_normSq (R0, 2 * Xs) ≠ 0 := by
    dsimp only [m141_normSq]
    exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hR0ne) (sq_nonneg (2 * Xs)))
  have hVsExpr : Vs = m141_cMul (R0, 2 * Xs) Itrap := by
    have hR0I1 : m141_cScale R0 I1 = m141_cAdd (m141_cScale R0 Itrap) Vp := by
      rw [hKCL, m141_cScale_add, ← hLoad]
    have hVsAdd : Vs = m141_cAdd (m141_cScale R0 I1) Vp := by
      apply m141_pair_ext
      · have h1 := congrArg Prod.fst hSrc
        dsimp only [m141_cSub, m141_cAdd] at h1 ⊢
        rw [← h1, sub_add_cancel]
      · have h2 := congrArg Prod.snd hSrc
        dsimp only [m141_cSub, m141_cAdd] at h2 ⊢
        rw [← h2, sub_add_cancel]
    rw [hVsAdd, hR0I1, hTrap, m141_cScale_eq_cMul]
    rw [m141_cAdd_assoc, ← m141_add_cMul, ← m141_add_cMul]
    have hSumCoeff : m141_cAdd (R0, 0) (m141_cAdd (0, Xs) (0, Xs)) = (R0, 2 * Xs) := by
      apply m141_pair_ext
      · dsimp only [m141_cAdd]
        rw [add_zero, add_zero]
      · dsimp only [m141_cAdd]
        rw [zero_add, m141_two_mul]
    rw [hSumCoeff]
  have hTwoVp : m141_cScale 2 Vp = m141_cMul (0, 2 * Xs) Itrap := by
    rw [hTrap, ← m141_cScale_cMul_left]
    have hSc : m141_cScale 2 (0, Xs) = (0, 2 * Xs) := by
      apply m141_pair_ext
      · dsimp only [m141_cScale]
        exact mul_zero 2
      · rfl
    rw [hSc]
  have hS21 : m141_cDiv (m141_cScale 2 Vp) Vs = m141_shuntTrapS21 R0 Xs := by
    apply Eq.symm
    apply (m141_eq_cDiv_iff hVs).mpr
    dsimp only [m141_shuntTrapS21]
    rw [hVsExpr, hTwoVp, ← m141_cMul_assoc, m141_cDiv_mul_cancel _ hDenNe]
  have hS11 : m141_cDiv (m141_cSub (m141_cScale 2 Vp) Vs) Vs = m141_shuntTrapS11 R0 Xs := by
    apply Eq.symm
    apply (m141_eq_cDiv_iff hVs).mpr
    dsimp only [m141_shuntTrapS11]
    rw [hVsExpr, hTwoVp, ← m141_sub_cMul, ← m141_cMul_assoc, m141_cDiv_mul_cancel _ hDenNe]
    have hDiff : m141_cSub (0, 2 * Xs) (R0, 2 * Xs) = (-R0, 0) := by
      apply m141_pair_ext
      · dsimp only [m141_cSub]
        exact m141_zero_sub R0
      · dsimp only [m141_cSub]
        exact sub_self (2 * Xs)
    rw [hDiff]
  have hUnitary : m141_normSq (m141_shuntTrapS11 R0 Xs) + m141_normSq (m141_shuntTrapS21 R0 Xs) = 1 := by
    dsimp only [m141_shuntTrapS11, m141_shuntTrapS21]
    rw [m141_normSq_cDiv _ hDenNe, m141_normSq_cDiv _ hDenNe, m141_add_div_same]
    have hNum : m141_normSq (-R0, 0) + m141_normSq (0, 2 * Xs) = m141_normSq (R0, 2 * Xs) := by
      dsimp only [m141_normSq]
      rw [m141_sq_neg, m141_sq_zero, add_zero, zero_add]
    rw [hNum]
    exact m141_div_self hDenNe
  have hS21_0 : m141_shuntTrapS21 R0 0 = (0, 0) := by
    dsimp only [m141_shuntTrapS21]
    rw [mul_zero, m141_zero_cDiv]
  have hDen0 : m141_normSq (R0, 2 * (0 : F)) ≠ 0 := by
    rw [mul_zero]
    dsimp only [m141_normSq]
    rw [m141_sq_zero, add_zero]
    exact ne_of_gt (sq_pos_of_ne_zero hR0ne)
  have hS11_0 : m141_shuntTrapS11 R0 0 = (-1, 0) := by
    dsimp only [m141_shuntTrapS11]
    apply Eq.symm
    apply (m141_eq_cDiv_iff hDen0).mpr
    rw [mul_zero]
    apply m141_pair_ext
    · dsimp only [m141_cMul]
      rw [zero_mul, sub_zero, neg_mul, one_mul]
    · dsimp only [m141_cMul]
      rw [mul_zero, zero_mul, add_zero]
  have hS11_norm0 : m141_normSq (m141_shuntTrapS11 R0 0) = 1 := by
    rw [hS11_0]
    dsimp only [m141_normSq]
    rw [m141_sq_neg, m141_sq_one, m141_sq_zero, add_zero]
  have hGenHazard : ∀ (S11 S21 : F × F), m141_normSq S11 + m141_normSq S21 = 1 →
      S21 = (0, 0) → m141_normSq S11 = 1 := by
    intro S11 S21 hU hNull
    rw [hNull] at hU
    dsimp only [m141_normSq] at hU ⊢
    rw [m141_sq_zero, add_zero, add_zero] at hU
    exact hU
  exact ⟨hS11, hS21, hUnitary, hS21_0, hS11_0, hS11_norm0, hGenHazard⟩

-- ============================================================================
-- PRIVATE BRIDGED-T LINEAR ELIMINATION HELPERS (GENERAL `(xb, ba)` & MATCHED)
-- ============================================================================

private theorem m141_scalar_half_sum_diff {F : Type u} [OrderedField F] (s d : F) :
    (1 / (2 : F)) * (s + d) + (1 / (2 : F)) * (s - d) = s ∧
    (1 / (2 : F)) * (s + d) - (1 / (2 : F)) * (s - d) = d := by
  have h1 : (1 / (2 : F)) * (s + d) + (1 / (2 : F)) * (s - d) = s := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul]
    have hL : ((1 / (2 : F)) * (s + d)) * 2 = s + d := by
      rw [mul_comm _ (2 : F), ← mul_assoc, mul_div_cancel_left 1 two_ne_zero, one_mul]
    have hR : ((1 / (2 : F)) * (s - d)) * 2 = s - d := by
      rw [mul_comm _ (2 : F), ← mul_assoc, mul_div_cancel_left 1 two_ne_zero, one_mul]
    rw [hL, hR, m141_mul_two]
    rw [sub_eq_add_neg s d, add_add_add_comm, add_neg_cancel, add_zero]
  have h2 : (1 / (2 : F)) * (s + d) - (1 / (2 : F)) * (s - d) = d := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul]
    have hL : ((1 / (2 : F)) * (s + d)) * 2 = s + d := by
      rw [mul_comm _ (2 : F), ← mul_assoc, mul_div_cancel_left 1 two_ne_zero, one_mul]
    have hR : ((1 / (2 : F)) * (s - d)) * 2 = s - d := by
      rw [mul_comm _ (2 : F), ← mul_assoc, mul_div_cancel_left 1 two_ne_zero, one_mul]
    rw [hL, hR, m141_mul_two]
    rw [sub_eq_add_neg (s + d) (s - d), sub_eq_add_neg s d, neg_add, neg_neg]
    rw [add_add_add_comm, add_neg_cancel, zero_add]
  exact ⟨h1, h2⟩

private theorem m141_vec_half_sum_diff {F : Type u} [OrderedField F] (s d : F × F) :
    m141_cAdd (m141_cScale (1 / 2) (m141_cAdd s d)) (m141_cScale (1 / 2) (m141_cSub s d)) = s ∧
    m141_cSub (m141_cScale (1 / 2) (m141_cAdd s d)) (m141_cScale (1 / 2) (m141_cSub s d)) = d := by
  have h1 := m141_scalar_half_sum_diff s.1 d.1
  have h2 := m141_scalar_half_sum_diff s.2 d.2
  exact ⟨m141_pair_ext h1.1 h2.1, m141_pair_ext h1.2 h2.2⟩

private theorem m141_scalar_bridged_t_node12_elim {F : Type u} [OrderedField F]
    {vs v1 v2 v3 j : F}
    (h1 : vs - v1 = (v1 - v3) + j)
    (h2 : (v3 - v2) + j = v2) :
    2 * v1 - vs = 2 * (v3 - v2) ∧
    2 * (v1 + v2) = vs + 2 * v3 ∧
    2 * (v1 - v2) + 2 * j = vs := by
  have hj : j = v2 - (v3 - v2) := by
    calc
      j = ((v3 - v2) + j) - (v3 - v2) := by
        rw [add_comm (v3 - v2) j, add_sub_cancel]
      _ = v2 - (v3 - v2) := by rw [h2]
  have h32 : v3 - v2 = v2 - j := by
    calc
      v3 - v2 = ((v3 - v2) + j) - j := (add_sub_cancel (v3 - v2) j).symm
      _ = v2 - j := by rw [h2]
  have hvs : vs = v1 + ((v1 - v3) + j) := by
    calc
      vs = (vs - v1) + v1 := (sub_add_cancel vs v1).symm
      _ = ((v1 - v3) + j) + v1 := by rw [h1]
      _ = v1 + ((v1 - v3) + j) := add_comm _ v1
  have hRefl : 2 * v1 - vs = 2 * (v3 - v2) := by
    rw [hvs, hj, m141_two_mul v1, m141_two_mul (v3 - v2)]
    rw [sub_eq_add_neg (v1 + v1) (v1 + ((v1 - v3) + (v2 - (v3 - v2))))]
    rw [neg_add, add_add_add_comm v1 v1 (-v1) _, add_neg_cancel, zero_add]
    rw [sub_eq_add_neg v1 v3, sub_eq_add_neg v2 (v3 - v2)]
    rw [neg_add, neg_add, neg_neg, neg_add, neg_neg]
    rw [add_assoc (-v1) v3 (-v2 + (v3 - v2))]
    rw [← add_assoc v3 (-v2) (v3 - v2), ← sub_eq_add_neg v3 v2]
    rw [← add_assoc v1 (-v1) _, add_neg_cancel, zero_add]
  have hvsFromRefl : vs = 2 * v1 - 2 * (v3 - v2) := by
    calc
      vs = 2 * v1 - (2 * v1 - vs) := by
        rw [sub_eq_add_neg (2 * v1) (2 * v1 - vs), neg_sub]
        rw [add_comm (2 * v1) (vs - 2 * v1), sub_add_cancel]
      _ = 2 * v1 - 2 * (v3 - v2) := by rw [hRefl]
  have hSum : 2 * (v1 + v2) = vs + 2 * v3 := by
    rw [hvsFromRefl, mul_sub 2 v3 v2]
    rw [sub_eq_add_neg (2 * v1) (2 * v3 - 2 * v2), neg_sub]
    rw [add_assoc (2 * v1) (2 * v2 - 2 * v3) (2 * v3), sub_add_cancel]
    exact mul_add 2 v1 v2
  have hDiff : 2 * (v1 - v2) + 2 * j = vs := by
    rw [hvsFromRefl, h32, mul_sub 2 v2 j, mul_sub 2 v1 v2]
    rw [sub_eq_add_neg (2 * v1) (2 * v2 - 2 * j), neg_sub]
    rw [sub_eq_add_neg (2 * j) (2 * v2), add_comm (2 * j) (-(2 * v2))]
    rw [← add_assoc (2 * v1) (-(2 * v2)) (2 * j), ← sub_eq_add_neg (2 * v1) (2 * v2)]
  exact ⟨hRefl, hSum, hDiff⟩

private theorem m141_bridged_t_denom_normSq {F : Type u} [OrderedField F] (xb ba : F) :
    m141_normSq (m141_bridgedTDenom xb ba) = (1 + sq xb) * (1 + sq ba) := by
  dsimp only [m141_bridgedTDenom]
  rw [m141_normSq_cMul, m141_normSq_one_x_eq, m141_normSq_one_x_eq]

private theorem m141_bridged_t_denom_ne_zero {F : Type u} [OrderedField F] (xb ba : F) :
    m141_normSq (m141_bridgedTDenom xb ba) ≠ 0 := by
  rw [m141_bridged_t_denom_normSq]
  exact mul_ne_zero (m141_one_add_sq_ne_zero xb) (m141_one_add_sq_ne_zero ba)

-- ============================================================================
-- THEOREM 5: GENERAL BRIDGED-T 3-NODE KCL & BUILT-IN REFLECTION SENSOR
-- ============================================================================
theorem m141_bridged_t_general_three_node_kcl_and_builtin_reflection_sensor
    {F : Type u} [OrderedField F]
    {R0 : F} (xb ba : F) (Vs : F × F) (hR0 : (0 : F) < R0) :
    m141_IsBridgedTSolution R0 xb ba Vs (m141_solveBridgedT R0 xb ba Vs) ∧
    m141_normSq (m141_bridgedTS11Gen xb ba) =
      sq (xb - ba) / (4 * ((1 + sq xb) * (1 + sq ba))) ∧
    (∀ (s : m141_BridgedTState F), m141_IsBridgedTSolution R0 xb ba Vs s →
      m141_cSub (m141_cScale 2 s.V1) Vs = m141_cScale 2 (m141_cSub s.V3 s.V2) ∧
      (m141_normSq Vs ≠ 0 →
        m141_cDiv (m141_cSub (m141_cScale 2 s.V1) Vs) Vs = m141_bridgedTS11Gen xb ba ∧
        m141_cDiv (m141_cScale 2 s.V2) Vs = m141_bridgedTS21Gen xb ba)) := by
  have hR0ne : R0 ≠ 0 := ne_of_gt hR0
  have hR0Inv : R0 * (1 / R0) = 1 := mul_div_cancel_left 1 hR0ne
  have h1xb : m141_normSq (1, xb) ≠ 0 := m141_normSq_one_x_ne_zero xb
  have h1ba : m141_normSq (1, ba) ≠ 0 := m141_normSq_one_x_ne_zero ba
  have hDne : m141_normSq (m141_bridgedTDenom xb ba) ≠ 0 := m141_bridged_t_denom_ne_zero xb ba

  -- Part 1: Constructive existence (`m141_solveBridgedT` satisfies all 9 KCL & Ohm equations)
  have hExist : m141_IsBridgedTSolution R0 xb ba Vs (m141_solveBridgedT R0 xb ba Vs) := by
    let hVs := m141_cScale (1 / 2) Vs
    let v3  := m141_cMul (m141_cDiv (0, xb) (1, xb)) hVs
    let vSum := m141_cAdd hVs v3
    let vDiff := m141_cDiv hVs (1, ba)
    let v1 := m141_cScale (1 / 2) (m141_cAdd vSum vDiff)
    let v2 := m141_cScale (1 / 2) (m141_cSub vSum vDiff)
    have hSD := m141_vec_half_sum_diff vSum vDiff
    have hv12_sum : m141_cAdd v1 v2 = m141_cAdd hVs v3 := hSD.1
    have hv12_diff : m141_cSub v1 v2 = vDiff := hSD.2
    have h11_two : (1 : F) + 1 = 2 := rfl
    have hTwoHVs : m141_cAdd hVs hVs = Vs := by
      dsimp only [hVs]
      apply m141_pair_ext
      · dsimp only [m141_cAdd, m141_cScale]
        rw [← add_mul, m141_add_div_same, h11_two, m141_div_self two_ne_zero, one_mul]
      · dsimp only [m141_cAdd, m141_cScale]
        rw [← add_mul, m141_add_div_same, h11_two, m141_div_self two_ne_zero, one_mul]
    have hScaleCancel : ∀ (W : F × F), W = m141_cScale R0 (m141_cScale (1 / R0) W) := by
      intro W
      rw [m141_cScale_cScale, hR0Inv, m141_cScale_one]
    have hShunt : v3 = m141_cMul (0, R0 * xb) (m141_cScale (1 / R0) (m141_cDiv hVs (1, xb))) := by
      rw [m141_cScale_cMul_right, ← m141_cScale_cMul_left]
      have hSc : m141_cScale (1 / R0) (0, R0 * xb) = (0, xb) := by
        apply m141_pair_ext
        · exact mul_zero (1 / R0)
        · dsimp only [m141_cScale]
          rw [← mul_assoc (1 / R0) R0 xb, div_mul_cancel 1 hR0ne, one_mul]
      rw [hSc]
      dsimp only [v3, m141_cDiv]
      rw [m141_cMul_assoc, m141_cMul_comm (m141_cInv (1, xb)) hVs, ← m141_cMul_assoc]
    have hBaTerm : m141_cMul (0, ba) (m141_cSub v1 v2) = m141_cSub hVs (m141_cSub v1 v2) := by
      have hProd : m141_cMul (1, ba) (m141_cSub v1 v2) = hVs := by
        rw [hv12_diff, m141_cMul_comm]
        exact m141_cDiv_mul_cancel hVs h1ba
      have hSplit : m141_cMul (1, ba) (m141_cSub v1 v2) =
          m141_cAdd (m141_cSub v1 v2) (m141_cMul (0, ba) (m141_cSub v1 v2)) := by
        have h1baSplit : ((1 : F), ba) = m141_cAdd (1, 0) (0, ba) := by
          apply m141_pair_ext
          · exact (add_zero 1).symm
          · exact (zero_add ba).symm
        rw [h1baSplit, m141_add_cMul, m141_one_cMul]
      rw [hSplit] at hProd
      apply m141_pair_ext
      · have p1 := congrArg Prod.fst hProd
        dsimp only [m141_cAdd, m141_cSub] at p1 ⊢
        rw [← p1, add_comm (v1.1 - v2.1) _, add_sub_cancel]
      · have p2 := congrArg Prod.snd hProd
        dsimp only [m141_cAdd, m141_cSub] at p2 ⊢
        rw [← p2, add_comm (v1.2 - v2.2) _, add_sub_cancel]
    have hIaScale : m141_cMul (0, ba / R0) (m141_cSub v1 v2) =
        m141_cScale (1 / R0) (m141_cMul (0, ba) (m141_cSub v1 v2)) := by
      rw [← m141_cScale_cMul_left]
      have hSc : m141_cScale (1 / R0) (0, ba) = (0, ba / R0) := by
        apply m141_pair_ext
        · exact mul_zero (1 / R0)
        · dsimp only [m141_cScale]
          rw [m141_div_mul_assoc, one_mul]
      rw [hSc]
    have hK1 : m141_cScale (1 / R0) (m141_cSub Vs v1) =
        m141_cAdd (m141_cScale (1 / R0) (m141_cSub v1 v3))
          (m141_cMul (0, ba / R0) (m141_cSub v1 v2)) := by
      rw [hIaScale, ← m141_cScale_add, hBaTerm]
      apply congrArg (m141_cScale (1 / R0))
      have hComp : ∀ (hs hv3 a b : F),
          a + b = hs + hv3 → (hs + hs) - a = (a - hv3) + (hs - (a - b)) := by
        intro hs hv3 a b hab
        have hhs : hs = (a + b) - hv3 := by
          rw [hab, add_sub_cancel]
        rw [hhs]
        rw [sub_eq_add_neg (a + b) hv3, sub_eq_add_neg a hv3, sub_eq_add_neg a b]
        rw [sub_eq_add_neg ((a + b + -hv3) + (a + b + -hv3)) a]
        rw [sub_eq_add_neg (a + b + -hv3) (a + -b)]
        rw [neg_add, neg_neg]
        have hMid : (a + b + -hv3) + (-a + b) = (b + b) + -hv3 := by
          rw [add_add_add_comm (a + b) (-hv3) (-a) b]
          rw [add_comm a b, add_assoc b a (-a), add_neg_cancel, add_zero, add_comm (-hv3) b]
          exact (add_assoc b b (-hv3)).symm
        rw [hMid]
        have hR : (a + -hv3) + ((b + b) + -hv3) = ((a + (b + b)) + (-hv3 + -hv3)) := by
          rw [add_add_add_comm a (-hv3) (b + b) (-hv3)]
        rw [hR]
        rw [add_add_add_comm (a + b) (-hv3) (a + b) (-hv3)]
        rw [add_assoc ((a + b) + (a + b)) (-hv3 + -hv3) (-a)]
        rw [add_comm (-hv3 + -hv3) (-a), ← add_assoc ((a + b) + (a + b)) (-a) _]
        have hAB : ((a + b) + (a + b)) + -a = a + (b + b) := by
          rw [add_add_add_comm a b a b, add_comm (a + a) (b + b)]
          rw [add_assoc (b + b) (a + a) (-a), add_assoc a a (-a), add_neg_cancel, add_zero]
          exact add_comm (b + b) a
        rw [hAB]
      rw [← hTwoHVs]
      exact m141_pair_ext
        (hComp hVs.1 v3.1 v1.1 v2.1 (congrArg Prod.fst hv12_sum))
        (hComp hVs.2 v3.2 v1.2 v2.2 (congrArg Prod.snd hv12_sum))
    have hK2 : m141_cAdd (m141_cScale (1 / R0) (m141_cSub v3 v2))
        (m141_cMul (0, ba / R0) (m141_cSub v1 v2)) = m141_cScale (1 / R0) v2 := by
      rw [hIaScale, ← m141_cScale_add, hBaTerm]
      apply congrArg (m141_cScale (1 / R0))
      have hComp2 : ∀ (hs hv3 a b : F),
          a + b = hs + hv3 → (hv3 - b) + (hs - (a - b)) = b := by
        intro hs hv3 a b hab
        have hhs : hs = (a + b) - hv3 := by
          rw [hab, add_sub_cancel]
        rw [hhs]
        have hStep : ((a + b) - hv3) - (a - b) = b - hv3 + b := by
          rw [sub_eq_add_neg ((a + b) - hv3) (a - b), sub_eq_add_neg (a + b) hv3, sub_eq_add_neg a b]
          rw [neg_add, neg_neg, add_add_add_comm (a + b) (-hv3) (-a) b]
          rw [add_comm a b, add_assoc b a (-a), add_neg_cancel, add_zero]
          rw [← add_assoc b (-hv3) b, ← sub_eq_add_neg b hv3]
        rw [hStep, ← add_assoc (hv3 - b) (b - hv3) b]
        rw [sub_add_sub_cancel hv3 b hv3, sub_self, zero_add]
      exact m141_pair_ext
        (hComp2 hVs.1 v3.1 v1.1 v2.1 (congrArg Prod.fst hv12_sum))
        (hComp2 hVs.2 v3.2 v1.2 v2.2 (congrArg Prod.snd hv12_sum))
    have hK3 : m141_cScale (1 / R0) (m141_cSub v1 v3) =
        m141_cAdd (m141_cScale (1 / R0) (m141_cSub v3 v2))
          (m141_cScale (1 / R0) (m141_cDiv hVs (1, xb))) := by
      rw [← m141_cScale_add]
      apply congrArg (m141_cScale (1 / R0))
      have hHVsSubV3 : m141_cSub hVs v3 = m141_cDiv hVs (1, xb) := by
        apply (m141_eq_cDiv_iff h1xb).mpr
        rw [m141_sub_cMul]
        dsimp only [v3]
        rw [m141_cMul_comm (m141_cDiv (0, xb) (1, xb)) hVs, m141_cMul_assoc]
        rw [m141_cDiv_mul_cancel (0, xb) h1xb, ← m141_cMul_sub]
        have hSub1 : m141_cSub (1, xb) (0, xb) = (1, 0) := by
          apply m141_pair_ext
          · exact sub_zero 1
          · exact sub_self xb
        rw [hSub1, m141_cMul_one]
      rw [← hHVsSubV3]
      have hComp : ∀ (hs hv3 a b : F),
          a + b = hs + hv3 → a - hv3 = (hv3 - b) + (hs - hv3) := by
        intro hs hv3 a b hab
        have ha : a = (hs + hv3) - b := by
          rw [← hab, add_sub_cancel]
        rw [ha]
        rw [sub_eq_add_neg (hs + hv3) b, sub_eq_add_neg (hs + hv3 + -b) hv3]
        rw [sub_eq_add_neg hv3 b, sub_eq_add_neg hs hv3]
        rw [add_add_add_comm hv3 (-b) hs (-hv3)]
        rw [add_comm hv3 hs, add_assoc (hs + hv3) (-b) (-hv3)]
      exact m141_pair_ext
        (hComp hVs.1 v3.1 v1.1 v2.1 (congrArg Prod.fst hv12_sum))
        (hComp hVs.2 v3.2 v1.2 v2.2 (congrArg Prod.snd hv12_sum))
    exact
      { source_ohm := hScaleCancel (m141_cSub Vs v1)
        arm13_ohm  := hScaleCancel (m141_cSub v1 v3)
        arm32_ohm  := hScaleCancel (m141_cSub v3 v2)
        bridge_ohm := rfl
        shunt_ohm  := hShunt
        load_ohm   := hScaleCancel v2
        kcl_node1  := hK1
        kcl_node2  := hK2
        kcl_node3  := hK3 }

  -- Part 2: Closed-form normSq of general Bridged-T S11(xb, ba)
  have hS11Norm : m141_normSq (m141_bridgedTS11Gen xb ba) =
      sq (xb - ba) / (4 * ((1 + sq xb) * (1 + sq ba))) := by
    dsimp only [m141_bridgedTS11Gen]
    rw [m141_normSq_cDiv _ hDne, m141_bridged_t_denom_normSq]
    dsimp only [m141_normSq]
    rw [m141_sq_zero, zero_add, m141_sq_div (xb - ba) two_ne_zero, m141_sq_two]
    exact m141_div_div_eq_div_mul (sq (xb - ba)) four_ne_zero
      (mul_ne_zero (m141_one_add_sq_ne_zero xb) (m141_one_add_sq_ne_zero ba))

  -- Part 3: Uniqueness & Built-In Reflection Sensor for ANY raw KCL solution `s`
  have hUnique : ∀ (s : m141_BridgedTState F), m141_IsBridgedTSolution R0 xb ba Vs s →
      m141_cSub (m141_cScale 2 s.V1) Vs = m141_cScale 2 (m141_cSub s.V3 s.V2) ∧
      (m141_normSq Vs ≠ 0 →
        m141_cDiv (m141_cSub (m141_cScale 2 s.V1) Vs) Vs = m141_bridgedTS11Gen xb ba ∧
        m141_cDiv (m141_cScale 2 s.V2) Vs = m141_bridgedTS21Gen xb ba) := by
    intro s hs
    have hR0Ia : m141_cScale R0 s.Ia = m141_cMul (0, ba) (m141_cSub s.V1 s.V2) := by
      rw [hs.bridge_ohm, ← m141_cScale_cMul_left]
      have hSc : m141_cScale R0 (0, ba / R0) = (0, ba) := by
        apply m141_pair_ext
        · exact mul_zero R0
        · dsimp only [m141_cScale]
          exact mul_div_cancel_left ba hR0ne
      rw [hSc]
    have hNode1 : m141_cSub Vs s.V1 =
        m141_cAdd (m141_cSub s.V1 s.V3) (m141_cMul (0, ba) (m141_cSub s.V1 s.V2)) := by
      rw [hs.source_ohm, hs.kcl_node1, m141_cScale_add, ← hs.arm13_ohm, hR0Ia]
    have hNode2 : m141_cAdd (m141_cSub s.V3 s.V2) (m141_cMul (0, ba) (m141_cSub s.V1 s.V2)) = s.V2 := by
      calc
        m141_cAdd (m141_cSub s.V3 s.V2) (m141_cMul (0, ba) (m141_cSub s.V1 s.V2))
          = m141_cAdd (m141_cScale R0 s.I32) (m141_cScale R0 s.Ia) := by
              rw [hs.arm32_ohm, hR0Ia]
        _ = m141_cScale R0 (m141_cAdd s.I32 s.Ia) := (m141_cScale_add R0 s.I32 s.Ia).symm
        _ = m141_cScale R0 s.IL := by rw [hs.kcl_node2]
        _ = s.V2 := hs.load_ohm.symm
    have hE1 := m141_scalar_bridged_t_node12_elim (congrArg Prod.fst hNode1) (congrArg Prod.fst hNode2)
    have hE2 := m141_scalar_bridged_t_node12_elim (congrArg Prod.snd hNode1) (congrArg Prod.snd hNode2)
    have hSensor : m141_cSub (m141_cScale 2 s.V1) Vs = m141_cScale 2 (m141_cSub s.V3 s.V2) :=
      m141_pair_ext hE1.1 hE2.1
    have hSumV : m141_cScale 2 (m141_cAdd s.V1 s.V2) = m141_cAdd Vs (m141_cScale 2 s.V3) :=
      m141_pair_ext hE1.2.1 hE2.2.1
    have hDiffEq : m141_cMul (1, ba) (m141_cScale 2 (m141_cSub s.V1 s.V2)) = Vs := by
      have hSplit : m141_cMul (1, ba) (m141_cScale 2 (m141_cSub s.V1 s.V2)) =
          m141_cAdd (m141_cScale 2 (m141_cSub s.V1 s.V2))
            (m141_cScale 2 (m141_cMul (0, ba) (m141_cSub s.V1 s.V2))) := by
        have h1baSplit : ((1 : F), ba) = m141_cAdd (1, 0) (0, ba) := by
          apply m141_pair_ext
          · exact (add_zero 1).symm
          · exact (zero_add ba).symm
        rw [h1baSplit, m141_add_cMul, m141_one_cMul, m141_cScale_cMul_right]
      rw [hSplit]
      exact m141_pair_ext hE1.2.2 hE2.2.2
    have hNode3 : m141_cScale (2 * R0) s.Ib = m141_cSub Vs (m141_cScale 2 s.V3) := by
      have hN3 : m141_cSub s.V1 s.V3 = m141_cAdd (m141_cSub s.V3 s.V2) (m141_cScale R0 s.Ib) := by
        rw [hs.arm13_ohm, hs.kcl_node3, m141_cScale_add, ← hs.arm32_ohm]
      have hComp : ∀ (v1 v2 v3 vs rib : F),
          2 * (v1 + v2) = vs + 2 * v3 → v1 - v3 = (v3 - v2) + rib → 2 * rib = vs - 2 * v3 := by
        intro v1 v2 v3 vs rib hS h3
        have hrib : rib = (v1 + v2) - 2 * v3 := by
          have hSub : (v1 - v3) - (v3 - v2) = rib := by
            rw [h3, add_comm (v3 - v2) rib, add_sub_cancel]
          rw [← hSub, m141_two_mul v3]
          rw [sub_eq_add_neg (v1 - v3) (v3 - v2), sub_eq_add_neg v1 v3, sub_eq_add_neg v3 v2]
          rw [neg_add, neg_neg, add_comm (-v3) v2]
          rw [add_add_add_comm v1 (-v3) v2 (-v3)]
          rw [← neg_add v3 v3, ← sub_eq_add_neg]
        rw [hrib, mul_sub, hS]
        have hFour : (2 : F) * (2 * v3) = 2 * v3 + 2 * v3 := m141_two_mul (2 * v3)
        rw [hFour]
        rw [sub_eq_add_neg (vs + 2 * v3) (2 * v3 + 2 * v3), neg_add]
        rw [add_add_add_comm vs (2 * v3) (-(2 * v3)) (-(2 * v3))]
        rw [add_neg_cancel, add_zero, ← sub_eq_add_neg]
      have hSc2 : m141_cScale (2 * R0) s.Ib = m141_cScale 2 (m141_cScale R0 s.Ib) :=
        (m141_cScale_cScale 2 R0 s.Ib).symm
      rw [hSc2]
      exact m141_pair_ext
        (hComp s.V1.1 s.V2.1 s.V3.1 Vs.1 (R0 * s.Ib.1) hE1.2.1 (congrArg Prod.fst hN3))
        (hComp s.V1.2 s.V2.2 s.V3.2 Vs.2 (R0 * s.Ib.2) hE2.2.1 (congrArg Prod.snd hN3))
    have hV3Eq : m141_cMul (1, xb) (m141_cScale 2 s.V3) = m141_cMul (0, xb) Vs := by
      have hShunt2 : m141_cScale 2 s.V3 = m141_cMul (0, xb) (m141_cScale (2 * R0) s.Ib) := by
        have hCoeff : m141_cScale 2 (0, R0 * xb) = m141_cScale (2 * R0) (0, xb) := by
          apply m141_pair_ext
          · dsimp only [m141_cScale]
            rw [mul_zero, mul_zero]
          · dsimp only [m141_cScale]
            exact (mul_assoc 2 R0 xb).symm
        calc
          m141_cScale 2 s.V3
            = m141_cScale 2 (m141_cMul (0, R0 * xb) s.Ib) := by rw [hs.shunt_ohm]
          _ = m141_cMul (m141_cScale 2 (0, R0 * xb)) s.Ib := (m141_cScale_cMul_left 2 _ _).symm
          _ = m141_cMul (m141_cScale (2 * R0) (0, xb)) s.Ib := by rw [hCoeff]
          _ = m141_cScale (2 * R0) (m141_cMul (0, xb) s.Ib) := m141_cScale_cMul_left (2 * R0) _ _
          _ = m141_cMul (0, xb) (m141_cScale (2 * R0) s.Ib) := (m141_cScale_cMul_right (2 * R0) _ _).symm
      have hIbEq : m141_cMul (1, xb) (m141_cScale (2 * R0) s.Ib) = Vs := by
        have h1xbSplit : ((1 : F), xb) = m141_cAdd (1, 0) (0, xb) := by
          apply m141_pair_ext
          · exact (add_zero 1).symm
          · exact (zero_add xb).symm
        rw [h1xbSplit, m141_add_cMul, m141_one_cMul, ← hShunt2, hNode3]
        apply m141_pair_ext
        · dsimp only [m141_cAdd, m141_cSub]
          exact sub_add_cancel Vs.1 (2 * s.V3.1)
        · dsimp only [m141_cAdd, m141_cSub]
          exact sub_add_cancel Vs.2 (2 * s.V3.2)
      rw [hShunt2, ← m141_cMul_assoc, m141_cMul_comm (1, xb) (0, xb), m141_cMul_assoc, hIbEq]
    have hFourV2 : m141_cScale 4 s.V2 =
        m141_cSub (m141_cAdd Vs (m141_cScale 2 s.V3)) (m141_cScale 2 (m141_cSub s.V1 s.V2)) := by
      rw [← hSumV]
      have hComp : ∀ (a b : F), (4 : F) * b = 2 * (a + b) - 2 * (a - b) := by
        intro a b
        have h4 : (4 : F) = 2 + 2 := rfl
        rw [h4, add_mul, m141_two_mul b, m141_two_mul (a + b), m141_two_mul (a - b)]
        rw [sub_eq_add_neg ((a + b) + (a + b)) ((a - b) + (a - b))]
        rw [sub_eq_add_neg a b, neg_add, neg_add, neg_neg]
        rw [add_add_add_comm (a + b) (a + b) (-a + b) (-a + b)]
        have hHalf : (a + b) + (-a + b) = b + b := by
          rw [add_add_add_comm a b (-a) b, add_neg_cancel, zero_add]
        rw [hHalf]
      exact m141_pair_ext (hComp s.V1.1 s.V2.1) (hComp s.V1.2 s.V2.2)
    have hDV2 : m141_cMul (m141_bridgedTDenom xb ba) (m141_cScale 2 s.V2) =
        m141_cMul (-(xb * ba), (xb + ba) / 2) Vs := by
      have hScale2 : m141_cScale 2 (m141_cMul (m141_bridgedTDenom xb ba) (m141_cScale 2 s.V2)) =
          m141_cScale 2 (m141_cMul (-(xb * ba), (xb + ba) / 2) Vs) := by
        rw [← m141_cScale_cMul_right, m141_cScale_cScale]
        have h22 : (2 : F) * 2 = 4 := m141_sq_two
        rw [h22, hFourV2, m141_cMul_sub, m141_cMul_add]
        have hTermV3 : m141_cMul (m141_bridgedTDenom xb ba) (m141_cScale 2 s.V3) =
            m141_cMul (-(xb * ba), xb) Vs := by
          dsimp only [m141_bridgedTDenom]
          rw [m141_cMul_comm (1, xb) (1, ba), m141_cMul_assoc, hV3Eq, ← m141_cMul_assoc]
          have hProd : m141_cMul (1, ba) (0, xb) = (-(xb * ba), xb) := by
            apply m141_pair_ext
            · dsimp only [m141_cMul]
              rw [mul_zero, m141_zero_sub, mul_comm ba xb]
            · dsimp only [m141_cMul]
              rw [one_mul, mul_zero, add_zero]
          rw [hProd]
        have hTermDiff : m141_cMul (m141_bridgedTDenom xb ba) (m141_cScale 2 (m141_cSub s.V1 s.V2)) =
            m141_cMul (1, xb) Vs := by
          dsimp only [m141_bridgedTDenom]
          rw [m141_cMul_assoc, hDiffEq]
        rw [hTermV3, hTermDiff, ← m141_add_cMul, ← m141_sub_cMul, ← m141_cScale_cMul_left]
        have hCoeff : m141_cSub (m141_cAdd (m141_bridgedTDenom xb ba) (-(xb * ba), xb)) (1, xb) =
            m141_cScale 2 (-(xb * ba), (xb + ba) / 2) := by
          apply m141_pair_ext
          · dsimp only [m141_bridgedTDenom, m141_cMul, m141_cAdd, m141_cSub, m141_cScale]
            rw [mul_one, m141_two_mul]
            rw [sub_eq_add_neg ((1 - xb * ba) + -(xb * ba)) 1, sub_eq_add_neg 1 (xb * ba)]
            rw [add_assoc 1 (-(xb * ba)) (-(xb * ba))]
            rw [add_comm (1 + (-(xb * ba) + -(xb * ba))) (-1)]
            rw [← add_assoc (-1) 1 _, neg_add_cancel, zero_add]
          · dsimp only [m141_bridgedTDenom, m141_cMul, m141_cAdd, m141_cSub, m141_cScale]
            rw [one_mul, mul_one, add_sub_cancel, add_comm ba xb]
            exact (mul_div_cancel_left (xb + ba) two_ne_zero).symm
        rw [hCoeff]
      have hHalf := congrArg (m141_cScale (1 / 2)) hScale2
      rw [m141_cScale_cScale, m141_cScale_cScale, div_mul_cancel 1 two_ne_zero, m141_cScale_one, m141_cScale_one] at hHalf
      exact hHalf
    have hDRefl : m141_cMul (m141_bridgedTDenom xb ba) (m141_cSub (m141_cScale 2 s.V1) Vs) =
        m141_cMul (0, (xb - ba) / 2) Vs := by
      have hTwoDiff : m141_cScale 2 (m141_cSub s.V3 s.V2) =
          m141_cSub (m141_cScale 2 s.V3) (m141_cScale 2 s.V2) := m141_cScale_sub 2 s.V3 s.V2
      rw [hSensor, hTwoDiff, m141_cMul_sub, hDV2]
      have hTermV3 : m141_cMul (m141_bridgedTDenom xb ba) (m141_cScale 2 s.V3) =
          m141_cMul (-(xb * ba), xb) Vs := by
        dsimp only [m141_bridgedTDenom]
        rw [m141_cMul_comm (1, xb) (1, ba), m141_cMul_assoc, hV3Eq, ← m141_cMul_assoc]
        have hProd : m141_cMul (1, ba) (0, xb) = (-(xb * ba), xb) := by
          apply m141_pair_ext
          · dsimp only [m141_cMul]
            rw [mul_zero, m141_zero_sub, mul_comm ba xb]
          · dsimp only [m141_cMul]
            rw [one_mul, mul_zero, add_zero]
        rw [hProd]
      rw [hTermV3, ← m141_sub_cMul]
      have hCoeff : m141_cSub (-(xb * ba), xb) (-(xb * ba), (xb + ba) / 2) = (0, (xb - ba) / 2) := by
        apply m141_pair_ext
        · dsimp only [m141_cSub]
          exact sub_self (-(xb * ba))
        · dsimp only [m141_cSub]
          apply eq_of_mul_right_cancel two_ne_zero
          rw [sub_mul, div_mul_cancel (xb + ba) two_ne_zero, div_mul_cancel (xb - ba) two_ne_zero]
          rw [m141_mul_two xb]
          rw [sub_eq_add_neg (xb + xb) (xb + ba), neg_add, add_add_add_comm]
          rw [add_neg_cancel, zero_add, ← sub_eq_add_neg]
      rw [hCoeff]
    refine ⟨hSensor, ?_⟩
    intro hVsNe
    have hS11_s : m141_cDiv (m141_cSub (m141_cScale 2 s.V1) Vs) Vs = m141_bridgedTS11Gen xb ba := by
      apply Eq.symm
      apply (m141_eq_cDiv_iff hVsNe).mpr
      dsimp only [m141_bridgedTS11Gen]
      have hDivEq : m141_cSub (m141_cScale 2 s.V1) Vs =
          m141_cDiv (m141_cMul (0, (xb - ba) / 2) Vs) (m141_bridgedTDenom xb ba) := by
        apply (m141_eq_cDiv_iff hDne).mpr
        rw [m141_cMul_comm]
        exact hDRefl
      rw [hDivEq]
      dsimp only [m141_cDiv]
      rw [m141_cMul_assoc, m141_cMul_comm (m141_cInv (m141_bridgedTDenom xb ba)) Vs, ← m141_cMul_assoc]
    have hS21_s : m141_cDiv (m141_cScale 2 s.V2) Vs = m141_bridgedTS21Gen xb ba := by
      apply Eq.symm
      apply (m141_eq_cDiv_iff hVsNe).mpr
      dsimp only [m141_bridgedTS21Gen]
      have hDivEq : m141_cScale 2 s.V2 =
          m141_cDiv (m141_cMul (-(xb * ba), (xb + ba) / 2) Vs) (m141_bridgedTDenom xb ba) := by
        apply (m141_eq_cDiv_iff hDne).mpr
        rw [m141_cMul_comm]
        exact hDV2
      rw [hDivEq]
      dsimp only [m141_cDiv]
      rw [m141_cMul_assoc, m141_cMul_comm (m141_cInv (m141_bridgedTDenom xb ba)) Vs, ← m141_cMul_assoc]
    exact ⟨hS11_s, hS21_s⟩

  exact ⟨hExist, hS11Norm, hUnique⟩

-- Private matched single-cell port lemma (drives Theorems 6, 7, 8, 10, 11)
private theorem m141_bridged_t_cell_port_matched {F : Type u} [OrderedField F]
    {R0 : F} (x : F) {s : m141_BridgedTState F}
    (hR0 : (0 : F) < R0)
    (hCell : m141_IsBridgedTCellPort R0 x s)
    (hLoad : s.V2 = m141_cScale R0 s.IL) :
    s.V3 = s.V2 ∧
    s.I32 = (0, 0) ∧
    s.V1 = m141_cScale R0 s.I1 ∧
    s.V2 = m141_cMul (m141_absorptiveNotchS21 x) s.V1 ∧
    m141_cSub s.V1 s.V3 = m141_cDiv s.V1 (1, x) := by
  have hR0ne : R0 ≠ 0 := ne_of_gt hR0
  have h1x : m141_normSq (1, x) ≠ 0 := m141_normSq_one_x_ne_zero x
  have hR0Ia : m141_cScale R0 s.Ia = m141_cMul (0, x) (m141_cSub s.V1 s.V2) := by
    rw [hCell.bridge_ohm, ← m141_cScale_cMul_left]
    have hSc : m141_cScale R0 (0, x / R0) = (0, x) := by
      apply m141_pair_ext
      · exact mul_zero R0
      · dsimp only [m141_cScale]
        exact mul_div_cancel_left x hR0ne
    rw [hSc]
  have hNode2 : m141_cAdd (m141_cSub s.V3 s.V2) (m141_cMul (0, x) (m141_cSub s.V1 s.V2)) = s.V2 := by
    calc
      m141_cAdd (m141_cSub s.V3 s.V2) (m141_cMul (0, x) (m141_cSub s.V1 s.V2))
        = m141_cAdd (m141_cScale R0 s.I32) (m141_cScale R0 s.Ia) := by
            rw [hCell.arm32_ohm, hR0Ia]
      _ = m141_cScale R0 (m141_cAdd s.I32 s.Ia) := (m141_cScale_add R0 s.I32 s.Ia).symm
      _ = m141_cScale R0 s.IL := by rw [hCell.kcl_node2]
      _ = s.V2 := hLoad.symm
  have hSubHelper : ∀ (A J B : F), A + J = B → J = B - A := by
    intro A J B hAJ
    calc
      J = (A + J) - A := by rw [add_comm A J, add_sub_cancel]
      _ = B - A := by rw [hAJ]
  have hJx : m141_cMul (0, x) (m141_cSub s.V1 s.V2) = m141_cSub s.V2 (m141_cSub s.V3 s.V2) :=
    m141_pair_ext
      (hSubHelper _ _ _ (congrArg Prod.fst hNode2))
      (hSubHelper _ _ _ (congrArg Prod.snd hNode2))
  have hNode3 : s.V3 = m141_cMul (0, x) (m141_cSub (m141_cSub s.V1 s.V3) (m141_cSub s.V3 s.V2)) := by
    have h3 : m141_cSub s.V1 s.V3 = m141_cAdd (m141_cSub s.V3 s.V2) (m141_cScale R0 s.Ib) := by
      rw [hCell.arm13_ohm, hCell.kcl_node3, m141_cScale_add, ← hCell.arm32_ohm]
    have hIbR0 : m141_cScale R0 s.Ib = m141_cSub (m141_cSub s.V1 s.V3) (m141_cSub s.V3 s.V2) :=
      m141_pair_ext
        (hSubHelper _ _ _ (congrArg Prod.fst h3).symm)
        (hSubHelper _ _ _ (congrArg Prod.snd h3).symm)
    have hCoeff : (0, R0 * x) = m141_cScale R0 (0, x) := by
      apply m141_pair_ext
      · exact (mul_zero R0).symm
      · rfl
    calc
      s.V3 = m141_cMul (0, R0 * x) s.Ib := hCell.shunt_ohm
      _ = m141_cMul (m141_cScale R0 (0, x)) s.Ib := by rw [hCoeff]
      _ = m141_cScale R0 (m141_cMul (0, x) s.Ib) := m141_cScale_cMul_left R0 _ _
      _ = m141_cMul (0, x) (m141_cScale R0 s.Ib) := (m141_cScale_cMul_right R0 _ _).symm
      _ = m141_cMul (0, x) (m141_cSub (m141_cSub s.V1 s.V3) (m141_cSub s.V3 s.V2)) := by rw [hIbR0]
  have hRewriteDiff : m141_cSub (m141_cSub s.V1 s.V3) (m141_cSub s.V3 s.V2) =
      m141_cSub (m141_cSub s.V1 s.V2) (m141_cScale 2 (m141_cSub s.V3 s.V2)) := by
    have hComp : ∀ (v1 v2 v3 : F), (v1 - v3) - (v3 - v2) = (v1 - v2) - 2 * (v3 - v2) := by
      intro v1 v2 v3
      rw [m141_two_mul (v3 - v2)]
      rw [sub_eq_add_neg (v1 - v2) ((v3 - v2) + (v3 - v2)), neg_add]
      rw [← add_assoc (v1 - v2) (-(v3 - v2)) (-(v3 - v2))]
      have hStep2 : (v1 - v2) + -(v3 - v2) = v1 - v3 := by
        rw [neg_sub v3 v2]
        exact sub_add_sub_cancel v1 v2 v3
      rw [hStep2, ← sub_eq_add_neg]
    exact m141_pair_ext (hComp s.V1.1 s.V2.1 s.V3.1) (hComp s.V1.2 s.V2.2 s.V3.2)
  have hZeroMulD : m141_cMul (2, 2 * x) (m141_cSub s.V3 s.V2) = (0, 0) := by
    rw [hRewriteDiff, m141_cMul_sub, hJx] at hNode3
    have hTwoJx : m141_cMul (0, x) (m141_cScale 2 (m141_cSub s.V3 s.V2)) =
        m141_cMul (0, 2 * x) (m141_cSub s.V3 s.V2) := by
      rw [m141_cScale_cMul_right, ← m141_cScale_cMul_left]
      have hSc : m141_cScale 2 (0, x) = (0, 2 * x) := by
        apply m141_pair_ext
        · exact mul_zero 2
        · rfl
      rw [hSc]
    rw [hTwoJx] at hNode3
    have hSplit2 : ((2 : F), 2 * x) = m141_cAdd (2, 0) (0, 2 * x) := by
      apply m141_pair_ext
      · exact (add_zero 2).symm
      · exact (zero_add (2 * x)).symm
    rw [hSplit2, m141_add_cMul, ← m141_cScale_eq_cMul]
    have hCompClean : ∀ (v2 v3 q : F), v3 = (v2 - (v3 - v2)) - q → 2 * (v3 - v2) + q = 0 := by
      intro v2 v3 q hv3
      have hAddQ : v3 + q = v2 - (v3 - v2) := by
        calc
          v3 + q = ((v2 - (v3 - v2)) - q) + q := by rw [← hv3]
          _ = v2 - (v3 - v2) := sub_add_cancel _ q
      have hCheck : (v2 - (v3 - v2)) + 2 * (v3 - v2) = v3 := by
        rw [m141_two_mul (v3 - v2), ← add_assoc (v2 - (v3 - v2)) (v3 - v2) (v3 - v2)]
        rw [sub_add_cancel, add_comm v2 (v3 - v2), sub_add_cancel]
      apply add_left_cancel (a := v3)
      rw [add_zero, ← add_assoc v3 (2 * (v3 - v2)) q]
      rw [add_comm v3 (2 * (v3 - v2)), add_assoc (2 * (v3 - v2)) v3 q, hAddQ]
      rw [add_comm (2 * (v3 - v2)) (v2 - (v3 - v2)), hCheck]
    exact m141_pair_ext
      (hCompClean s.V2.1 s.V3.1 ((m141_cMul (0, 2 * x) (m141_cSub s.V3 s.V2)).1) (congrArg Prod.fst hNode3))
      (hCompClean s.V2.2 s.V3.2 ((m141_cMul (0, 2 * x) (m141_cSub s.V3 s.V2)).2) (congrArg Prod.snd hNode3))
  have h22x_ne : m141_normSq (2, 2 * x) ≠ 0 := by
    dsimp only [m141_normSq]
    exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero two_ne_zero) (sq_nonneg (2 * x)))
  have hV3subV2 : m141_cSub s.V3 s.V2 = (0, 0) := by
    have hInv := congrArg (m141_cMul (m141_cInv (2, 2 * x))) hZeroMulD
    rw [← m141_cMul_assoc, m141_cInv_cMul h22x_ne, m141_one_cMul, m141_cMul_zero] at hInv
    exact hInv
  have hV3eqV2 : s.V3 = s.V2 := m141_cSub_eq_zero_iff.mp hV3subV2
  have hI32_zero : s.I32 = (0, 0) := by
    have hArm := hCell.arm32_ohm
    rw [hV3subV2] at hArm
    have hSc := congrArg (m141_cScale (1 / R0)) hArm
    rw [m141_cScale_zero_vec, m141_cScale_cScale, div_mul_cancel 1 hR0ne, m141_cScale_one] at hSc
    exact hSc.symm
  have hJxV2 : m141_cMul (0, x) (m141_cSub s.V1 s.V2) = s.V2 := by
    rw [hV3subV2] at hJx
    apply m141_pair_ext
    · have p1 := congrArg Prod.fst hJx
      dsimp only [m141_cSub] at p1 ⊢
      rw [sub_zero] at p1
      exact p1
    · have p2 := congrArg Prod.snd hJx
      dsimp only [m141_cSub] at p2 ⊢
      rw [sub_zero] at p2
      exact p2
  have hOneXV1 : m141_cMul (1, x) (m141_cSub s.V1 s.V2) = s.V1 := by
    have hSplit : ((1 : F), x) = m141_cAdd (1, 0) (0, x) := by
      apply m141_pair_ext
      · exact (add_zero 1).symm
      · exact (zero_add x).symm
    rw [hSplit, m141_add_cMul, m141_one_cMul, hJxV2]
    apply m141_pair_ext
    · exact sub_add_cancel s.V1.1 s.V2.1
    · exact sub_add_cancel s.V1.2 s.V2.2
  have hV1SubV3 : m141_cSub s.V1 s.V3 = m141_cDiv s.V1 (1, x) := by
    rw [hV3eqV2]
    apply (m141_eq_cDiv_iff h1x).mpr
    rw [m141_cMul_comm]
    exact hOneXV1
  have hZinMatch : s.V1 = m141_cScale R0 s.I1 := by
    rw [hCell.kcl_node1, m141_cScale_add, ← hCell.arm13_ohm, hR0Ia, hV3eqV2, hJxV2]
    apply m141_pair_ext
    · exact (sub_add_cancel s.V1.1 s.V2.1).symm
    · exact (sub_add_cancel s.V1.2 s.V2.2).symm
  have hV2Transfer : s.V2 = m141_cMul (m141_absorptiveNotchS21 x) s.V1 := by
    dsimp only [m141_absorptiveNotchS21]
    rw [← hOneXV1, ← m141_cMul_assoc, m141_cDiv_mul_cancel (0, x) h1x]
    exact hJxV2.symm
  exact ⟨hV3eqV2, hI32_zero, hZinMatch, hV2Transfer, hV1SubV3⟩

-- Private port-swap duality lemma (`1 <-> 2`) mapping reverse Port-2 drive to forward Port-1 drive
private theorem m141_swap_reverse_to_forward {F : Type u} [OrderedField F]
    {R0 xb ba : F} {Vs : F × F} {r : m141_BridgedTState F}
    (hr : m141_IsBridgedTReverseSolution R0 xb ba Vs r) :
    m141_IsBridgedTSolution R0 xb ba Vs (m141_swapPortsBridgedT r) := by
  dsimp only [m141_swapPortsBridgedT]
  have hNegScale : ∀ (W : F × F), m141_cScale R0 (m141_cNeg W) = m141_cNeg (m141_cScale R0 W) := by
    intro W
    apply m141_pair_ext
    · exact mul_neg R0 W.1
    · exact mul_neg R0 W.2
  have hNegSub : ∀ (A B : F × F), m141_cSub B A = m141_cNeg (m141_cSub A B) := by
    intro A B
    apply m141_pair_ext
    · exact (neg_sub A.1 B.1).symm
    · exact (neg_sub A.2 B.2).symm
  have hArm13 : m141_cSub r.V2 r.V3 = m141_cScale R0 (m141_cNeg r.I32) := by
    rw [hNegSub r.V3 r.V2, hNegScale, hr.arm32_ohm]
  have hArm32 : m141_cSub r.V3 r.V1 = m141_cScale R0 (m141_cNeg r.I13) := by
    rw [hNegSub r.V1 r.V3, hNegScale, hr.arm13_ohm]
  have hBridge : m141_cNeg r.Ia = m141_cMul (0, ba / R0) (m141_cSub r.V2 r.V1) := by
    rw [hr.bridge_ohm, hNegSub r.V1 r.V2]
    apply m141_pair_ext
    · dsimp only [m141_cNeg, m141_cMul]
      rw [zero_mul, zero_mul, m141_zero_sub, m141_zero_sub, mul_neg, neg_neg]
    · dsimp only [m141_cNeg, m141_cMul]
      rw [zero_mul, zero_mul, zero_add, zero_add, mul_neg]
  have hK1 : r.IL = m141_cAdd (m141_cNeg r.I32) (m141_cNeg r.Ia) := by
    rw [hr.kcl_node2]
    apply m141_pair_ext
    · exact neg_add r.I32.1 r.Ia.1
    · exact neg_add r.I32.2 r.Ia.2
  have hK2 : m141_cAdd (m141_cNeg r.I13) (m141_cNeg r.Ia) = r.I1 := by
    have hN1 := hr.kcl_node1
    have hComp : ∀ (i1 i13 ia : F), i1 + i13 = -ia → (-i13) + (-ia) = i1 := by
      intro i1 i13 ia h
      rw [← h, add_comm (-i13) (i1 + i13), add_assoc i1 i13 (-i13), add_neg_cancel, add_zero]
    exact m141_pair_ext
      (hComp r.I1.1 r.I13.1 r.Ia.1 (congrArg Prod.fst hN1))
      (hComp r.I1.2 r.I13.2 r.Ia.2 (congrArg Prod.snd hN1))
  have hK3 : m141_cNeg r.I32 = m141_cAdd (m141_cNeg r.I13) r.Ib := by
    have hN3 := hr.kcl_node3
    have hComp : ∀ (i13 i32 ib : F), i13 = i32 + ib → -i32 = (-i13) + ib := by
      intro i13 i32 ib h
      rw [h, neg_add, add_assoc (-i32) (-ib) ib, neg_add_cancel, add_zero]
    exact m141_pair_ext
      (hComp r.I13.1 r.I32.1 r.Ib.1 (congrArg Prod.fst hN3))
      (hComp r.I13.2 r.I32.2 r.Ib.2 (congrArg Prod.snd hN3))
  exact
    { source_ohm := hr.source2_ohm
      arm13_ohm  := hArm13
      arm32_ohm  := hArm32
      bridge_ohm := hBridge
      shunt_ohm  := hr.shunt_ohm
      load_ohm   := hr.load1_ohm
      kcl_node1  := hK1
      kcl_node2  := hK2
      kcl_node3  := hK3 }

-- ============================================================================
-- THEOREM 6: SYMMETRIC REFLECTIONLESS ABSORPTIVE NOTCH ALL-FREQUENCY ZERO S11/S22
-- ============================================================================
theorem m141_symmetric_reflectionless_absorptive_notch_all_freq_zero_s11
    {F : Type u} [OrderedField F]
    {R0 w Ls Cs Lp Cp : F} (x : F) (Vs : F × F)
    (hR0 : (0 : F) < R0) (hw : w ≠ 0) (hCs : Cs ≠ 0)
    (hZobelL : Ls = sq R0 * Cp) (hZobelC : Lp = sq R0 * Cs) :
    (w * Ls - 1 / (w * Cs)) / R0 = R0 * (w * Cp - 1 / (w * Lp)) ∧
    m141_bridgedTS11Gen x x = (0, 0) ∧
    m141_normSq (m141_bridgedTS11Gen x x) = 0 ∧
    m141_bridgedTS21Gen x x = m141_absorptiveNotchS21 x ∧
    m141_normSq (m141_absorptiveNotchS21 x) = sq x / (1 + sq x) ∧
    (∀ (s : m141_BridgedTState F), m141_IsBridgedTSolution R0 x x Vs s →
      s.V3 = s.V2 ∧
      s.I32 = (0, 0) ∧
      s.V1 = m141_cMul (R0, 0) s.I1 ∧
      m141_cSub (m141_cScale 2 s.V1) Vs = (0, 0)) ∧
    (∀ (r : m141_BridgedTState F), m141_IsBridgedTReverseSolution R0 x x Vs r →
      m141_cSub (m141_cScale 2 r.V2) Vs = (0, 0) ∧
      (m141_normSq Vs ≠ 0 →
        m141_cDiv (m141_cSub (m141_cScale 2 r.V2) Vs) Vs = (0, 0) ∧
        m141_cDiv (m141_cScale 2 r.V1) Vs = m141_absorptiveNotchS21 x)) := by
  have hR0ne : R0 ≠ 0 := ne_of_gt hR0
  have h1x : m141_normSq (1, x) ≠ 0 := m141_normSq_one_x_ne_zero x
  have hDne : m141_normSq (m141_bridgedTDenom x x) ≠ 0 := m141_bridged_t_denom_ne_zero x x

  -- 1. Physical Zobel-Boucherot dual-resonator reactance-susceptance equivalence
  have hDualReact : (w * Ls - 1 / (w * Cs)) / R0 = R0 * (w * Cp - 1 / (w * Lp)) := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hR0ne).mpr
    rw [← mul_assoc R0 R0 _, mul_sub (R0 * R0) (w * Cp) (1 / (w * Lp)), hZobelL]
    have hTerm1 : w * (sq R0 * Cp) = (R0 * R0) * (w * Cp) := by
      dsimp only [sq]
      rw [← mul_assoc w (R0 * R0) Cp, mul_comm w (R0 * R0), mul_assoc]
    have hTerm2 : (R0 * R0) * (1 / (w * Lp)) = 1 / (w * Cs) := by
      have hwCs : w * Cs ≠ 0 := mul_ne_zero hw hCs
      have hwLp_eq : w * Lp = (R0 * R0) * (w * Cs) := by
        rw [hZobelC]
        dsimp only [sq]
        rw [← mul_assoc w (R0 * R0) Cs, mul_comm w (R0 * R0), mul_assoc]
      have hSqNe : R0 * R0 ≠ 0 := mul_ne_zero hR0ne hR0ne
      rw [m141_mul_div_assoc (R0 * R0) 1 (w * Lp), mul_one, hwLp_eq]
      have hOne : R0 * R0 = (R0 * R0) * 1 := (mul_one (R0 * R0)).symm
      calc
        (R0 * R0) / ((R0 * R0) * (w * Cs))
          = ((R0 * R0) * 1) / ((R0 * R0) * (w * Cs)) := by rw [← hOne]
        _ = 1 / (w * Cs) := m141_mul_div_mul_left 1 hSqNe hwCs
    rw [hTerm1, hTerm2]

  -- 2. All-frequency S11(x) = (0, 0) & S21(x) = (0, x) / (1, x)
  have hS11_zero : m141_bridgedTS11Gen x x = (0, 0) := by
    dsimp only [m141_bridgedTS11Gen]
    rw [sub_self x, m141_zero_div, m141_zero_cDiv]
  have hS11_norm : m141_normSq (m141_bridgedTS11Gen x x) = 0 := by
    rw [hS11_zero]
    dsimp only [m141_normSq]
    rw [m141_sq_zero, add_zero]
  have hS21_eq : m141_bridgedTS21Gen x x = m141_absorptiveNotchS21 x := by
    dsimp only [m141_bridgedTS21Gen, m141_absorptiveNotchS21]
    apply Eq.symm
    apply (m141_eq_cDiv_iff hDne).mpr
    dsimp only [m141_bridgedTDenom]
    rw [← m141_cMul_assoc, m141_cDiv_mul_cancel (0, x) h1x]
    apply m141_pair_ext
    · dsimp only [m141_cMul]
      rw [zero_mul, m141_zero_sub]
    · dsimp only [m141_cMul]
      rw [zero_mul, mul_one, zero_add, ← m141_mul_two x, mul_div_cancel_right x two_ne_zero]
  have hS21_norm : m141_normSq (m141_absorptiveNotchS21 x) = sq x / (1 + sq x) := by
    dsimp only [m141_absorptiveNotchS21]
    rw [m141_normSq_cDiv (0, x) h1x, m141_normSq_one_x_eq]
    dsimp only [m141_normSq]
    rw [m141_sq_zero, zero_add]

  -- 3. Forward raw KCL consequences
  have hFwd : ∀ (s : m141_BridgedTState F), m141_IsBridgedTSolution R0 x x Vs s →
      s.V3 = s.V2 ∧
      s.I32 = (0, 0) ∧
      s.V1 = m141_cMul (R0, 0) s.I1 ∧
      m141_cSub (m141_cScale 2 s.V1) Vs = (0, 0) := by
    intro s hs
    have hCell : m141_IsBridgedTCellPort R0 x s :=
      { arm13_ohm  := hs.arm13_ohm
        arm32_ohm  := hs.arm32_ohm
        bridge_ohm := hs.bridge_ohm
        shunt_ohm  := hs.shunt_ohm
        kcl_node1  := hs.kcl_node1
        kcl_node2  := hs.kcl_node2
        kcl_node3  := hs.kcl_node3 }
    have hM := m141_bridged_t_cell_port_matched x hR0 hCell hs.load_ohm
    have hZin : s.V1 = m141_cMul (R0, 0) s.I1 := by
      rw [hM.2.2.1, m141_cScale_eq_cMul]
    have hRefl0 : m141_cSub (m141_cScale 2 s.V1) Vs = (0, 0) := by
      have hSens := (m141_bridged_t_general_three_node_kcl_and_builtin_reflection_sensor x x Vs hR0).2.2 s hs
      rw [hSens.1, hM.1, m141_cSub_self, m141_cScale_zero_vec]
    exact ⟨hM.1, hM.2.1, hZin, hRefl0⟩

  -- 4. Reverse Port-2-driven KCL symmetry (`S22(x) = (0, 0)` and `S12(x) = S21(x)`)
  have hRev : ∀ (r : m141_BridgedTState F), m141_IsBridgedTReverseSolution R0 x x Vs r →
      m141_cSub (m141_cScale 2 r.V2) Vs = (0, 0) ∧
      (m141_normSq Vs ≠ 0 →
        m141_cDiv (m141_cSub (m141_cScale 2 r.V2) Vs) Vs = (0, 0) ∧
        m141_cDiv (m141_cScale 2 r.V1) Vs = m141_absorptiveNotchS21 x) := by
    intro r hr
    have hs := m141_swap_reverse_to_forward hr
    have hF := hFwd (m141_swapPortsBridgedT r) hs
    have hReflRev : m141_cSub (m141_cScale 2 r.V2) Vs = (0, 0) := hF.2.2.2
    refine ⟨hReflRev, ?_⟩
    intro hVsNe
    have hS22 : m141_cDiv (m141_cSub (m141_cScale 2 r.V2) Vs) Vs = (0, 0) := by
      rw [hReflRev, m141_zero_cDiv]
    have hGen := (m141_bridged_t_general_three_node_kcl_and_builtin_reflection_sensor x x Vs hR0).2.2
      (m141_swapPortsBridgedT r) hs
    have hS12 : m141_cDiv (m141_cScale 2 r.V1) Vs = m141_absorptiveNotchS21 x := by
      have h2 := (hGen.2 hVsNe).2
      dsimp only [m141_swapPortsBridgedT] at h2
      rw [h2, hS21_eq]
    exact ⟨hS22, hS12⟩

  exact ⟨hDualReact, hS11_zero, hS11_norm, hS21_eq, hS21_norm, hFwd, hRev⟩

-- ============================================================================
-- THEOREM 7: RESONANCE COMPLETE NULL, 100% SILENT DUMP & PASSBAND TRANSPARENCY
-- ============================================================================
theorem m141_absorptive_notch_resonance_complete_null_and_silent_dump
    {F : Type u} [OrderedField F]
    {R0 : F} (Vs : F × F) (hR0 : (0 : F) < R0) :
    m141_bridgedTS11Gen (0 : F) 0 = (0, 0) ∧
    m141_absorptiveNotchS21 (0 : F) = (0, 0) ∧
    m141_normSq (m141_absorptiveNotchS21 (0 : F)) = 0 ∧
    m141_absorptiveDumpNorm (0 : F) = 1 ∧
    (∀ (s : m141_BridgedTState F), m141_IsBridgedTSolution R0 0 0 Vs s →
      s.V2 = (0, 0) ∧
      s.V3 = (0, 0) ∧
      m141_activePower (m141_cSub s.V3 s.V2) s.I32 = 0 ∧
      m141_activePower (m141_cSub s.V1 s.V3) s.I13 = m141_activePower s.V1 s.I1) ∧
    (∀ (x : F), x ≠ 0 →
      1 - m141_normSq (m141_absorptiveNotchS21 x) = m141_absorptiveDumpNorm x ∧
      (0 : F) < m141_absorptiveDumpNorm x ∧
      m141_absorptiveDumpNorm x < 1 / sq x ∧
      m141_normSq (m141_absorptiveNotchS21 x) ≤ 1) ∧
    (∀ (x eps : F), (0 : F) < eps → 1 / eps < sq x →
      m141_absorptiveDumpNorm x < eps ∧
      1 - eps < m141_normSq (m141_absorptiveNotchS21 x)) := by
  have hS11_0 : m141_bridgedTS11Gen (0 : F) 0 = (0, 0) := by
    dsimp only [m141_bridgedTS11Gen]
    rw [sub_self, m141_zero_div, m141_zero_cDiv]
  have hS21_0 : m141_absorptiveNotchS21 (0 : F) = (0, 0) := by
    dsimp only [m141_absorptiveNotchS21]
    exact m141_zero_cDiv (1, 0)
  have hS21_norm0 : m141_normSq (m141_absorptiveNotchS21 (0 : F)) = 0 := by
    rw [hS21_0]
    dsimp only [m141_normSq]
    rw [m141_sq_zero, add_zero]
  have hDump0 : m141_absorptiveDumpNorm (0 : F) = 1 := by
    dsimp only [m141_absorptiveDumpNorm]
    rw [m141_sq_zero, add_zero]
    exact m141_div_self (ne_of_gt OrderedField.zero_lt_one)

  have hResState : ∀ (s : m141_BridgedTState F), m141_IsBridgedTSolution R0 0 0 Vs s →
      s.V2 = (0, 0) ∧
      s.V3 = (0, 0) ∧
      m141_activePower (m141_cSub s.V3 s.V2) s.I32 = 0 ∧
      m141_activePower (m141_cSub s.V1 s.V3) s.I13 = m141_activePower s.V1 s.I1 := by
    intro s hs
    have hCell : m141_IsBridgedTCellPort R0 0 s :=
      { arm13_ohm  := hs.arm13_ohm
        arm32_ohm  := hs.arm32_ohm
        bridge_ohm := hs.bridge_ohm
        shunt_ohm  := hs.shunt_ohm
        kcl_node1  := hs.kcl_node1
        kcl_node2  := hs.kcl_node2
        kcl_node3  := hs.kcl_node3 }
    have hM := m141_bridged_t_cell_port_matched 0 hR0 hCell hs.load_ohm
    have hV2_0 : s.V2 = (0, 0) := by
      rw [hM.2.2.2.1, hS21_0, m141_zero_cMul]
    have hV3_0 : s.V3 = (0, 0) := by
      rw [hM.1, hV2_0]
    have hP32_0 : m141_activePower (m141_cSub s.V3 s.V2) s.I32 = 0 := by
      rw [hM.2.1]
      dsimp only [m141_activePower, m141_cConj, m141_cMul]
      rw [mul_zero, neg_zero, mul_zero, sub_zero]
    have hV1Sub0 : m141_cSub s.V1 s.V3 = s.V1 := by
      rw [hV3_0]
      apply m141_pair_ext
      · exact sub_zero s.V1.1
      · exact sub_zero s.V1.2
    have hIa_0 : s.Ia = (0, 0) := by
      rw [hs.bridge_ohm, m141_zero_div, m141_zero_cMul]
    have hI1eqI13 : s.I1 = s.I13 := by
      rw [hs.kcl_node1, hIa_0]
      apply m141_pair_ext
      · exact add_zero s.I13.1
      · exact add_zero s.I13.2
    have hP13 : m141_activePower (m141_cSub s.V1 s.V3) s.I13 = m141_activePower s.V1 s.I1 := by
      rw [hV1Sub0, hI1eqI13]
    exact ⟨hV2_0, hV3_0, hP32_0, hP13⟩

  have hCompIdent : ∀ (x : F), 1 - m141_normSq (m141_absorptiveNotchS21 x) = m141_absorptiveDumpNorm x := by
    intro x
    have h1x : m141_normSq (1, x) ≠ 0 := m141_normSq_one_x_ne_zero x
    dsimp only [m141_absorptiveNotchS21, m141_absorptiveDumpNorm]
    rw [m141_normSq_cDiv (0, x) h1x, m141_normSq_one_x_eq]
    dsimp only [m141_normSq]
    rw [m141_sq_zero, zero_add]
    have hOneDiv : (1 : F) = (1 + sq x) / (1 + sq x) := (m141_div_self (m141_one_add_sq_ne_zero x)).symm
    calc
      1 - sq x / (1 + sq x)
        = (1 + sq x) / (1 + sq x) - sq x / (1 + sq x) := by
            -- rewrite only the leading 1 by adding & subtracting:
            apply add_right_cancel (c := sq x / (1 + sq x))
            rw [sub_add_cancel, sub_add_cancel, ← hOneDiv]
      _ = ((1 + sq x) - sq x) / (1 + sq x) := m141_sub_div_same (1 + sq x) (sq x)
      _ = 1 / (1 + sq x) := by rw [add_sub_cancel]

  have hFar : ∀ (x : F), x ≠ 0 →
      1 - m141_normSq (m141_absorptiveNotchS21 x) = m141_absorptiveDumpNorm x ∧
      (0 : F) < m141_absorptiveDumpNorm x ∧
      m141_absorptiveDumpNorm x < 1 / sq x ∧
      m141_normSq (m141_absorptiveNotchS21 x) ≤ 1 := by
    intro x hx
    have hSqPos : (0 : F) < sq x := sq_pos_of_ne_zero hx
    have h1xPos : (0 : F) < 1 + sq x := m141_one_add_sq_pos x
    have hDumpPos : (0 : F) < m141_absorptiveDumpNorm x :=
      div_pos OrderedField.zero_lt_one h1xPos
    have hLtInv : m141_absorptiveDumpNorm x < 1 / sq x := by
      dsimp only [m141_absorptiveDumpNorm]
      have hLtDen : sq x < 1 + sq x := by
        apply lt_of_sub_pos
        rw [add_sub_cancel]
        exact OrderedField.zero_lt_one
      have hStep := mul_lt_mul_of_pos_right hLtDen (inv_pos (OrderedField.mul_pos hSqPos h1xPos))
      have hL : sq x * inv (sq x * (1 + sq x)) = 1 / (1 + sq x) := by
        rw [← div_eq_mul_inv]
        have hOne : sq x = sq x * 1 := (mul_one (sq x)).symm
        calc
          sq x / (sq x * (1 + sq x))
            = (sq x * 1) / (sq x * (1 + sq x)) := by rw [← hOne]
          _ = 1 / (1 + sq x) := m141_mul_div_mul_left 1 (ne_of_gt hSqPos) (ne_of_gt h1xPos)
      have hR : (1 + sq x) * inv (sq x * (1 + sq x)) = 1 / sq x := by
        rw [← div_eq_mul_inv, mul_comm (sq x) (1 + sq x)]
        have hOne : 1 + sq x = (1 + sq x) * 1 := (mul_one (1 + sq x)).symm
        calc
          (1 + sq x) / ((1 + sq x) * sq x)
            = ((1 + sq x) * 1) / ((1 + sq x) * sq x) := by rw [← hOne]
          _ = 1 / sq x := m141_mul_div_mul_left 1 (ne_of_gt h1xPos) (ne_of_gt hSqPos)
      rw [hL, hR] at hStep
      exact hStep
    have hLeOne : m141_normSq (m141_absorptiveNotchS21 x) ≤ 1 := by
      apply hyst_sub_nonneg_iff.mp
      rw [hCompIdent x]
      exact le_of_lt hDumpPos
    exact ⟨hCompIdent x, hDumpPos, hLtInv, hLeOne⟩

  have hEps : ∀ (x eps : F), (0 : F) < eps → 1 / eps < sq x →
      m141_absorptiveDumpNorm x < eps ∧
      1 - eps < m141_normSq (m141_absorptiveNotchS21 x) := by
    intro x eps heps hBig
    have h1xPos : (0 : F) < 1 + sq x := m141_one_add_sq_pos x
    have h1ltSqEps : (1 : F) < sq x * eps := by
      have hMul := mul_lt_mul_of_pos_right hBig heps
      rw [div_mul_cancel 1 (ne_of_gt heps)] at hMul
      exact hMul
    have h1ltTot : (1 : F) < (1 + sq x) * eps := by
      apply lt_of_sub_pos
      rw [add_mul, one_mul]
      have hSub : (eps + sq x * eps) - 1 = eps + (sq x * eps - 1) := by
        rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
      rw [hSub]
      exact add_pos heps (sub_pos_of_lt h1ltSqEps)
    have hDumpLt : m141_absorptiveDumpNorm x < eps := by
      dsimp only [m141_absorptiveDumpNorm]
      have hDiv := mul_lt_mul_of_pos_right h1ltTot (inv_pos h1xPos)
      rw [← div_eq_mul_inv 1 (1 + sq x), ← div_eq_mul_inv ((1 + sq x) * eps) (1 + sq x)] at hDiv
      rw [mul_comm (1 + sq x) eps, mul_div_cancel_right eps (ne_of_gt h1xPos)] at hDiv
      exact hDiv
    have hS21Gt : 1 - eps < m141_normSq (m141_absorptiveNotchS21 x) := by
      apply lt_of_sub_pos
      have hSub : m141_normSq (m141_absorptiveNotchS21 x) - (1 - eps) =
          eps - (1 - m141_normSq (m141_absorptiveNotchS21 x)) := by
        rw [sub_eq_add_neg _ (1 - eps), sub_eq_add_neg 1 eps, neg_add, neg_neg]
        rw [add_comm (m141_normSq (m141_absorptiveNotchS21 x)) (-1 + eps)]
        rw [add_comm (-1) eps, add_assoc eps (-1) _]
        rw [sub_eq_add_neg eps _, sub_eq_add_neg 1 _, neg_add, neg_neg]
      rw [hSub, hCompIdent x]
      exact sub_pos_of_lt hDumpLt
    exact ⟨hDumpLt, hS21Gt⟩

  exact ⟨hS11_0, hS21_0, hS21_norm0, hDump0, hResState, hFar, hEps⟩

-- ============================================================================
-- THEOREM 8: ALL-FREQUENCY ABSORPTIVE-UNITARY POWER CONSERVATION & DIPLEXER DUALITY
-- ============================================================================
theorem m141_absorptive_unitary_power_conservation_all_frequencies
    {F : Type u} [OrderedField F]
    {R0 : F} (x : F) (Vs : F × F) (hR0 : (0 : F) < R0) :
    m141_normSq (m141_bridgedTS11Gen x x) +
      m141_normSq (m141_absorptiveNotchS21 x) +
      m141_absorptiveDumpNorm x = 1 ∧
    m141_absorptiveDumpNorm x = m141_diplexerPLP_norm x ∧
    m141_normSq (m141_absorptiveNotchS21 x) = m141_diplexerPHP_norm x ∧
    (∀ (s : m141_BridgedTState F), m141_IsBridgedTSolution R0 x x Vs s →
      let Pin := m141_normSq Vs / (4 * R0)
      m141_activePower (m141_cSub s.V1 s.V2) s.Ia = 0 ∧
      m141_activePower s.V3 s.Ib = 0 ∧
      m141_activePower (m141_cSub s.V3 s.V2) s.I32 = 0 ∧
      m141_activePower s.V1 s.I1 = Pin ∧
      m141_activePower (m141_cSub s.V1 s.V3) s.I13 = Pin * m141_absorptiveDumpNorm x ∧
      m141_activePower s.V2 s.IL = Pin * m141_normSq (m141_absorptiveNotchS21 x) ∧
      ((m141_activePower (m141_cSub s.V1 s.V3) s.I13 +
        m141_activePower (m141_cSub s.V3 s.V2) s.I32) +
       (m141_activePower (m141_cSub s.V1 s.V2) s.Ia +
        m141_activePower s.V3 s.Ib)) +
      m141_activePower s.V2 s.IL = m141_activePower s.V1 s.I1) := by
  have hR0ne : R0 ≠ 0 := ne_of_gt hR0
  have h1x : m141_normSq (1, x) ≠ 0 := m141_normSq_one_x_ne_zero x
  have h1xScalar : 1 + sq x ≠ 0 := m141_one_add_sq_ne_zero x
  have hS11_norm : m141_normSq (m141_bridgedTS11Gen x x) = 0 := by
    dsimp only [m141_bridgedTS11Gen]
    rw [sub_self x, m141_zero_div, m141_zero_cDiv]
    dsimp only [m141_normSq]
    rw [m141_sq_zero, add_zero]
  have hS21_norm : m141_normSq (m141_absorptiveNotchS21 x) = sq x / (1 + sq x) := by
    dsimp only [m141_absorptiveNotchS21]
    rw [m141_normSq_cDiv (0, x) h1x, m141_normSq_one_x_eq]
    dsimp only [m141_normSq]
    rw [m141_sq_zero, zero_add]
  have hUnitaryAbs : m141_normSq (m141_bridgedTS11Gen x x) +
      m141_normSq (m141_absorptiveNotchS21 x) +
      m141_absorptiveDumpNorm x = 1 := by
    rw [hS11_norm, zero_add, hS21_norm]
    dsimp only [m141_absorptiveDumpNorm]
    rw [m141_add_div_same, add_comm (sq x) 1]
    exact m141_div_self h1xScalar
  have hDualLP : m141_absorptiveDumpNorm x = m141_diplexerPLP_norm x := rfl
  have hDualHP : m141_normSq (m141_absorptiveNotchS21 x) = m141_diplexerPHP_norm x := hS21_norm

  have hJoule : ∀ (s : m141_BridgedTState F), m141_IsBridgedTSolution R0 x x Vs s →
      let Pin := m141_normSq Vs / (4 * R0)
      m141_activePower (m141_cSub s.V1 s.V2) s.Ia = 0 ∧
      m141_activePower s.V3 s.Ib = 0 ∧
      m141_activePower (m141_cSub s.V3 s.V2) s.I32 = 0 ∧
      m141_activePower s.V1 s.I1 = Pin ∧
      m141_activePower (m141_cSub s.V1 s.V3) s.I13 = Pin * m141_absorptiveDumpNorm x ∧
      m141_activePower s.V2 s.IL = Pin * m141_normSq (m141_absorptiveNotchS21 x) ∧
      ((m141_activePower (m141_cSub s.V1 s.V3) s.I13 +
        m141_activePower (m141_cSub s.V3 s.V2) s.I32) +
       (m141_activePower (m141_cSub s.V1 s.V2) s.Ia +
        m141_activePower s.V3 s.Ib)) +
      m141_activePower s.V2 s.IL = m141_activePower s.V1 s.I1 := by
    intro s hs
    have hCell : m141_IsBridgedTCellPort R0 x s :=
      { arm13_ohm  := hs.arm13_ohm
        arm32_ohm  := hs.arm32_ohm
        bridge_ohm := hs.bridge_ohm
        shunt_ohm  := hs.shunt_ohm
        kcl_node1  := hs.kcl_node1
        kcl_node2  := hs.kcl_node2
        kcl_node3  := hs.kcl_node3 }
    have hM := m141_bridged_t_cell_port_matched x hR0 hCell hs.load_ohm
    have hPBridge : m141_activePower (m141_cSub s.V1 s.V2) s.Ia = 0 :=
      (m141_emergent_phasor_ohm_inversion_and_reactive_zero_power
        (0, 0) (m141_cSub s.V1 s.V2) s.Ia 0 (x / R0)).2.2.2.2 hs.bridge_ohm
    have hPShunt : m141_activePower s.V3 s.Ib = 0 :=
      (m141_emergent_phasor_ohm_inversion_and_reactive_zero_power
        (0, 0) s.V3 s.Ib (R0 * x) 0).2.2.2.1 hs.shunt_ohm
    have hP32 : m141_activePower (m141_cSub s.V3 s.V2) s.I32 = 0 := by
      rw [hM.2.1]
      dsimp only [m141_activePower, m141_cConj, m141_cMul]
      rw [mul_zero, neg_zero, mul_zero, sub_zero]
    have hTwoV1 : m141_cScale 2 s.V1 = Vs := by
      have hSens := (m141_bridged_t_general_three_node_kcl_and_builtin_reflection_sensor x x Vs hR0).2.2 s hs
      have hSub0 : m141_cSub (m141_cScale 2 s.V1) Vs = (0, 0) := by
        rw [hSens.1, hM.1, m141_cSub_self, m141_cScale_zero_vec]
      exact m141_cSub_eq_zero_iff.mp hSub0
    have hNormV1 : m141_normSq s.V1 = m141_normSq Vs / 4 := by
      have hN := congrArg m141_normSq hTwoV1
      rw [m141_normSq_cScale, m141_sq_two] at hN
      apply (eq_div_iff_mul_eq four_ne_zero).mpr
      exact hN
    have hPinEq : m141_activePower s.V1 s.I1 = m141_normSq Vs / (4 * R0) := by
      rw [m141_activePower_resistor hR0ne hM.2.2.1, hNormV1]
      exact m141_div_div_eq_div_mul (m141_normSq Vs) four_ne_zero hR0ne
    have hP13 : m141_activePower (m141_cSub s.V1 s.V3) s.I13 =
        (m141_normSq Vs / (4 * R0)) * m141_absorptiveDumpNorm x := by
      rw [m141_activePower_resistor hR0ne hs.arm13_ohm, hM.2.2.2.2]
      rw [m141_normSq_cDiv s.V1 h1x, m141_normSq_one_x_eq]
      dsimp only [m141_absorptiveDumpNorm]
      rw [← hPinEq, m141_activePower_resistor hR0ne hM.2.2.1]
      rw [m141_div_mul_div (m141_normSq s.V1) 1 hR0ne h1xScalar, mul_one]
      rw [m141_div_div_eq_div_mul (m141_normSq s.V1) h1xScalar hR0ne, mul_comm (1 + sq x) R0]
    have hPL : m141_activePower s.V2 s.IL =
        (m141_normSq Vs / (4 * R0)) * m141_normSq (m141_absorptiveNotchS21 x) := by
      rw [m141_activePower_resistor hR0ne hs.load_ohm, hM.2.2.2.1, m141_normSq_cMul]
      rw [← hPinEq, m141_activePower_resistor hR0ne hM.2.2.1]
      rw [m141_div_mul_assoc, mul_comm (m141_normSq (m141_absorptiveNotchS21 x)) (m141_normSq s.V1)]
    have hTotal : ((m141_activePower (m141_cSub s.V1 s.V3) s.I13 +
        m141_activePower (m141_cSub s.V3 s.V2) s.I32) +
       (m141_activePower (m141_cSub s.V1 s.V2) s.Ia +
        m141_activePower s.V3 s.Ib)) +
      m141_activePower s.V2 s.IL = m141_activePower s.V1 s.I1 := by
      rw [hP32, hPBridge, hPShunt, add_zero, add_zero, add_zero]
      rw [hP13, hPL, hPinEq, ← mul_add]
      have hSum1 : m141_absorptiveDumpNorm x + m141_normSq (m141_absorptiveNotchS21 x) = 1 := by
        rw [add_comm, ← zero_add (m141_normSq (m141_absorptiveNotchS21 x)), ← hS11_norm]
        exact hUnitaryAbs
      rw [hSum1, mul_one]
    exact ⟨hPBridge, hPShunt, hP32, hPinEq, hP13, hPL, hTotal⟩

  exact ⟨hUnitaryAbs, hDualLP, hDualHP, hJoule⟩

-- ============================================================================
-- THEOREM 9: FIRST-ORDER REACTIVE MISMATCH QUADRATIC REFLECTION IMMUNITY O(delta^2)
-- ============================================================================
theorem m141_first_order_reactive_mismatch_quadratic_reflection_immunity
    {F : Type u} [OrderedField F]
    (x delta : F) :
    m141_normSq (m141_bridgedTS11Gen ((1 + delta) * x) x) =
      sq delta * (sq x / (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x)))) ∧
    (delta ≠ 0 →
      (m141_normSq (m141_bridgedTS11Gen ((1 + delta) * x) x) -
        m141_normSq (m141_bridgedTS11Gen x x)) / delta =
        delta * (sq x / (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x))))) ∧
    m141_normSq (m141_bridgedTS11Gen ((1 + delta) * x) x) ≤ sq delta / 4 ∧
    (1 + delta ≠ 0 →
      m141_normSq (m141_bridgedTS11Gen ((1 + delta) * x) (x / (1 + delta))) =
        sq delta * ((sq (2 + delta) * sq x) /
          (4 * ((sq (1 + delta) + sq x) * (1 + sq ((1 + delta) * x)))))) := by
  have h1Pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have hGen1 := (m141_bridged_t_general_three_node_kcl_and_builtin_reflection_sensor
    ((1 + delta) * x) x (0, 0) h1Pos).2.1
  have hDiff1 : (1 + delta) * x - x = delta * x := by
    rw [add_mul, one_mul, add_comm x (delta * x), add_sub_cancel]
  have hDen1Pos : (0 : F) < 4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x)) :=
    OrderedField.mul_pos four_pos
      (OrderedField.mul_pos (m141_one_add_sq_pos ((1 + delta) * x)) (m141_one_add_sq_pos x))
  have hQuad1 : m141_normSq (m141_bridgedTS11Gen ((1 + delta) * x) x) =
      sq delta * (sq x / (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x)))) := by
    rw [hGen1, hDiff1, m141_sq_mul, ← m141_mul_div_assoc]
  have hFirstOrder : delta ≠ 0 →
      (m141_normSq (m141_bridgedTS11Gen ((1 + delta) * x) x) -
        m141_normSq (m141_bridgedTS11Gen x x)) / delta =
        delta * (sq x / (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x)))) := by
    intro hd
    have h0 : m141_normSq (m141_bridgedTS11Gen x x) = 0 := by
      dsimp only [m141_bridgedTS11Gen]
      rw [sub_self x, m141_zero_div, m141_zero_cDiv]
      dsimp only [m141_normSq]
      rw [m141_sq_zero, add_zero]
    rw [h0, sub_zero, hQuad1]
    have hDeltaSq : sq delta * (sq x / (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x)))) =
        (delta * (sq x / (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x))))) * delta := by
      dsimp only [sq]
      rw [mul_assoc]
      exact mul_comm delta _
    rw [hDeltaSq]
    exact mul_div_cancel_right _ hd
  have hBound : m141_normSq (m141_bridgedTS11Gen ((1 + delta) * x) x) ≤ sq delta / 4 := by
    rw [hGen1, hDiff1, m141_sq_mul]
    have hKLe : sq x ≤ (1 + sq ((1 + delta) * x)) * (1 + sq x) := by
      apply hyst_sub_nonneg_iff.mp
      rw [add_mul, one_mul]
      have hSub : ((1 + sq x) + sq ((1 + delta) * x) * (1 + sq x)) - sq x =
          1 + sq ((1 + delta) * x) * (1 + sq x) := by
        rw [add_comm (1 + sq x) _, ← add_assoc _ 1 (sq x), add_sub_cancel, add_comm]
      rw [hSub]
      exact add_nonneg (le_of_lt h1Pos)
        (mul_nonneg (sq_nonneg ((1 + delta) * x)) (le_of_lt (m141_one_add_sq_pos x)))
    have h4KLe : 4 * sq x ≤ 4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x)) := by
      rw [mul_comm (4 : F) (sq x), mul_comm (4 : F) _]
      exact m141_mul_le_mul_of_nonneg_right hKLe (le_of_lt four_pos)
    have hFracLe : sq x / (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x))) ≤ 1 / 4 := by
      have hStep := m141_mul_le_mul_of_nonneg_right h4KLe
        (le_of_lt (inv_pos (OrderedField.mul_pos four_pos hDen1Pos)))
      have hL : (4 * sq x) * inv (4 * (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x)))) =
          sq x / (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x))) := by
        rw [← div_eq_mul_inv]
        exact m141_mul_div_mul_left (sq x) four_ne_zero (ne_of_gt hDen1Pos)
      have hR : (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x))) *
          inv (4 * (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x)))) = 1 / 4 := by
        rw [← div_eq_mul_inv, mul_comm (4 : F) (4 * _)]
        have hOne : 4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x)) =
            (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x))) * 1 := (mul_one _).symm
        calc
          (4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x))) /
            ((4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x))) * 4)
            = ((4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x))) * 1) /
              ((4 * ((1 + sq ((1 + delta) * x)) * (1 + sq x))) * 4) := by rw [← hOne]
          _ = 1 / 4 := m141_mul_div_mul_left 1 (ne_of_gt hDen1Pos) four_ne_zero
      rw [hL, hR] at hStep
      exact hStep
    rw [← m141_mul_div_assoc (sq delta) (sq x) _]
    have hMulDelta := m141_mul_le_mul_of_nonneg_right hFracLe (sq_nonneg delta)
    rw [mul_comm _ (sq delta), mul_comm (1 / (4 : F)) (sq delta), m141_mul_div_assoc (sq delta) 1 4, mul_one] at hMulDelta
    exact hMulDelta

  have hFullZLC : 1 + delta ≠ 0 →
      m141_normSq (m141_bridgedTS11Gen ((1 + delta) * x) (x / (1 + delta))) =
        sq delta * ((sq (2 + delta) * sq x) /
          (4 * ((sq (1 + delta) + sq x) * (1 + sq ((1 + delta) * x))))) := by
    intro h1d
    have hSq1d : sq (1 + delta) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero h1d)
    have hGen2 := (m141_bridged_t_general_three_node_kcl_and_builtin_reflection_sensor
      ((1 + delta) * x) (x / (1 + delta)) (0, 0) h1Pos).2.1
    rw [hGen2]
    have hNumDiff : (1 + delta) * x - x / (1 + delta) =
        ((delta * (2 + delta)) * x) / (1 + delta) := by
      apply (eq_div_iff_mul_eq h1d).mpr
      rw [mul_sub, mul_div_cancel_left x h1d, ← mul_assoc (1 + delta) (1 + delta) x]
      have hSqSub : (1 + delta) * (1 + delta) * x - x = (delta * (2 + delta)) * x := by
        have hOneX : (1 + delta) * (1 + delta) * x - x = ((1 + delta) * (1 + delta) - 1) * x := by
          rw [sub_mul, one_mul]
        rw [hOneX]
        have hPoly : (1 + delta) * (1 + delta) - 1 = delta * (2 + delta) := by
          rw [add_mul 1 delta (1 + delta), one_mul (1 + delta), mul_add delta 1 delta, mul_one delta]
          rw [add_assoc 1 delta (delta + delta * delta), add_comm 1 _]
          rw [add_sub_cancel, ← add_assoc delta delta (delta * delta), ← m141_two_mul delta]
          rw [mul_add delta 2 delta, mul_comm 2 delta]
        rw [hPoly]
      exact hSqSub
    rw [hNumDiff, m141_sq_div _ h1d, m141_sq_mul (delta * (2 + delta)) x, m141_sq_mul delta (2 + delta)]
    have hDenomRewrite : 1 + sq (x / (1 + delta)) = (sq (1 + delta) + sq x) / sq (1 + delta) := by
      rw [m141_sq_div x h1d]
      apply (eq_div_iff_mul_eq hSq1d).mpr
      rw [mul_add, mul_one, mul_div_cancel_left (sq x) hSq1d]
    rw [hDenomRewrite]
    have hDenA : sq (1 + delta) + sq x ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1d) (sq_nonneg x))
    have hDenB : 1 + sq ((1 + delta) * x) ≠ 0 := m141_one_add_sq_ne_zero ((1 + delta) * x)
    have hProdDen : 4 * ((1 + sq ((1 + delta) * x)) * ((sq (1 + delta) + sq x) / sq (1 + delta))) =
        (4 * ((sq (1 + delta) + sq x) * (1 + sq ((1 + delta) * x)))) / sq (1 + delta) := by
      rw [m141_mul_div_assoc (1 + sq ((1 + delta) * x)) (sq (1 + delta) + sq x) (sq (1 + delta))]
      rw [m141_mul_div_assoc 4 _ (sq (1 + delta))]
      rw [mul_comm (1 + sq ((1 + delta) * x)) (sq (1 + delta) + sq x)]
    rw [hProdDen]
    have hCancelSq1d : ∀ (P Q : F), Q ≠ 0 → (P / sq (1 + delta)) / (Q / sq (1 + delta)) = P / Q := by
      intro P Q hQ
      have hQdivNe : Q / sq (1 + delta) ≠ 0 := by
        rw [div_eq_mul_inv]
        exact mul_ne_zero hQ (ne_of_gt (inv_pos (sq_pos_of_ne_zero h1d)))
      apply Eq.symm
      apply (eq_div_iff_mul_eq hQdivNe).mpr
      rw [m141_div_mul_div Q P (ne_of_gt (sq_pos_of_ne_zero h1d)) hQ]
      rw [mul_comm (sq (1 + delta)) Q]
      exact m141_mul_div_mul_left P hQ (ne_of_gt (sq_pos_of_ne_zero h1d))
    rw [hCancelSq1d _ _ (mul_ne_zero four_ne_zero (mul_ne_zero hDenA hDenB))]
    rw [mul_assoc (sq delta) (sq (2 + delta)) (sq x)]
    rw [← m141_mul_div_assoc (sq delta) (sq (2 + delta) * sq x) _]

  exact ⟨hQuad1, hFirstOrder, hBound, hFullZLC⟩

-- ============================================================================
-- THEOREM 10: CASCADED N-STAGE REFLECTIONLESS NOTCH DEPTH & ZERO PULLING
-- ============================================================================
theorem m141_cascaded_n_stage_reflectionless_notch_depth
    {F : Type u} [OrderedField F]
    {R0 : F} (x : F) (hR0 : (0 : F) < R0) :
    ∀ (N : Nat) (stages : Nat → m141_BridgedTState F) (V0 I0 Vs : F × F),
      m141_IsCascadedNotchChain R0 x N stages V0 I0 →
      V0 = m141_cScale R0 I0 ∧
      m141_cascadeOutV N stages V0 = m141_cMul (m141_cPow (m141_absorptiveNotchS21 x) N) V0 ∧
      (m141_cSub Vs V0 = m141_cScale R0 I0 →
        m141_cSub (m141_cScale 2 V0) Vs = (0, 0) ∧
        (m141_normSq Vs ≠ 0 →
          m141_cDiv (m141_cSub (m141_cScale 2 V0) Vs) Vs = (0, 0) ∧
          m141_cDiv (m141_cScale 2 (m141_cascadeOutV N stages V0)) Vs =
            m141_cPow (m141_absorptiveNotchS21 x) N ∧
          m141_normSq (m141_cDiv (m141_cScale 2 (m141_cascadeOutV N stages V0)) Vs) =
            m141_powF (sq x / (1 + sq x)) N)) := by
  have hCore : ∀ (N : Nat) (stages : Nat → m141_BridgedTState F) (V0 I0 : F × F),
      m141_IsCascadedNotchChain R0 x N stages V0 I0 →
      V0 = m141_cScale R0 I0 ∧
      m141_cascadeOutV N stages V0 = m141_cMul (m141_cPow (m141_absorptiveNotchS21 x) N) V0 := by
    intro N
    induction N with
    | zero =>
        intro _ V0 I0 hChain
        dsimp only [m141_IsCascadedNotchChain, m141_cascadeOutV, m141_cPow] at hChain ⊢
        exact ⟨hChain, (m141_one_cMul V0).symm⟩
    | succ k ih =>
        intro stages V0 I0 hChain
        dsimp only [m141_IsCascadedNotchChain, m141_cascadeOutV, m141_cPow] at hChain ⊢
        have hTail := ih stages (stages k).V2 (stages k).IL hChain.2.2.2
        have hStage := m141_bridged_t_cell_port_matched x hR0 hChain.1 hTail.1
        have hMatch0 : V0 = m141_cScale R0 I0 := by
          rw [← hChain.2.1, ← hChain.2.2.1]
          exact hStage.2.2.1
        have hOut : m141_cascadeOutV k stages (stages k).V2 =
            m141_cMul (m141_cMul (m141_absorptiveNotchS21 x) (m141_cPow (m141_absorptiveNotchS21 x) k)) V0 := by
          rw [hTail.2, hStage.2.2.2.1, hChain.2.1]
          rw [← m141_cMul_assoc, m141_cMul_comm (m141_cPow (m141_absorptiveNotchS21 x) k) (m141_absorptiveNotchS21 x)]
        exact ⟨hMatch0, hOut⟩
  intro N stages V0 I0 Vs hChain
  have hC := hCore N stages V0 I0 hChain
  refine ⟨hC.1, hC.2, ?_⟩
  intro hSrc
  have hTwoV0 : m141_cScale 2 V0 = Vs := by
    rw [← hC.1] at hSrc
    apply m141_pair_ext
    · have p1 := congrArg Prod.fst hSrc
      dsimp only [m141_cSub, m141_cScale] at p1 ⊢
      have hAdd := congrArg (fun z => z + V0.1) p1
      dsimp only at hAdd
      rw [sub_add_cancel] at hAdd
      rw [m141_two_mul, ← hAdd]
    · have p2 := congrArg Prod.snd hSrc
      dsimp only [m141_cSub, m141_cScale] at p2 ⊢
      have hAdd := congrArg (fun z => z + V0.2) p2
      dsimp only at hAdd
      rw [sub_add_cancel] at hAdd
      rw [m141_two_mul, ← hAdd]
  have hRefl0 : m141_cSub (m141_cScale 2 V0) Vs = (0, 0) := by
    rw [hTwoV0]
    exact m141_cSub_self Vs
  refine ⟨hRefl0, ?_⟩
  intro hVsNe
  have hS11 : m141_cDiv (m141_cSub (m141_cScale 2 V0) Vs) Vs = (0, 0) := by
    rw [hRefl0, m141_zero_cDiv]
  have hS21N : m141_cDiv (m141_cScale 2 (m141_cascadeOutV N stages V0)) Vs =
      m141_cPow (m141_absorptiveNotchS21 x) N := by
    apply Eq.symm
    apply (m141_eq_cDiv_iff hVsNe).mpr
    rw [hC.2, ← m141_cScale_cMul_right, hTwoV0]
  have hS21Norm1 : m141_normSq (m141_absorptiveNotchS21 x) = sq x / (1 + sq x) := by
    dsimp only [m141_absorptiveNotchS21]
    rw [m141_normSq_cDiv (0, x) (m141_normSq_one_x_ne_zero x), m141_normSq_one_x_eq]
    dsimp only [m141_normSq]
    rw [m141_sq_zero, zero_add]
  have hNormN : m141_normSq (m141_cDiv (m141_cScale 2 (m141_cascadeOutV N stages V0)) Vs) =
      m141_powF (sq x / (1 + sq x)) N := by
    rw [hS21N, m141_normSq_cPow, hS21Norm1]
  exact ⟨hS11, hS21N, hNormN⟩

-- ============================================================================
-- THEOREM 11: STAGGER-TUNED HETEROGENEOUS 2-STAGE DUAL-NOTCH ZERO-PULLING CASCADE
-- ============================================================================
theorem m141_stagger_tuned_dual_notch_zero_pulling_cascade
    {F : Type u} [OrderedField F]
    {R0 : F} (x1 x2 : F) {s1 s2 : m141_BridgedTState F}
    (hR0 : (0 : F) < R0)
    (hCell1 : m141_IsBridgedTCellPort R0 x1 s1)
    (hCell2 : m141_IsBridgedTCellPort R0 x2 s2)
    (hPortV : s1.V2 = s2.V1)
    (hPortI : s1.IL = s2.I1)
    (hLoad2 : s2.V2 = m141_cScale R0 s2.IL) :
    s1.V1 = m141_cScale R0 s1.I1 ∧
    s2.V2 = m141_cMul (m141_cMul (m141_absorptiveNotchS21 x1) (m141_absorptiveNotchS21 x2)) s1.V1 ∧
    m141_cMul (m141_absorptiveNotchS21 0) (m141_absorptiveNotchS21 x2) = (0, 0) ∧
    m141_cMul (m141_absorptiveNotchS21 x1) (m141_absorptiveNotchS21 0) = (0, 0) := by
  have hM2 := m141_bridged_t_cell_port_matched x2 hR0 hCell2 hLoad2
  have hLoad1 : s1.V2 = m141_cScale R0 s1.IL := by
    rw [hPortV, hPortI]
    exact hM2.2.2.1
  have hM1 := m141_bridged_t_cell_port_matched x1 hR0 hCell1 hLoad1
  have hTrans : s2.V2 =
      m141_cMul (m141_cMul (m141_absorptiveNotchS21 x1) (m141_absorptiveNotchS21 x2)) s1.V1 := by
    rw [hM2.2.2.2.1, ← hPortV, hM1.2.2.2.1, ← m141_cMul_assoc]
    rw [m141_cMul_comm (m141_absorptiveNotchS21 x2) (m141_absorptiveNotchS21 x1)]
  have hNull0 : m141_absorptiveNotchS21 (0 : F) = (0, 0) :=
    m141_zero_cDiv (1, 0)
  have hZero1 : m141_cMul (m141_absorptiveNotchS21 0) (m141_absorptiveNotchS21 x2) = (0, 0) := by
    rw [hNull0, m141_zero_cMul]
  have hZero2 : m141_cMul (m141_absorptiveNotchS21 x1) (m141_absorptiveNotchS21 0) = (0, 0) := by
    rw [hNull0, m141_cMul_zero]
  exact ⟨hM1.2.2.1, hTrans, hZero1, hZero2⟩

-- ============================================================================
-- THEOREM 12: RF 50-OHM PA PROTECTION & 1-KOHM BENCH RATIONAL MASTER WITNESS
-- ============================================================================
theorem m141_rf_50ohm_pa_protection_rational_master_witness
    {F : Type u} [OrderedField F] :
    let n10   : F := m141_natF 10
    let n20   : F := 2 * n10
    let R50   : F := m141_natF 5 * n10
    let R1000 : F := n20 * R50
    let d5pct : F := 1 / n20
    let xSpur : F := 1 / n10
    let n101  : F := sq n10 + 1
    (∀ u : F, u ≠ 0 → m141_diplexerZIn R50 u = (R50, 0) ∧ m141_diplexerS11 R50 u = (0, 0)) ∧
    m141_diplexerPLP_norm (1 : F) = 1 / 2 ∧
    m141_normSq (m141_shuntTrapS11 R50 0) = 1 ∧
    m141_normSq (m141_shuntTrapS11 R1000 0) = 1 ∧
    m141_bridgedTS11Gen (0 : F) 0 = (0, 0) ∧
    m141_absorptiveNotchS21 (0 : F) = (0, 0) ∧
    m141_absorptiveDumpNorm (0 : F) = 1 ∧
    (∀ x : F, m141_normSq (m141_bridgedTS11Gen ((1 + d5pct) * x) x) ≤
      1 / (4 * sq n20)) ∧
    m141_normSq (m141_absorptiveNotchS21 xSpur) = 1 / n101 ∧
    m141_normSq (m141_cPow (m141_absorptiveNotchS21 xSpur) 2) = 1 / sq n101 := by
  let n10   : F := m141_natF 10
  let n20   : F := 2 * n10
  let R50   : F := m141_natF 5 * n10
  let R1000 : F := n20 * R50
  let d5pct : F := 1 / n20
  let xSpur : F := 1 / n10
  let n101  : F := sq n10 + 1

  have h5Pos    : (0 : F) < m141_natF 5 := m141_natF_succ_pos 4
  have h10Pos   : (0 : F) < n10 := m141_natF_succ_pos 9
  have h20Pos   : (0 : F) < n20 := OrderedField.mul_pos two_pos h10Pos
  have h50Pos   : (0 : F) < R50 := OrderedField.mul_pos h5Pos h10Pos
  have h1000Pos : (0 : F) < R1000 := OrderedField.mul_pos h20Pos h50Pos

  have hDip50 : ∀ u : F, u ≠ 0 →
      m141_diplexerZIn R50 u = (R50, 0) ∧ m141_diplexerS11 R50 u = (0, 0) := by
    intro u hu
    have hD := m141_dual_reactance_diplexer_all_frequency_constant_input_impedance
      (R0 := R50) (w := u / R50) (L := sq R50 * 1) (C := 1) (u := u)
      (Vin := (0, 0)) (ILP := (0, 0)) (IHP := (0, 0)) (Iin := (0, 0))
      h50Pos
      (by
        rw [div_eq_mul_inv]
        exact mul_ne_zero hu (ne_of_gt (inv_pos h50Pos)))
      (ne_of_gt OrderedField.zero_lt_one)
      rfl
      (by rw [mul_one, div_mul_cancel u (ne_of_gt h50Pos)])
      (m141_cMul_zero _).symm
      (m141_cMul_zero _).symm
      (by
        apply m141_pair_ext
        · exact (add_zero 0).symm
        · exact (add_zero 0).symm)
    exact ⟨hD.2.2.2.2.1, hD.2.2.2.2.2.2.2.1⟩

  have hHalf : m141_diplexerPLP_norm (1 : F) = 1 / 2 := by
    dsimp only [m141_diplexerPLP_norm]
    rw [m141_sq_one]
    rfl

  have hTrap50 : m141_normSq (m141_shuntTrapS11 R50 0) = 1 := by
    have h10Ne : m141_normSq ((1 : F), 0) ≠ 0 := m141_normSq_one_x_ne_zero 0
    have hT := m141_reflective_lc_trap_total_reflection_hazard
      (R0 := R50) (Xs := 0) (Vs := (1, 0)) (Vp := (0, 0))
      (I1 := (1 / R50, 0)) (Itrap := (1 / R50, 0)) (IL := (0, 0))
      h50Pos h10Ne
      (by
        apply m141_pair_ext
        · dsimp only [m141_cSub, m141_cScale]
          rw [sub_zero, mul_div_cancel_left 1 (ne_of_gt h50Pos)]
        · dsimp only [m141_cSub, m141_cScale]
          rw [sub_zero, mul_zero])
      (m141_zero_cMul _).symm
      (m141_cScale_zero_vec R50).symm
      (by
        apply m141_pair_ext
        · exact (add_zero _).symm
        · exact (add_zero _).symm)
    exact hT.2.2.2.2.2.1

  have hTrap1000 : m141_normSq (m141_shuntTrapS11 R1000 0) = 1 := by
    have h10Ne : m141_normSq ((1 : F), 0) ≠ 0 := m141_normSq_one_x_ne_zero 0
    have hT := m141_reflective_lc_trap_total_reflection_hazard
      (R0 := R1000) (Xs := 0) (Vs := (1, 0)) (Vp := (0, 0))
      (I1 := (1 / R1000, 0)) (Itrap := (1 / R1000, 0)) (IL := (0, 0))
      h1000Pos h10Ne
      (by
        apply m141_pair_ext
        · dsimp only [m141_cSub, m141_cScale]
          rw [sub_zero, mul_div_cancel_left 1 (ne_of_gt h1000Pos)]
        · dsimp only [m141_cSub, m141_cScale]
          rw [sub_zero, mul_zero])
      (m141_zero_cMul _).symm
      (m141_cScale_zero_vec R1000).symm
      (by
        apply m141_pair_ext
        · exact (add_zero _).symm
        · exact (add_zero _).symm)
    exact hT.2.2.2.2.2.1

  have hRes := m141_absorptive_notch_resonance_complete_null_and_silent_dump (0, 0) h50Pos

  have hTol5 : ∀ x : F,
      m141_normSq (m141_bridgedTS11Gen ((1 + d5pct) * x) x) ≤
        1 / (4 * sq n20) := by
    intro x
    have hB := (m141_first_order_reactive_mismatch_quadratic_reflection_immunity x d5pct).2.2.1
    have hRhs : sq d5pct / 4 = 1 / (4 * sq n20) := by
      dsimp only [d5pct]
      rw [m141_sq_div (1 : F) (ne_of_gt h20Pos), m141_sq_one]
      rw [m141_div_div_eq_div_mul (1 : F) (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt h20Pos))) four_ne_zero]
      rw [mul_comm (sq n20) 4]
    rw [← hRhs]
    exact hB

  have hSpur1 : m141_normSq (m141_absorptiveNotchS21 xSpur) = 1 / n101 := by
    have h10ne : n10 ≠ (0 : F) := ne_of_gt h10Pos
    have hSq10Pos : (0 : F) < sq n10 := sq_pos_of_ne_zero h10ne
    have hSq10ne : sq n10 ≠ (0 : F) := ne_of_gt hSq10Pos
    have hDenNe : (1 : F) + 1 / sq n10 ≠ 0 :=
      ne_of_gt (add_pos OrderedField.zero_lt_one (div_pos OrderedField.zero_lt_one hSq10Pos))
    dsimp only [m141_absorptiveNotchS21]
    rw [m141_normSq_cDiv (0, xSpur) (m141_normSq_one_x_ne_zero xSpur)]
    rw [m141_normSq_one_x_eq]
    dsimp only [m141_normSq]
    rw [m141_sq_zero, zero_add]
    have hxSpurSq : sq xSpur = 1 / sq n10 := by
      dsimp only [xSpur]
      rw [m141_sq_div (1 : F) h10ne, m141_sq_one]
    rw [hxSpurSq]
    have hNum1 : sq n10 * (1 / sq n10) = 1 :=
      mul_div_cancel_left 1 hSq10ne
    have hDen1 : sq n10 * (1 + 1 / sq n10) = n101 := by
      dsimp only [n101]
      rw [mul_add, mul_one, mul_div_cancel_left 1 hSq10ne]
    rw [← m141_mul_div_mul_left (1 / sq n10) hSq10ne hDenNe, hNum1, hDen1]

  have hSpur2 : m141_normSq (m141_cPow (m141_absorptiveNotchS21 xSpur) 2) = 1 / sq n101 := by
    have h101ne : n101 ≠ (0 : F) :=
      ne_of_gt (add_pos (sq_pos_of_ne_zero (ne_of_gt h10Pos)) OrderedField.zero_lt_one)
    rw [m141_normSq_cPow, hSpur1]
    dsimp only [m141_powF]
    rw [mul_one]
    change sq (1 / n101) = 1 / sq n101
    rw [m141_sq_div (1 : F) h101ne, m141_sq_one]

  exact ⟨hDip50, hHalf, hTrap50, hTrap1000, hRes.1, hRes.2.1, hRes.2.2.2.1, hTol5, hSpur1, hSpur2⟩

end M141AbsorptiveReflectionlessNotchDiplexerModule
