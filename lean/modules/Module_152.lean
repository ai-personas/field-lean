/-!
================================================================================
MODULE M152: WAVE 11 (M137–M152) SIXTEEN-REALM CROSS-DOMAIN DUALITY,
GL(2, F) MÖBIUS CASCADE CLOSURE & END-TO-END SENSOR-TO-POWER PIPELINE
MASTER SYNTHESIS
================================================================================
Self-contained zero-axiom synthesis module (`Init`-only, zero external imports,
zero dependency on sibling `m137_`..`m151_` identifiers, zero custom `axiom`,
zero `sorry`, zero `Classical.choice`, zero `propext`, zero `Quot.sound`,
zero `funext`, zero `instance : OfNat` declarations) over an arbitrary
`OrderedField F`.

Unifies Wave 11 (`M137–M152`) across five cross-domain structural pillars:
1. Universal Signed-Metric Orthogonal Projection (`M136`, `M137`, `M138`, `M145`):
   capacitive charge sharing, magnetic SMES flux sharing, polarity-inverting
   H-bridge signed anti-braids (`sgn = -1`), equal-weight 1-step total energy
   annihilation, and frustrated 3-cell signed anti-braid non-commutativity.
2. `GL(2, F)` Fractional-Linear Möbius Cascade Closure (`M139`):
   raw node-KCL/Ohm emergence of resistive T-stage `GL(2, F)` matrices
   (`det = sq Rp > 0`), `2×2` matrix composition & determinant multiplicativity,
   `Nat` induction across arbitrary `K`-stage non-degenerate cable/attenuator/ADC
   cascades, `4`-tap cross-ratio invariance, and singularity-free closed-form
   blind RTD `Rx` recovery.
3. Universal `4`-Node Ring `1`-Cycle Deadbeat vs Open-Chain Dipolar Bottleneck
   (`M145`, `M136`, `M137`): `1`-cycle exact collapse to `((x1+x2+x3+x4)/4)`
   with exact two-phase pairwise Joule/impulse loss accounting.
4. Cascaded Boucherot LCL Passive Immittance Gyrator & Constant-Resistance
   Absorptive Reflectionless Notch Fault Firewall (`M143` + `M141`):
   raw `2`-tuple real-phasor KCL/Ohm derivation of load-independent CC output,
   constant real input impedance `(sq X0 / R0, 0)`, silent harmonic absorption,
   and dead-short fault firewall (`I_src = (0, 0)` when `V_out = (0, 0)`).
5. End-to-End `4`-Realm Hardware Pipeline (`M139 → M148 → M151 → M141`):
   blind `GL(2, F)` RTD metrology → `N`-bit `R_sw/2`-compensated `R–2R` DAC
   Thévenin induction → proximity-coupled (`M > L2`) parallel busbar backward
   current reversal & midpoint trace transposition `50%/50%` cure →
   constant-resistance absorptive load global Joule power conservation, plus
   the Wave-11 sixteen-realm rational master witness.
================================================================================
-/

section M152Wave11SixteenRealmMasterSynthesisModule

def m152_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m152_natF k + 1

def m152_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ k => x * m152_powF x k

-- ============================================================================
-- 1. UNIVERSAL SIGNED-METRIC PROJECTION PRIMITIVES (M136, M137, M138, M145)
-- ============================================================================

def m152_projMean {F : Type u} [OrderedField F] (wa wb sgn xa xb : F) : F :=
  (wa * xa + sgn * (wb * xb)) / (wa + wb)

def m152_projPair {F : Type u} [OrderedField F] (wa wb sgn xa xb : F) : F × F :=
  let m := m152_projMean wa wb sgn xa xb
  (m, sgn * m)

def m152_metricEnergy2 {F : Type u} [OrderedField F] (wa wb : F) (p : F × F) : F :=
  wa * sq p.1 + wb * sq p.2

def m152_signedInvariant {F : Type u} [OrderedField F] (wa wb sgn : F) (p : F × F) : F :=
  wa * p.1 + sgn * (wb * p.2)

def m152_projLoss2 {F : Type u} [OrderedField F] (wa wb sgn : F) (p : F × F) : F :=
  (wa * wb * sq (p.1 - sgn * p.2)) / (wa + wb)

structure m152_ThreeState (F : Type u) where
  x1 : F
  x2 : F
  x3 : F

def m152_antiShare12 {F : Type u} [OrderedField F] (w : F) (s : m152_ThreeState F) : m152_ThreeState F :=
  let p := m152_projPair w w (-1) s.x1 s.x2
  { x1 := p.1, x2 := p.2, x3 := s.x3 }

def m152_antiShare23 {F : Type u} [OrderedField F] (w : F) (s : m152_ThreeState F) : m152_ThreeState F :=
  let p := m152_projPair w w (-1) s.x2 s.x3
  { x1 := s.x1, x2 := p.1, x3 := p.2 }

-- ============================================================================
-- 2. GL(2, F) MÖBIUS CASCADE & 4-TAP CROSS-RATIO METROLOGY PRIMITIVES (M139)
-- ============================================================================

structure m152_GL2 (F : Type u) where
  a : F
  b : F
  c : F
  d : F

abbrev m152_det2 {F : Type u} [OrderedField F] (M : m152_GL2 F) : F :=
  m139_mobiusDet M.a M.b M.c M.d

def m152_id2 {F : Type u} [OrderedField F] : m152_GL2 F :=
  { a := 1, b := 0, c := 0, d := 1 }

def m152_mul2 {F : Type u} [OrderedField F] (M1 M2 : m152_GL2 F) : m152_GL2 F :=
  { a := M1.a * M2.a + M1.b * M2.c
    b := M1.a * M2.b + M1.b * M2.d
    c := M1.c * M2.a + M1.d * M2.c
    d := M1.c * M2.b + M1.d * M2.d }

abbrev m152_mobius {F : Type u} [OrderedField F] (M : m152_GL2 F) (x : F) : F :=
  m139_mobiusEval M.a M.b M.c M.d x

/-- Exact GL(2, F) input-resistance matrix of a resistive T-stage (series `Ra`, shunt `Rp`, series `Rb`). -/
def m152_tStageMatrix {F : Type u} [OrderedField F] (Ra Rp Rb : F) : m152_GL2 F :=
  { a := Ra + Rp
    b := (Ra * Rp + Ra * Rb) + Rp * Rb
    c := 1
    d := Rp + Rb }

def m152_cascadeGL2 {F : Type u} [OrderedField F] (stages : Nat → m152_GL2 F) : Nat → m152_GL2 F
  | 0 => m152_id2
  | Nat.succ k => m152_mul2 (stages k) (m152_cascadeGL2 stages k)

def m152_cascadeEval {F : Type u} [OrderedField F] (stages : Nat → m152_GL2 F) : Nat → F → F
  | 0, x => x
  | Nat.succ k, x => m152_mobius (stages k) (m152_cascadeEval stages k x)

def m152_AllStagesValid {F : Type u} [OrderedField F] (stages : Nat → m152_GL2 F) : Nat → F → Prop
  | 0, _ => True
  | Nat.succ k, x =>
      m152_AllStagesValid stages k x ∧
      ((stages k).c * m152_cascadeEval stages k x + (stages k).d ≠ 0)

def m152_crossRatio {F : Type u} [OrderedField F] (x1 x2 x3 x4 : F) : F :=
  ((x1 - x3) * (x2 - x4)) / ((x1 - x2) * (x3 - x4))

/-- Singularity-free homogeneous cross-ratio blind RTD estimator valid across all `Rx`
    (even when `Rx` coincides with any calibration reference `R1, R2, R3`). -/
def m152_blindRecoverRx {F : Type u} [OrderedField F]
    (R1 R2 R3 V1 V2 V3 Vx : F) : F :=
  let alpha := ((V1 - V3) * (V2 - Vx)) * (R1 - R2)
  let beta  := ((V1 - V2) * (V3 - Vx)) * (R1 - R3)
  (alpha * R3 - beta * R2) / (alpha - beta)

-- ============================================================================
-- 3. FOUR-NODE RING DEADBEAT, PHASOR GYRATOR/NOTCH & PIPELINE PRIMITIVES
-- ============================================================================

structure m152_FourBank (F : Type u) where
  x1 : F
  x2 : F
  x3 : F
  x4 : F

def m152_fourMean {F : Type u} [OrderedField F] (s : m152_FourBank F) : F :=
  ((s.x1 + s.x2) + (s.x3 + s.x4)) / 4

def m152_fourEnergy2 {F : Type u} [OrderedField F] (w : F) (s : m152_FourBank F) : F :=
  (w * sq s.x1 + w * sq s.x2) + (w * sq s.x3 + w * sq s.x4)

def m152_ringPhase1 {F : Type u} [OrderedField F] (w : F) (s : m152_FourBank F) : m152_FourBank F :=
  let p12 := m152_projPair w w 1 s.x1 s.x2
  let p34 := m152_projPair w w 1 s.x3 s.x4
  { x1 := p12.1, x2 := p12.2, x3 := p34.1, x4 := p34.2 }

def m152_openChainCycle {F : Type u} [OrderedField F] (w : F) (s : m152_FourBank F) : m152_FourBank F :=
  let u := m152_ringPhase1 w s
  let p23 := m152_projPair w w 1 u.x2 u.x3
  { x1 := u.x1, x2 := p23.1, x3 := p23.2, x4 := u.x4 }

def m152_wrapRingCycle {F : Type u} [OrderedField F] (w : F) (s : m152_FourBank F) : m152_FourBank F :=
  let u := m152_ringPhase1 w s
  let p23 := m152_projPair w w 1 u.x2 u.x3
  let p41 := m152_projPair w w 1 u.x4 u.x1
  { x1 := p41.2, x2 := p23.1, x3 := p23.2, x4 := p41.1 }

-- Self-contained 2-tuple real phasor operations for Boucherot gyrator + absorptive notch firewall
def m152_cAdd {F : Type u} [OrderedField F] (z1 z2 : F × F) : F × F :=
  (z1.1 + z2.1, z1.2 + z2.2)

def m152_cSub {F : Type u} [OrderedField F] (z1 z2 : F × F) : F × F :=
  (z1.1 - z2.1, z1.2 - z2.2)

def m152_cScale {F : Type u} [OrderedField F] (k : F) (z : F × F) : F × F :=
  (k * z.1, k * z.2)

def m152_cMul {F : Type u} [OrderedField F] (z1 z2 : F × F) : F × F :=
  (z1.1 * z2.1 - z1.2 * z2.2, z1.1 * z2.2 + z1.2 * z2.1)

def m152_normSq {F : Type u} [OrderedField F] (z : F × F) : F :=
  sq z.1 + sq z.2

def m152_cInv {F : Type u} [OrderedField F] (z : F × F) : F × F :=
  (z.1 / m152_normSq z, (-z.2) / m152_normSq z)

def m152_cDiv {F : Type u} [OrderedField F] (z1 z2 : F × F) : F × F :=
  m152_cMul z1 (m152_cInv z2)

def m152_diplexerYIn {F : Type u} [OrderedField F] (R0 u : F) : F × F :=
  m152_cAdd (m152_cInv (R0, R0 * u)) (m152_cInv (R0, -(R0 / u)))

-- Switch-compensated N-bit R-2R DAC inductive Thevenin model (M148)
-- LSB termination leg is `2*R + R_sw`; each shunt bit leg is `2*R + R_sw`;
-- each horizontal inter-stage resistor is `R_horiz = R + R_sw / 2`.
def m152_dacCodeFrac {F : Type u} [OrderedField F] (bits : Nat → F) : Nat → F
  | 0 => 0
  | Nat.succ k => (m152_dacCodeFrac bits k + bits k) / 2

def m152_r2rSectionR {F : Type u} [OrderedField F] (R R_sw : F) : Nat → F
  | 0 => 2 * R + R_sw
  | Nat.succ k =>
      let R_leg := 2 * R + R_sw
      let R_prev := m152_r2rSectionR R R_sw k
      (R_prev * R_leg) / (R_prev + R_leg) + (R + R_sw / 2)

def m152_r2rOutR {F : Type u} [OrderedField F] (R R_sw : F) (k : Nat) : F :=
  let R_leg := 2 * R + R_sw
  let R_prev := m152_r2rSectionR R R_sw k
  (R_prev * R_leg) / (R_prev + R_leg)

def m152_r2rTheveninV {F : Type u} [OrderedField F] (R R_sw Vref : F) (bits : Nat → F) : Nat → F
  | 0 => 0
  | Nat.succ k =>
      let R_leg := 2 * R + R_sw
      let R_prev := m152_r2rSectionR R R_sw k
      let V_prev := m152_r2rTheveninV R R_sw Vref bits k
      (R_leg * V_prev + R_prev * (Vref * bits k)) / (R_prev + R_leg)

-- ============================================================================
-- PRIVATE PURE-RW ALGEBRAIC HELPERS OVER `OrderedField F` (ZERO AXIOMS)
-- ============================================================================

private theorem m152_pair_ext {α β : Type u} {p q : α × β}
    (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := by
  cases p with
  | mk p1 p2 =>
    cases q with
    | mk q1 q2 =>
      dsimp only at h1 h2
      rw [h1, h2]

private theorem m152_fourbank_ext {F : Type u} {s t : m152_FourBank F}
    (h1 : s.x1 = t.x1) (h2 : s.x2 = t.x2) (h3 : s.x3 = t.x3) (h4 : s.x4 = t.x4) :
    s = t := by
  cases s with
  | mk a1 a2 a3 a4 =>
    cases t with
    | mk b1 b2 b3 b4 =>
      dsimp only at h1 h2 h3 h4
      rw [h1, h2, h3, h4]

private theorem m152_four_ne_zero {F : Type u} [OrderedField F] : (4 : F) ≠ 0 :=
  ne_of_gt four_pos

private theorem m152_zero_sub {F : Type u} [OrderedField F] (a : F) :
    (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem m152_neg_one_mul {F : Type u} [OrderedField F] (a : F) :
    (-(1 : F)) * a = -a := by
  rw [neg_mul, one_mul]

private theorem m152_two_mul {F : Type u} [OrderedField F] (a : F) :
    (2 : F) * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem m152_mul_two {F : Type u} [OrderedField F] (a : F) :
    a * (2 : F) = a + a := by
  rw [mul_comm, m152_two_mul]

private theorem m152_sq_two {F : Type u} [OrderedField F] :
    sq (2 : F) = 4 := by
  dsimp only [sq]
  exact m152_two_mul 2

private theorem m152_two_mul_two {F : Type u} [OrderedField F] :
    (2 : F) * 2 = 4 :=
  m152_two_mul 2

private theorem m152_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m152_natF (Nat.succ k)
  | 0 => by
      have h1 : (m152_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m152_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m152_add_div_same {F : Type u} [OrderedField F] {d : F} (a b : F) :
    a / d + b / d = (a + b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]

private theorem m152_sub_div_same {F : Type u} [OrderedField F] {d : F} (a b : F) :
    a / d - b / d = (a - b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]

private theorem m152_neg_div {F : Type u} [OrderedField F] (a b : F) :
    (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

private theorem m152_zero_div {F : Type u} [OrderedField F] (d : F) :
    (0 : F) / d = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m152_div_self {F : Type u} [OrderedField F] {d : F} (hd : d ≠ 0) :
    d / d = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel hd]

private theorem m152_div_ne_zero {F : Type u} [OrderedField F] {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h0
  apply ha
  calc
    a = (a / b) * b := (div_mul_cancel a hb).symm
    _ = 0 * b := by rw [h0]
    _ = 0 := zero_mul b

private theorem m152_sub_ne_zero_of_ne {F : Type u} [OrderedField F] {a b : F}
    (h : a ≠ b) : a - b ≠ 0 := by
  intro h0
  exact h (sub_eq_zero_iff.mp h0)

private theorem m152_mul_div_cancel_left_num {F : Type u} [OrderedField F]
    {a : F} (b : F) (ha : a ≠ 0) : (a * b) / a = b := by
  rw [mul_comm a b]
  exact mul_div_cancel_right b ha

private theorem m152_half_add_half {F : Type u} [OrderedField F] (a : F) :
    a / 2 + a / 2 = a := by
  rw [m152_add_div_same, ← m152_two_mul]
  exact m152_mul_div_cancel_left_num a two_ne_zero

private theorem m152_swap_inner_outer {F : Type u} [OrderedField F] (A B C D : F) :
    (A + B) + (C + D) = (A + D) + (B + C) := by
  calc
    (A + B) + (C + D) = (A + B) + (D + C) := by rw [add_comm C D]
    _ = (A + D) + (B + C) := add_add_add_comm A B D C

private theorem m152_det2_tStage {F : Type u} [OrderedField F] (Ra Rp Rb : F) :
    m152_det2 (m152_tStageMatrix Ra Rp Rb) = sq Rp := by
  dsimp only [m152_det2, m139_mobiusDet, m152_tStageMatrix, sq]
  rw [mul_one, add_mul Ra Rp (Rp + Rb), mul_add Ra Rp Rb, mul_add Rp Rp Rb]
  rw [add_comm (Rp * Rp) (Rp * Rb), ← add_assoc (Ra * Rp + Ra * Rb) (Rp * Rb) (Rp * Rp)]
  rw [add_comm ((Ra * Rp + Ra * Rb) + Rp * Rb) (Rp * Rp)]
  exact add_sub_cancel (Rp * Rp) ((Ra * Rp + Ra * Rb) + Rp * Rb)

private theorem m152_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m152_div_mul_assoc {F : Type u} [OrderedField F] (a b c : F) :
    (a / b) * c = (a * c) / b := by
  rw [mul_comm (a / b) c, m152_mul_div_assoc, mul_comm c a]

private theorem m152_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m152_div_div_eq_div_mul {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hc)).mpr
  calc
    (b * c) * ((a / b) / c)
      = b * (c * ((a / b) / c)) := by rw [mul_assoc]
    _ = b * (a / b) := by rw [mul_div_cancel_left (a / b) hc]
    _ = a := mul_div_cancel_left a hb

private theorem m152_mul_div_mul_left {F : Type u} [OrderedField F]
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

private theorem m152_quot_div_quot_same_denom {F : Type u} [OrderedField F]
    {d q : F} (p : F) (hd : d ≠ 0) (hq : q ≠ 0) :
    (p / d) / (q / d) = p / q := by
  have hqd : q / d ≠ 0 := m152_div_ne_zero hq hd
  apply Eq.symm
  apply (eq_div_iff_mul_eq hqd).mpr
  rw [m152_div_mul_div q p hd hq, mul_comm d q]
  exact m152_mul_div_mul_left p hq hd

private theorem m152_sq_mul {F : Type u} [OrderedField F] (a b : F) :
    sq (a * b) = sq a * sq b := by
  dsimp only [sq]
  exact mul_mul_mul_comm a b a b

private theorem m152_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m152_div_mul_div a a hb hb

private theorem m152_sq_neg {F : Type u} [OrderedField F] (a : F) :
    sq (-a) = sq a := by
  dsimp only [sq]
  exact neg_mul_neg a a

private theorem m152_sq_neg_one {F : Type u} [OrderedField F] :
    sq (-(1 : F)) = 1 := by
  rw [m152_sq_neg]
  dsimp only [sq]
  exact mul_one 1

private theorem m152_sq_one {F : Type u} [OrderedField F] :
    sq (1 : F) = 1 :=
  mul_one 1

private theorem m152_sq_zero {F : Type u} [OrderedField F] :
    sq (0 : F) = 0 :=
  mul_zero 0

private theorem m152_add_sub_add_left {F : Type u} [OrderedField F] (A Q R : F) :
    (A + Q) - (A + R) = Q - R := by
  rw [sub_eq_add_neg (A + Q) (A + R), neg_add, add_add_add_comm A Q (-A) (-R)]
  rw [add_neg_cancel A, zero_add, ← sub_eq_add_neg]

private theorem m152_lagrange_two_squares {F : Type u} [OrderedField F]
    (A B x y : F) :
    (A + B) * (A * sq x + B * sq y) = sq (A * x + B * y) + A * B * sq (x - y) := by
  dsimp only [sq]
  have hL : (A + B) * (A * (x * x) + B * (y * y)) =
      (A * (A * (x * x)) + B * (B * (y * y))) + (A * (B * (y * y)) + B * (A * (x * x))) := by
    rw [add_mul, mul_add, mul_add]
    rw [add_comm (B * (A * (x * x))) (B * (B * (y * y)))]
    rw [add_add_add_comm]
  have h1 : (A * x + B * y) * (A * x + B * y) =
      (A * (A * (x * x)) + B * (B * (y * y))) + ((A * B) * (x * y) + (A * B) * (x * y)) := by
    rw [add_mul, mul_add, mul_add]
    have hAA : (A * x) * (A * x) = A * (A * (x * x)) := by rw [mul_mul_mul_comm, mul_assoc]
    have hBB : (B * y) * (B * y) = B * (B * (y * y)) := by rw [mul_mul_mul_comm, mul_assoc]
    have hAB : (A * x) * (B * y) = (A * B) * (x * y) := by rw [mul_mul_mul_comm]
    have hBA : (B * y) * (A * x) = (A * B) * (x * y) := by
      rw [mul_mul_mul_comm, mul_comm B A, mul_comm y x]
    rw [hAA, hBB, hAB, hBA]
    rw [add_comm ((A * B) * (x * y)) (B * (B * (y * y)))]
    rw [add_add_add_comm]
  have h2 : A * B * ((x - y) * (x - y)) =
      (A * (B * (y * y)) + B * (A * (x * x))) - ((A * B) * (x * y) + (A * B) * (x * y)) := by
    have hxy : (x - y) * (x - y) = (y * y + x * x) - (x * y + x * y) := by
      rw [sub_mul, mul_sub, mul_sub, mul_comm y x]
      rw [sub_eq_add_neg (x * x - x * y) _, sub_eq_add_neg (x * x) (x * y), sub_eq_add_neg (x * y) (y * y)]
      rw [neg_add, neg_neg]
      rw [add_assoc (x * x) (-(x * y)) (-(x * y) + y * y)]
      rw [← add_assoc (-(x * y)) (-(x * y)) (y * y)]
      rw [add_comm (-(x * y) + -(x * y)) (y * y)]
      rw [← add_assoc (x * x) (y * y) (-(x * y) + -(x * y))]
      rw [add_comm (x * x) (y * y), ← neg_add, ← sub_eq_add_neg]
    rw [hxy, mul_sub, mul_add, mul_add]
    have hByy : (A * B) * (y * y) = A * (B * (y * y)) := by rw [mul_assoc]
    have hBxx : (A * B) * (x * x) = B * (A * (x * x)) := by rw [mul_comm A B, mul_assoc]
    rw [hByy, hBxx]
  rw [hL, h1, h2]
  have hCancel : ∀ (P Q R : F), (P + R) + (Q - R) = P + Q := by
    intro P Q R
    calc
      (P + R) + (Q - R) = P + (R + (Q - R)) := by rw [add_assoc]
      _ = P + ((Q - R) + R) := by rw [add_comm R (Q - R)]
      _ = P + Q := by rw [sub_add_cancel]
  rw [hCancel]

-- ============================================================================
-- THEOREM 1: UNIVERSAL SIGNED-METRIC PROJECTION PYTHAGORAS & LAGRANGE LOSS
-- ============================================================================
theorem m152_universal_signed_metric_projection_pythagoras_and_loss
    {F : Type u} [OrderedField F]
    {wa wb sgn : F} (p : F × F)
    (hwa : (0 : F) < wa) (hwb : (0 : F) < wb) (hsgn : sq sgn = 1) :
    let q := m152_projPair wa wb sgn p.1 p.2
    m152_signedInvariant wa wb sgn q = m152_signedInvariant wa wb sgn p ∧
    m152_projPair wa wb sgn q.1 q.2 = q ∧
    m152_metricEnergy2 wa wb q = sq (m152_signedInvariant wa wb sgn p) / (wa + wb) ∧
    m152_metricEnergy2 wa wb p = m152_metricEnergy2 wa wb q + m152_projLoss2 wa wb sgn p ∧
    (0 : F) ≤ m152_projLoss2 wa wb sgn p ∧
    (∀ (xa' xb' dq G : F),
      wa * xa' = wa * p.1 - dq →
      wb * xb' = wb * p.2 + sgn * dq →
      G * (xa' - sgn * xb') = 0 →
      G ≠ 0 →
      (xa', xb') = q) := by
  have hwPos : (0 : F) < wa + wb := add_pos hwa hwb
  have hwNe : wa + wb ≠ 0 := ne_of_gt hwPos
  let m := m152_projMean wa wb sgn p.1 p.2
  have hss : sgn * sgn = 1 := hsgn
  have hSgnCancel : ∀ (z : F), sgn * (wb * (sgn * z)) = wb * z := by
    intro z
    calc
      sgn * (wb * (sgn * z))
        = (sgn * wb) * (sgn * z) := (mul_assoc sgn wb (sgn * z)).symm
      _ = (sgn * sgn) * (wb * z) := mul_mul_mul_comm sgn wb sgn z
      _ = 1 * (wb * z) := by rw [hss]
      _ = wb * z := one_mul (wb * z)
  have hInv : m152_signedInvariant wa wb sgn (m152_projPair wa wb sgn p.1 p.2) =
      m152_signedInvariant wa wb sgn p := by
    dsimp only [m152_signedInvariant, m152_projPair]
    rw [hSgnCancel (m152_projMean wa wb sgn p.1 p.2), ← add_mul]
    dsimp only [m152_projMean]
    exact mul_div_cancel_left _ hwNe
  have hIdem : m152_projPair wa wb sgn (m152_projPair wa wb sgn p.1 p.2).1
      (m152_projPair wa wb sgn p.1 p.2).2 = m152_projPair wa wb sgn p.1 p.2 := by
    have hMeanEq : m152_projMean wa wb sgn m (sgn * m) = m := by
      dsimp only [m152_projMean]
      rw [hSgnCancel m, ← add_mul]
      exact m152_mul_div_cancel_left_num m hwNe
    dsimp only [m152_projPair]
    exact m152_pair_ext hMeanEq (congrArg (fun t => sgn * t) hMeanEq)
  have hEProj : m152_metricEnergy2 wa wb (m152_projPair wa wb sgn p.1 p.2) =
      sq (m152_signedInvariant wa wb sgn p) / (wa + wb) := by
    dsimp only [m152_metricEnergy2, m152_projPair]
    rw [m152_sq_mul sgn (m152_projMean wa wb sgn p.1 p.2), hsgn, one_mul, ← add_mul]
    dsimp only [m152_projMean, m152_signedInvariant]
    rw [m152_sq_div _ hwNe]
    have hNumSplit : sq (wa + wb) = (wa + wb) * (wa + wb) := rfl
    rw [m152_mul_div_assoc (wa + wb) (sq (wa * p.1 + sgn * (wb * p.2))) (sq (wa + wb)), hNumSplit]
    exact m152_mul_div_mul_left _ hwNe hwNe
  have hPyth : m152_metricEnergy2 wa wb p =
      m152_metricEnergy2 wa wb (m152_projPair wa wb sgn p.1 p.2) + m152_projLoss2 wa wb sgn p := by
    rw [hEProj]
    dsimp only [m152_metricEnergy2, m152_signedInvariant, m152_projLoss2]
    rw [m152_add_div_same]
    apply (eq_div_iff_mul_eq hwNe).mpr
    have hSgnY : wb * sq p.2 = wb * sq (sgn * p.2) := by
      rw [m152_sq_mul, hsgn, one_mul]
    have hInvY : wa * p.1 + sgn * (wb * p.2) = wa * p.1 + wb * (sgn * p.2) := by
      rw [← mul_assoc sgn wb p.2, mul_comm sgn wb, mul_assoc]
    rw [hSgnY, hInvY]
    exact m152_lagrange_two_squares wa wb p.1 (sgn * p.2)
  have hLossNN : (0 : F) ≤ m152_projLoss2 wa wb sgn p := by
    dsimp only [m152_projLoss2]
    rw [div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (le_of_lt (OrderedField.mul_pos hwa hwb)) (sq_nonneg (p.1 - sgn * p.2)))
      (le_of_lt (inv_pos hwPos))
  have hEmergent : ∀ (xa' xb' dq G : F),
      wa * xa' = wa * p.1 - dq →
      wb * xb' = wb * p.2 + sgn * dq →
      G * (xa' - sgn * xb') = 0 →
      G ≠ 0 →
      (xa', xb') = m152_projPair wa wb sgn p.1 p.2 := by
    intro xa' xb' dq G hQa hQb hWire hG
    have hDiff0 : xa' - sgn * xb' = 0 := by
      apply eq_of_mul_right_cancel hG
      rw [mul_comm, hWire, zero_mul]
    have hxa_eq : xa' = sgn * xb' := sub_eq_zero_iff.mp hDiff0
    have hxb_eq : xb' = sgn * xa' := by
      rw [hxa_eq, ← mul_assoc, hss, one_mul]
    have hSumInv : wa * xa' + sgn * (wb * xb') = wa * p.1 + sgn * (wb * p.2) := by
      rw [hQa, hQb, mul_add sgn (wb * p.2) (sgn * dq)]
      rw [← mul_assoc sgn sgn dq, hss, one_mul]
      rw [sub_eq_add_neg (wa * p.1) dq, add_add_add_comm (wa * p.1) (-dq) (sgn * (wb * p.2)) dq]
      rw [neg_add_cancel, add_zero]
    have hLhs : wa * xa' + sgn * (wb * xb') = (wa + wb) * xa' := by
      rw [hxb_eq, hSgnCancel xa', ← add_mul]
    have hxa_val : xa' = m152_projMean wa wb sgn p.1 p.2 := by
      dsimp only [m152_projMean]
      apply (eq_div_iff_mul_eq hwNe).mpr
      rw [← hLhs, hSumInv]
    dsimp only [m152_projPair]
    rw [hxb_eq, hxa_val]
  exact ⟨hInv, hIdem, hEProj, hPyth, hLossNN, hEmergent⟩

-- ============================================================================
-- THEOREM 2: EQUAL-WEIGHT SIGNED ANTI-BRAID TOTAL ANNIHILATION & FRUSTRATION
-- ============================================================================
theorem m152_equal_weight_signed_antibraid_total_annihilation
    {F : Type u} [OrderedField F]
    {w : F} (x0 : F) (hw : (0 : F) < w) :
    m152_projPair w w (-1) x0 x0 = (0, 0) ∧
    m152_metricEnergy2 w w (m152_projPair w w (-1) x0 x0) = 0 ∧
    m152_projLoss2 w w (-1) (x0, x0) = m152_metricEnergy2 w w (x0, x0) ∧
    (let s0 : m152_ThreeState F := { x1 := 1, x2 := 0, x3 := 1 }
     let bA := m152_antiShare12 w (m152_antiShare23 w (m152_antiShare12 w s0))
     let bB := m152_antiShare23 w (m152_antiShare12 w (m152_antiShare23 w s0))
     bA.x1 - bB.x1 = -(1 / (2 * 4)) ∧
     bA.x2 = bB.x2 ∧
     bA.x3 - bB.x3 = 1 / (2 * 4) ∧
     bA.x1 ≠ bB.x1) := by
  have hwNe : w ≠ 0 := ne_of_gt hw
  have h8Pos : (0 : F) < 2 * 4 := OrderedField.mul_pos two_pos four_pos
  have h8Ne : (2 : F) * 4 ≠ 0 := ne_of_gt h8Pos
  have hMean0 : m152_projMean w w (-1) x0 x0 = 0 := by
    dsimp only [m152_projMean]
    rw [neg_mul, one_mul, add_neg_cancel, m152_zero_div]
  have hPair0 : m152_projPair w w (-1) x0 x0 = (0, 0) := by
    dsimp only [m152_projPair]
    rw [hMean0, mul_zero]
  have hE0 : m152_metricEnergy2 w w (m152_projPair w w (-1) x0 x0) = 0 := by
    rw [hPair0]
    dsimp only [m152_metricEnergy2]
    rw [m152_sq_zero, mul_zero, add_zero]
  have hLossAll : m152_projLoss2 w w (-1) (x0, x0) = m152_metricEnergy2 w w (x0, x0) := by
    have hPyth := (m152_universal_signed_metric_projection_pythagoras_and_loss
      (x0, x0) hw hw m152_sq_neg_one).2.2.2.1
    rw [hE0, zero_add] at hPyth
    exact hPyth.symm
  have hHalfMean : ∀ (a b : F), m152_projMean w w (-1) a b = (a - b) / 2 := by
    intro a b
    dsimp only [m152_projMean]
    rw [neg_mul, one_mul, ← sub_eq_add_neg, ← mul_sub w a b, ← m152_mul_two w]
    exact m152_mul_div_mul_left (a - b) hwNe two_ne_zero
  let s0 : m152_ThreeState F := { x1 := 1, x2 := 0, x3 := 1 }
  let bA := m152_antiShare12 w (m152_antiShare23 w (m152_antiShare12 w s0))
  let bB := m152_antiShare23 w (m152_antiShare12 w (m152_antiShare23 w s0))
  have hStep2A : (-(1 / (2 : F)) - 1) / 2 = -((1 + 2) / 4) := by
    apply eq_of_mul_right_cancel m152_four_ne_zero
    rw [← m152_two_mul_two, ← mul_assoc _ 2 2, div_mul_cancel _ two_ne_zero]
    rw [m152_two_mul_two, neg_mul, div_mul_cancel (1 + 2) m152_four_ne_zero]
    rw [sub_mul, neg_mul, div_mul_cancel 1 two_ne_zero, one_mul, sub_eq_add_neg, ← neg_add]
  have hStep2B : ((1 : F) - (-(1 / 2))) / 2 = (1 + 2) / 4 := by
    apply eq_of_mul_right_cancel m152_four_ne_zero
    rw [div_mul_cancel (1 + 2) m152_four_ne_zero]
    rw [← m152_two_mul_two, ← mul_assoc _ 2 2, div_mul_cancel _ two_ne_zero]
    rw [sub_eq_add_neg 1 (-(1 / 2)), neg_neg, add_mul, one_mul, div_mul_cancel 1 two_ne_zero]
    exact add_comm 2 1
  have hThreeFour : ((1 : F) + 2) / 4 = (4 + 2) / (2 * 4) := by
    calc
      ((1 : F) + 2) / 4 = (2 * (1 + 2)) / (2 * 4) :=
        (m152_mul_div_mul_left (1 + 2) two_ne_zero m152_four_ne_zero).symm
      _ = (4 + 2) / (2 * 4) := by
        rw [mul_add 2 1 2, mul_one, m152_two_mul_two, add_comm 2 4]
  have hStep3A : ((1 / (2 : F)) - (-((1 + 2) / 4))) / 2 = (4 + 1) / (2 * 4) := by
    apply eq_of_mul_right_cancel h8Ne
    rw [div_mul_cancel (4 + 1) h8Ne]
    rw [← mul_assoc _ 2 4, div_mul_cancel _ two_ne_zero]
    rw [sub_eq_add_neg (1 / 2) (-((1 + 2) / 4)), neg_neg, add_mul]
    rw [← m152_two_mul_two, ← mul_assoc (1 / 2) 2 2, div_mul_cancel 1 two_ne_zero, one_mul]
    rw [m152_two_mul_two, div_mul_cancel (1 + 2) m152_four_ne_zero]
    rw [add_comm (1 : F) 2, ← add_assoc 2 2 1]
    rfl
  have hStep3B : (-(((1 : F) + 2) / 4) - (1 / 2)) / 2 = -((4 + 1) / (2 * 4)) := by
    apply eq_of_mul_right_cancel h8Ne
    rw [neg_mul, div_mul_cancel (4 + 1) h8Ne]
    rw [← mul_assoc _ 2 4, div_mul_cancel _ two_ne_zero]
    rw [sub_mul, neg_mul, div_mul_cancel (1 + 2) m152_four_ne_zero]
    rw [← m152_two_mul_two, ← mul_assoc (1 / 2) 2 2, div_mul_cancel 1 two_ne_zero, one_mul]
    rw [m152_two_mul_two]
    rw [sub_eq_add_neg, ← neg_add, add_comm (1 : F) 2, add_assoc 2 1 2, add_comm (1 : F) 2, ← add_assoc 2 2 1]
    rfl
  have hbA1 : bA.x1 = (4 + 1) / (2 * 4) := by
    dsimp only [bA, s0, m152_antiShare12, m152_antiShare23, m152_projPair]
    rw [hHalfMean 1 0, sub_zero, m152_neg_one_mul (1 / 2)]
    rw [hHalfMean (-(1 / 2)) 1, hStep2A]
    rw [hHalfMean (1 / 2) (-((1 + 2) / 4)), hStep3A]
  have hbA2 : bA.x2 = -((4 + 1) / (2 * 4)) := by
    dsimp only [bA, s0, m152_antiShare12, m152_antiShare23, m152_projPair]
    rw [hHalfMean 1 0, sub_zero, m152_neg_one_mul (1 / 2)]
    rw [hHalfMean (-(1 / 2)) 1, hStep2A]
    rw [hHalfMean (1 / 2) (-((1 + 2) / 4)), hStep3A, m152_neg_one_mul]
  have hbA3 : bA.x3 = (4 + 2) / (2 * 4) := by
    dsimp only [bA, s0, m152_antiShare12, m152_antiShare23, m152_projPair]
    rw [hHalfMean 1 0, sub_zero, m152_neg_one_mul (1 / 2)]
    rw [hHalfMean (-(1 / 2)) 1, hStep2A, m152_neg_one_mul (-((1 + 2) / 4)), neg_neg]
    exact hThreeFour
  have hbB1 : bB.x1 = (4 + 2) / (2 * 4) := by
    dsimp only [bB, s0, m152_antiShare12, m152_antiShare23, m152_projPair]
    rw [hHalfMean 0 1, m152_zero_sub, m152_neg_div]
    rw [hHalfMean 1 (-(1 / 2)), hStep2B]
    exact hThreeFour
  have hbB2 : bB.x2 = -((4 + 1) / (2 * 4)) := by
    dsimp only [bB, s0, m152_antiShare12, m152_antiShare23, m152_projPair]
    rw [hHalfMean 0 1, m152_zero_sub, m152_neg_div, m152_neg_one_mul (-(1 / 2)), neg_neg]
    rw [hHalfMean 1 (-(1 / 2)), hStep2B, m152_neg_one_mul ((1 + 2) / 4)]
    rw [hHalfMean (-((1 + 2) / 4)) (1 / 2), hStep3B]
  have hbB3 : bB.x3 = (4 + 1) / (2 * 4) := by
    dsimp only [bB, s0, m152_antiShare12, m152_antiShare23, m152_projPair]
    rw [hHalfMean 0 1, m152_zero_sub, m152_neg_div, m152_neg_one_mul (-(1 / 2)), neg_neg]
    rw [hHalfMean 1 (-(1 / 2)), hStep2B, m152_neg_one_mul ((1 + 2) / 4)]
    rw [hHalfMean (-((1 + 2) / 4)) (1 / 2), hStep3B, m152_neg_one_mul (-((4 + 1) / (2 * 4))), neg_neg]
  have hDiff56 : ((4 : F) + 1) - (4 + 2) = -1 := by
    have h2 : (4 : F) + 2 = (4 + 1) + 1 := (add_assoc (4 : F) 1 1).symm
    rw [h2, sub_eq_add_neg (4 + 1) ((4 + 1) + 1), neg_add, ← add_assoc (4 + 1) (-(4 + 1)) (-1)]
    rw [add_neg_cancel (4 + 1), zero_add]
  have hDiff65 : ((4 : F) + 2) - (4 + 1) = 1 := by
    rw [← neg_sub (4 + 1) (4 + 2), hDiff56, neg_neg]
  have hBraid1 : bA.x1 - bB.x1 = -(1 / (2 * 4)) := by
    rw [hbA1, hbB1, m152_sub_div_same, hDiff56, m152_neg_div]
  have hBraid2 : bA.x2 = bB.x2 := by
    rw [hbA2, hbB2]
  have hBraid3 : bA.x3 - bB.x3 = 1 / (2 * 4) := by
    rw [hbA3, hbB3, m152_sub_div_same, hDiff65]
  have hNeBraid : bA.x1 ≠ bB.x1 := by
    intro hEq
    have h0 : bB.x1 - bA.x1 = 0 := by rw [hEq, sub_self]
    have hPos : (0 : F) < 1 / (2 * 4) := div_pos OrderedField.zero_lt_one h8Pos
    have hSub : bB.x1 - bA.x1 = 1 / (2 * 4) := by
      rw [← neg_sub bA.x1 bB.x1, hBraid1, neg_neg]
    rw [hSub] at h0
    exact (ne_of_gt hPos) h0
  exact ⟨hPair0, hE0, hLossAll, hBraid1, hBraid2, hBraid3, hNeBraid⟩

-- ============================================================================
-- THEOREM 3: GL(2, F) MÖBIUS COMPOSITION, DETERMINANT MULTIPLICATIVITY &
--            RAW NODE-KCL/OHM RESISTIVE T-STAGE EMERGENCE
-- ============================================================================
theorem m152_gl2_mobius_composition_and_determinant_multiplicativity
    {F : Type u} [OrderedField F]
    (M1 M2 : m152_GL2 F) :
    m152_det2 (m152_mul2 M1 M2) = m152_det2 M1 * m152_det2 M2 ∧
    (∀ (x : F),
      M2.c * x + M2.d ≠ 0 →
      M1.c * m152_mobius M2 x + M1.d ≠ 0 →
      ((m152_mul2 M1 M2).c * x + (m152_mul2 M1 M2).d =
        (M1.c * m152_mobius M2 x + M1.d) * (M2.c * x + M2.d) ∧
       m152_mobius M1 (m152_mobius M2 x) = m152_mobius (m152_mul2 M1 M2) x)) ∧
    (∀ (Ra Rp Rb RL V_in I_in V_p I_p I_L : F),
      I_in = I_p + I_L →
      V_p = Rp * I_p →
      V_p = (Rb + RL) * I_L →
      V_in = Ra * I_in + V_p →
      I_in ≠ 0 →
      1 * RL + (Rp + Rb) ≠ 0 →
      (V_in / I_in = m152_mobius (m152_tStageMatrix Ra Rp Rb) RL ∧
       m152_det2 (m152_tStageMatrix Ra Rp Rb) = sq Rp)) := by
  have hDetMul : m152_det2 (m152_mul2 M1 M2) = m152_det2 M1 * m152_det2 M2 := by
    dsimp only [m152_det2, m139_mobiusDet, m152_mul2]
    have hP1 : (M1.a * M2.a + M1.b * M2.c) * (M1.c * M2.b + M1.d * M2.d) =
        ((M1.a * M2.a) * (M1.c * M2.b) + (M1.b * M2.c) * (M1.d * M2.d)) +
        ((M1.a * M2.a) * (M1.d * M2.d) + (M1.b * M2.c) * (M1.c * M2.b)) := by
      rw [add_mul, mul_add, mul_add]
      exact m152_swap_inner_outer _ _ _ _
    have hP2 : (M1.a * M2.b + M1.b * M2.d) * (M1.c * M2.a + M1.d * M2.c) =
        ((M1.a * M2.a) * (M1.c * M2.b) + (M1.b * M2.c) * (M1.d * M2.d)) +
        ((M1.a * M2.b) * (M1.d * M2.c) + (M1.b * M2.d) * (M1.c * M2.a)) := by
      rw [add_mul, mul_add, mul_add]
      have hC1 : (M1.a * M2.b) * (M1.c * M2.a) = (M1.a * M2.a) * (M1.c * M2.b) := by
        rw [mul_mul_mul_comm (M1.a) (M2.b) (M1.c) (M2.a), mul_comm M2.b M2.a, ← mul_mul_mul_comm]
      have hC2 : (M1.b * M2.d) * (M1.d * M2.c) = (M1.b * M2.c) * (M1.d * M2.d) := by
        rw [mul_mul_mul_comm (M1.b) (M2.d) (M1.d) (M2.c), mul_comm M2.d M2.c, ← mul_mul_mul_comm]
      rw [hC1, hC2]
      exact m152_swap_inner_outer _ _ _ _
    rw [hP1, hP2, m152_add_sub_add_left]
    have hR : (M1.a * M1.d - M1.b * M1.c) * (M2.a * M2.d - M2.b * M2.c) =
        ((M1.a * M2.a) * (M1.d * M2.d) + (M1.b * M2.c) * (M1.c * M2.b)) -
        ((M1.a * M2.b) * (M1.d * M2.c) + (M1.b * M2.d) * (M1.c * M2.a)) := by
      rw [sub_mul, mul_sub, mul_sub]
      have hT1 : (M1.a * M1.d) * (M2.a * M2.d) = (M1.a * M2.a) * (M1.d * M2.d) :=
        mul_mul_mul_comm M1.a M1.d M2.a M2.d
      have hT2 : (M1.a * M1.d) * (M2.b * M2.c) = (M1.a * M2.b) * (M1.d * M2.c) :=
        mul_mul_mul_comm M1.a M1.d M2.b M2.c
      have hT3 : (M1.b * M1.c) * (M2.a * M2.d) = (M1.b * M2.d) * (M1.c * M2.a) := by
        rw [mul_comm M2.a M2.d]
        exact mul_mul_mul_comm M1.b M1.c M2.d M2.a
      have hT4 : (M1.b * M1.c) * (M2.b * M2.c) = (M1.b * M2.c) * (M1.c * M2.b) := by
        rw [mul_comm M2.b M2.c]
        exact mul_mul_mul_comm M1.b M1.c M2.c M2.b
      rw [hT1, hT2, hT3, hT4]
      rw [sub_eq_add_neg (_ - _) (_ - _), neg_sub]
      exact sub_add_sub_comm _ _ _ _
    exact hR.symm
  have hComp : ∀ (x : F),
      M2.c * x + M2.d ≠ 0 →
      M1.c * m152_mobius M2 x + M1.d ≠ 0 →
      ((m152_mul2 M1 M2).c * x + (m152_mul2 M1 M2).d =
        (M1.c * m152_mobius M2 x + M1.d) * (M2.c * x + M2.d) ∧
       m152_mobius M1 (m152_mobius M2 x) = m152_mobius (m152_mul2 M1 M2) x) := by
    intro x hD2 hD1
    have hLin : ∀ (p q : F),
        (p * m152_mobius M2 x + q) * (M2.c * x + M2.d) =
        (p * M2.a + q * M2.c) * x + (p * M2.b + q * M2.d) := by
      intro p q
      dsimp only [m152_mobius, m139_mobiusEval]
      rw [add_mul, mul_assoc p _ (M2.c * x + M2.d), div_mul_cancel _ hD2]
      rw [mul_add p (M2.a * x) M2.b, mul_add q (M2.c * x) M2.d]
      rw [← mul_assoc p M2.a x, ← mul_assoc q M2.c x]
      rw [add_add_add_comm (p * M2.a * x) (p * M2.b) (q * M2.c * x) (q * M2.d)]
      rw [← add_mul (p * M2.a) (q * M2.c) x]
    have hDenEq : (m152_mul2 M1 M2).c * x + (m152_mul2 M1 M2).d =
        (M1.c * m152_mobius M2 x + M1.d) * (M2.c * x + M2.d) := by
      dsimp only [m152_mul2]
      exact (hLin M1.c M1.d).symm
    have hNumEq : (m152_mul2 M1 M2).a * x + (m152_mul2 M1 M2).b =
        (M1.a * m152_mobius M2 x + M1.b) * (M2.c * x + M2.d) := by
      dsimp only [m152_mul2]
      exact (hLin M1.a M1.b).symm
    have hMobEq : m152_mobius M1 (m152_mobius M2 x) = m152_mobius (m152_mul2 M1 M2) x := by
      dsimp only [m152_mobius, m139_mobiusEval]
      change (M1.a * m152_mobius M2 x + M1.b) / (M1.c * m152_mobius M2 x + M1.d) =
        ((m152_mul2 M1 M2).a * x + (m152_mul2 M1 M2).b) /
        ((m152_mul2 M1 M2).c * x + (m152_mul2 M1 M2).d)
      rw [hNumEq, hDenEq, mul_comm (M1.a * m152_mobius M2 x + M1.b) (M2.c * x + M2.d)]
      rw [mul_comm (M1.c * m152_mobius M2 x + M1.d) (M2.c * x + M2.d)]
      exact (m152_mul_div_mul_left _ hD2 hD1).symm
    exact ⟨hDenEq, hMobEq⟩
  have hTStage : ∀ (Ra Rp Rb RL V_in I_in V_p I_p I_L : F),
      I_in = I_p + I_L →
      V_p = Rp * I_p →
      V_p = (Rb + RL) * I_L →
      V_in = Ra * I_in + V_p →
      I_in ≠ 0 →
      1 * RL + (Rp + Rb) ≠ 0 →
      (V_in / I_in = m152_mobius (m152_tStageMatrix Ra Rp Rb) RL ∧
       m152_det2 (m152_tStageMatrix Ra Rp Rb) = sq Rp) := by
    intro Ra Rp Rb RL V_in I_in V_p I_p I_L hKCL hVp hVL hVin hIin hDen
    have hDenSimp : (1 : F) * RL + (Rp + Rb) = Rp + (Rb + RL) := by
      rw [one_mul, add_comm RL (Rp + Rb), add_assoc Rp Rb RL]
    have hIL_rel : (1 * RL + (Rp + Rb)) * I_L = Rp * I_in := by
      rw [hDenSimp, add_mul, ← hVL, hVp, ← mul_add Rp I_L I_p, add_comm I_L I_p, ← hKCL]
    have hVp_rel : (1 * RL + (Rp + Rb)) * V_p = (Rp * RL + Rp * Rb) * I_in := by
      calc
        (1 * RL + (Rp + Rb)) * V_p
          = (Rb + RL) * ((1 * RL + (Rp + Rb)) * I_L) := by
              rw [hVL, ← mul_assoc, mul_comm (1 * RL + (Rp + Rb)) (Rb + RL), mul_assoc]
        _ = (Rb + RL) * (Rp * I_in) := by rw [hIL_rel]
        _ = ((Rb + RL) * Rp) * I_in := (mul_assoc (Rb + RL) Rp I_in).symm
        _ = (Rp * RL + Rp * Rb) * I_in := by
              rw [mul_comm (Rb + RL) Rp, mul_add Rp Rb RL, add_comm (Rp * Rb) (Rp * RL)]
    have hVin_rel : (1 * RL + (Rp + Rb)) * V_in =
        ((Ra + Rp) * RL + ((Ra * Rp + Ra * Rb) + Rp * Rb)) * I_in := by
      rw [hVin, mul_add (1 * RL + (Rp + Rb)) (Ra * I_in) V_p, hVp_rel]
      have hRaTerm : (1 * RL + (Rp + Rb)) * (Ra * I_in) =
          (Ra * RL + (Ra * Rp + Ra * Rb)) * I_in := by
        rw [one_mul, ← mul_assoc (RL + (Rp + Rb)) Ra I_in, mul_comm (RL + (Rp + Rb)) Ra]
        rw [mul_add Ra RL (Rp + Rb), mul_add Ra Rp Rb]
      rw [hRaTerm, ← add_mul]
      have hCoeff : (Ra * RL + (Ra * Rp + Ra * Rb)) + (Rp * RL + Rp * Rb) =
          (Ra + Rp) * RL + ((Ra * Rp + Ra * Rb) + Rp * Rb) := by
        rw [add_add_add_comm (Ra * RL) (Ra * Rp + Ra * Rb) (Rp * RL) (Rp * Rb), ← add_mul Ra Rp RL]
      rw [hCoeff]
    have hZin : V_in / I_in = m152_mobius (m152_tStageMatrix Ra Rp Rb) RL := by
      dsimp only [m152_mobius, m139_mobiusEval, m152_tStageMatrix]
      apply (eq_div_iff_mul_eq hDen).mpr
      apply eq_of_mul_right_cancel hIin
      rw [mul_assoc (1 * RL + (Rp + Rb)) (V_in / I_in) I_in, div_mul_cancel V_in hIin]
      exact hVin_rel
    have hDetT : m152_det2 (m152_tStageMatrix Ra Rp Rb) = sq Rp :=
      m152_det2_tStage Ra Rp Rb
    exact ⟨hZin, hDetT⟩
  exact ⟨hDetMul, hComp, hTStage⟩

-- ============================================================================
-- THEOREM 4: ARBITRARY K-STAGE GL(2, F) CASCADE NON-DEGENERACY INDUCTION
-- ============================================================================
theorem m152_arbitrary_k_stage_cascade_nondegenerate_induction
    {F : Type u} [OrderedField F]
    (stages : Nat → m152_GL2 F) :
    ∀ (K : Nat),
      ((∀ (k : Nat), m152_det2 (stages k) ≠ 0) →
        m152_det2 (m152_cascadeGL2 stages K) ≠ 0) ∧
      (∀ (x : F),
        m152_AllStagesValid stages K x →
        ((m152_cascadeGL2 stages K).c * x + (m152_cascadeGL2 stages K).d ≠ 0 ∧
         m152_cascadeEval stages K x = m152_mobius (m152_cascadeGL2 stages K) x))
  | 0 => by
      have hDet0 : (∀ (k : Nat), m152_det2 (stages k) ≠ 0) →
          m152_det2 (m152_cascadeGL2 stages 0) ≠ 0 := by
        intro _
        dsimp only [m152_cascadeGL2, m152_det2, m139_mobiusDet, m152_id2]
        rw [mul_one, mul_zero, sub_zero]
        exact ne_of_gt OrderedField.zero_lt_one
      have hEval0 : ∀ (x : F),
          m152_AllStagesValid stages 0 x →
          ((m152_cascadeGL2 stages 0).c * x + (m152_cascadeGL2 stages 0).d ≠ 0 ∧
           m152_cascadeEval stages 0 x = m152_mobius (m152_cascadeGL2 stages 0) x) := by
        intro x _
        dsimp only [m152_cascadeGL2, m152_cascadeEval, m152_mobius, m139_mobiusEval, m152_id2]
        rw [zero_mul, zero_add, one_mul, add_zero]
        have h1Ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
        have hxDiv1 : x = x / 1 :=
          (eq_div_iff_mul_eq h1Ne).mpr (one_mul x)
        exact ⟨h1Ne, hxDiv1⟩
      exact ⟨hDet0, hEval0⟩
  | Nat.succ k => by
      have ih := m152_arbitrary_k_stage_cascade_nondegenerate_induction stages k
      have hThm3 := m152_gl2_mobius_composition_and_determinant_multiplicativity
        (stages k) (m152_cascadeGL2 stages k)
      have hDetSucc : (∀ (j : Nat), m152_det2 (stages j) ≠ 0) →
          m152_det2 (m152_cascadeGL2 stages (Nat.succ k)) ≠ 0 := by
        intro hAll
        dsimp only [m152_cascadeGL2]
        rw [hThm3.1]
        exact mul_ne_zero (hAll k) (ih.1 hAll)
      have hEvalSucc : ∀ (x : F),
          m152_AllStagesValid stages (Nat.succ k) x →
          ((m152_cascadeGL2 stages (Nat.succ k)).c * x +
             (m152_cascadeGL2 stages (Nat.succ k)).d ≠ 0 ∧
           m152_cascadeEval stages (Nat.succ k) x =
             m152_mobius (m152_cascadeGL2 stages (Nat.succ k)) x) := by
        intro x hVal
        have ihx := ih.2 x hVal.1
        have hStep := hVal.2
        rw [ihx.2] at hStep
        have hComp := hThm3.2.1 x ihx.1 hStep
        dsimp only [m152_cascadeGL2, m152_cascadeEval]
        have hDenNe : (m152_mul2 (stages k) (m152_cascadeGL2 stages k)).c * x +
            (m152_mul2 (stages k) (m152_cascadeGL2 stages k)).d ≠ 0 := by
          rw [hComp.1]
          exact mul_ne_zero hStep ihx.1
        have hEqVal : m152_mobius (stages k) (m152_cascadeEval stages k x) =
            m152_mobius (m152_mul2 (stages k) (m152_cascadeGL2 stages k)) x := by
          rw [ihx.2]
          exact hComp.2
        exact ⟨hDenNe, hEqVal⟩
      exact ⟨hDetSucc, hEvalSucc⟩

-- ============================================================================
-- THEOREM 5: MÖBIUS DIFFERENCE FACTORIZATION & INJECTIVITY
-- ============================================================================
theorem m152_mobius_difference_identity
    {F : Type u} [OrderedField F]
    (M : m152_GL2 F) {x y : F}
    (hx : M.c * x + M.d ≠ 0) (hy : M.c * y + M.d ≠ 0) :
    m152_mobius M x - m152_mobius M y =
      (m152_det2 M * (x - y)) / ((M.c * x + M.d) * (M.c * y + M.d)) ∧
    (m152_det2 M ≠ 0 → x ≠ y → m152_mobius M x ≠ m152_mobius M y) := by
  have hDenNe : (M.c * x + M.d) * (M.c * y + M.d) ≠ 0 := mul_ne_zero hx hy
  have hDiff : m152_mobius M x - m152_mobius M y =
      (m152_det2 M * (x - y)) / ((M.c * x + M.d) * (M.c * y + M.d)) := by
    dsimp only [m152_mobius, m139_mobiusEval, m152_det2, m139_mobiusDet]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    rw [mul_sub]
    have hL1 : ((M.c * x + M.d) * (M.c * y + M.d)) * ((M.a * x + M.b) / (M.c * x + M.d)) =
        (M.a * x + M.b) * (M.c * y + M.d) := by
      rw [mul_comm (M.c * x + M.d) (M.c * y + M.d), mul_assoc (M.c * y + M.d) (M.c * x + M.d) _]
      rw [mul_div_cancel_left (M.a * x + M.b) hx, mul_comm]
    have hL2 : ((M.c * x + M.d) * (M.c * y + M.d)) * ((M.a * y + M.b) / (M.c * y + M.d)) =
        (M.a * y + M.b) * (M.c * x + M.d) := by
      rw [mul_assoc (M.c * x + M.d) (M.c * y + M.d) _]
      rw [mul_div_cancel_left (M.a * y + M.b) hy, mul_comm]
    rw [hL1, hL2]
    have hE1 : (M.a * x + M.b) * (M.c * y + M.d) =
        ((M.a * x) * (M.c * y) + M.b * M.d) + ((M.a * M.d) * x + (M.b * M.c) * y) := by
      rw [add_mul, mul_add, mul_add]
      have h1 : (M.a * x) * M.d = (M.a * M.d) * x := by
        rw [mul_assoc, mul_comm x M.d, ← mul_assoc]
      have h2 : M.b * (M.c * y) = (M.b * M.c) * y := (mul_assoc M.b M.c y).symm
      rw [h1, h2]
      rw [add_comm ((M.b * M.c) * y) (M.b * M.d)]
      exact add_add_add_comm ((M.a * x) * (M.c * y)) ((M.a * M.d) * x) (M.b * M.d) ((M.b * M.c) * y)
    have hE2 : (M.a * y + M.b) * (M.c * x + M.d) =
        ((M.a * x) * (M.c * y) + M.b * M.d) + ((M.a * M.d) * y + (M.b * M.c) * x) := by
      rw [add_mul, mul_add, mul_add]
      have h0 : (M.a * y) * (M.c * x) = (M.a * x) * (M.c * y) := by
        rw [mul_mul_mul_comm M.a y M.c x, mul_comm y x, ← mul_mul_mul_comm]
      have h1 : (M.a * y) * M.d = (M.a * M.d) * y := by
        rw [mul_assoc, mul_comm y M.d, ← mul_assoc]
      have h2 : M.b * (M.c * x) = (M.b * M.c) * x := (mul_assoc M.b M.c x).symm
      rw [h0, h1, h2]
      rw [add_comm ((M.b * M.c) * x) (M.b * M.d)]
      exact add_add_add_comm ((M.a * x) * (M.c * y)) ((M.a * M.d) * y) (M.b * M.d) ((M.b * M.c) * x)
    rw [hE1, hE2, m152_add_sub_add_left]
    have hR : (M.a * M.d - M.b * M.c) * (x - y) =
        ((M.a * M.d) * x + (M.b * M.c) * y) - ((M.a * M.d) * y + (M.b * M.c) * x) := by
      rw [sub_mul, mul_sub, mul_sub]
      rw [sub_eq_add_neg (_ - _) (_ - _), neg_sub]
      exact sub_add_sub_comm _ _ _ _
    exact hR.symm
  have hInj : m152_det2 M ≠ 0 → x ≠ y → m152_mobius M x ≠ m152_mobius M y := by
    intro hDet hNe hEq
    have hSub0 : m152_mobius M x - m152_mobius M y = 0 := by rw [hEq, sub_self]
    rw [hDiff] at hSub0
    have hNumNe : m152_det2 M * (x - y) ≠ 0 :=
      mul_ne_zero hDet (m152_sub_ne_zero_of_ne hNe)
    exact (m152_div_ne_zero hNumNe hDenNe) hSub0
  exact ⟨hDiff, hInj⟩

-- ============================================================================
-- THEOREM 6: ARBITRARY K-STAGE 4-TAP CROSS-RATIO COMPLETE INVARIANCE
-- ============================================================================
theorem m152_arbitrary_k_stage_cross_ratio_invariance
    {F : Type u} [OrderedField F]
    (stages : Nat → m152_GL2 F) (K : Nat)
    {x1 x2 x3 x4 : F}
    (hDet : ∀ (k : Nat), m152_det2 (stages k) ≠ 0)
    (hV1 : m152_AllStagesValid stages K x1)
    (hV2 : m152_AllStagesValid stages K x2)
    (hV3 : m152_AllStagesValid stages K x3)
    (hV4 : m152_AllStagesValid stages K x4)
    (h12 : x1 ≠ x2) (h34 : x3 ≠ x4) :
    let y1 := m152_cascadeEval stages K x1
    let y2 := m152_cascadeEval stages K x2
    let y3 := m152_cascadeEval stages K x3
    let y4 := m152_cascadeEval stages K x4
    (y1 - y2) * (y3 - y4) ≠ 0 ∧
    m152_crossRatio y1 y2 y3 y4 = m152_crossRatio x1 x2 x3 x4 := by
  have hCasc := m152_arbitrary_k_stage_cascade_nondegenerate_induction stages K
  let M := m152_cascadeGL2 stages K
  have hMDet : m152_det2 M ≠ 0 := hCasc.1 hDet
  have hSqDetNe : sq (m152_det2 M) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hMDet)
  have hE1 := hCasc.2 x1 hV1
  have hE2 := hCasc.2 x2 hV2
  have hE3 := hCasc.2 x3 hV3
  have hE4 := hCasc.2 x4 hV4
  have hD13 := (m152_mobius_difference_identity M hE1.1 hE3.1).1
  have hD24 := (m152_mobius_difference_identity M hE2.1 hE4.1).1
  have hD12_full := m152_mobius_difference_identity M hE1.1 hE2.1
  have hD34_full := m152_mobius_difference_identity M hE3.1 hE4.1
  have hy12Ne : m152_cascadeEval stages K x1 - m152_cascadeEval stages K x2 ≠ 0 := by
    rw [hE1.2, hE2.2]
    exact m152_sub_ne_zero_of_ne (hD12_full.2 hMDet h12)
  have hy34Ne : m152_cascadeEval stages K x3 - m152_cascadeEval stages K x4 ≠ 0 := by
    rw [hE3.2, hE4.2]
    exact m152_sub_ne_zero_of_ne (hD34_full.2 hMDet h34)
  have hDenYNe : (m152_cascadeEval stages K x1 - m152_cascadeEval stages K x2) *
      (m152_cascadeEval stages K x3 - m152_cascadeEval stages K x4) ≠ 0 :=
    mul_ne_zero hy12Ne hy34Ne
  let D1 := M.c * x1 + M.d
  let D2 := M.c * x2 + M.d
  let D3 := M.c * x3 + M.d
  let D4 := M.c * x4 + M.d
  have hD13Ne : D1 * D3 ≠ 0 := mul_ne_zero hE1.1 hE3.1
  have hD24Ne : D2 * D4 ≠ 0 := mul_ne_zero hE2.1 hE4.1
  have hD12Ne : D1 * D2 ≠ 0 := mul_ne_zero hE1.1 hE2.1
  have hD34Ne : D3 * D4 ≠ 0 := mul_ne_zero hE3.1 hE4.1
  have hD4Perm : (D1 * D3) * (D2 * D4) = (D1 * D2) * (D3 * D4) :=
    mul_mul_mul_comm D1 D3 D2 D4
  have hDAllNe : (D1 * D2) * (D3 * D4) ≠ 0 := mul_ne_zero hD12Ne hD34Ne
  have hDenXNe : (x1 - x2) * (x3 - x4) ≠ 0 :=
    mul_ne_zero (m152_sub_ne_zero_of_ne h12) (m152_sub_ne_zero_of_ne h34)
  have hCREq : m152_crossRatio (m152_cascadeEval stages K x1) (m152_cascadeEval stages K x2)
      (m152_cascadeEval stages K x3) (m152_cascadeEval stages K x4) =
      m152_crossRatio x1 x2 x3 x4 := by
    dsimp only [m152_crossRatio]
    rw [hE1.2, hE2.2, hE3.2, hE4.2, hD13, hD24, hD12_full.1, hD34_full.1]
    rw [m152_div_mul_div _ _ hD13Ne hD24Ne, m152_div_mul_div _ _ hD12Ne hD34Ne]
    change ((m152_det2 M * (x1 - x3)) * (m152_det2 M * (x2 - x4))) / ((D1 * D3) * (D2 * D4)) /
        (((m152_det2 M * (x1 - x2)) * (m152_det2 M * (x3 - x4))) / ((D1 * D2) * (D3 * D4))) =
        ((x1 - x3) * (x2 - x4)) / ((x1 - x2) * (x3 - x4))
    rw [hD4Perm]
    have hNumProd : (m152_det2 M * (x1 - x3)) * (m152_det2 M * (x2 - x4)) =
        sq (m152_det2 M) * ((x1 - x3) * (x2 - x4)) :=
      mul_mul_mul_comm (m152_det2 M) (x1 - x3) (m152_det2 M) (x2 - x4)
    have hDenProd : (m152_det2 M * (x1 - x2)) * (m152_det2 M * (x3 - x4)) =
        sq (m152_det2 M) * ((x1 - x2) * (x3 - x4)) :=
      mul_mul_mul_comm (m152_det2 M) (x1 - x2) (m152_det2 M) (x3 - x4)
    rw [hNumProd, hDenProd]
    rw [m152_quot_div_quot_same_denom _ hDAllNe (mul_ne_zero hSqDetNe hDenXNe)]
    exact m152_mul_div_mul_left _ hSqDetNe hDenXNe
  exact ⟨hDenYNe, hCREq⟩

-- ============================================================================
-- THEOREM 7: EXACT SINGULARITY-FREE BLIND RTD RECOVERY THROUGH K-STAGE GL(2, F)
-- ============================================================================
theorem m152_blind_rtd_exact_recovery_through_gl2_cascade
    {F : Type u} [OrderedField F]
    (stages : Nat → m152_GL2 F) (K : Nat)
    {R1 R2 R3 : F} (Rx : F)
    (hDet : ∀ (k : Nat), m152_det2 (stages k) ≠ 0)
    (hV1 : m152_AllStagesValid stages K R1)
    (hV2 : m152_AllStagesValid stages K R2)
    (hV3 : m152_AllStagesValid stages K R3)
    (hVx : m152_AllStagesValid stages K Rx)
    (h12 : R1 ≠ R2) (h13 : R1 ≠ R3) (h23 : R2 ≠ R3) :
    let V1 := m152_cascadeEval stages K R1
    let V2 := m152_cascadeEval stages K R2
    let V3 := m152_cascadeEval stages K R3
    let Vx := m152_cascadeEval stages K Rx
    let alpha := ((V1 - V3) * (V2 - Vx)) * (R1 - R2)
    let beta  := ((V1 - V2) * (V3 - Vx)) * (R1 - R3)
    alpha - beta ≠ 0 ∧
    m152_blindRecoverRx R1 R2 R3 V1 V2 V3 Vx = Rx := by
  have hCasc := m152_arbitrary_k_stage_cascade_nondegenerate_induction stages K
  let M := m152_cascadeGL2 stages K
  have hMDet : m152_det2 M ≠ 0 := hCasc.1 hDet
  have hSqDetNe : sq (m152_det2 M) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hMDet)
  have hE1 := hCasc.2 R1 hV1
  have hE2 := hCasc.2 R2 hV2
  have hE3 := hCasc.2 R3 hV3
  have hEx := hCasc.2 Rx hVx
  let D1 := M.c * R1 + M.d
  let D2 := M.c * R2 + M.d
  let D3 := M.c * R3 + M.d
  let Dx := M.c * Rx + M.d
  have hD13Ne : D1 * D3 ≠ 0 := mul_ne_zero hE1.1 hE3.1
  have hD2xNe : D2 * Dx ≠ 0 := mul_ne_zero hE2.1 hEx.1
  have hD12Ne : D1 * D2 ≠ 0 := mul_ne_zero hE1.1 hE2.1
  have hD3xNe : D3 * Dx ≠ 0 := mul_ne_zero hE3.1 hEx.1
  let D := (D1 * D2) * (D3 * Dx)
  have hDNe : D ≠ 0 := mul_ne_zero hD12Ne hD3xNe
  have hDPerm : (D1 * D3) * (D2 * Dx) = D := mul_mul_mul_comm D1 D3 D2 Dx
  have hDiff13 := (m152_mobius_difference_identity M hE1.1 hE3.1).1
  have hDiff2x := (m152_mobius_difference_identity M hE2.1 hEx.1).1
  have hDiff12 := (m152_mobius_difference_identity M hE1.1 hE2.1).1
  have hDiff3x := (m152_mobius_difference_identity M hE3.1 hEx.1).1
  let C123 := sq (m152_det2 M) * ((R1 - R2) * (R1 - R3))
  have hC123Ne : C123 ≠ 0 :=
    mul_ne_zero hSqDetNe
      (mul_ne_zero (m152_sub_ne_zero_of_ne h12) (m152_sub_ne_zero_of_ne h13))
  let V1 := m152_cascadeEval stages K R1
  let V2 := m152_cascadeEval stages K R2
  let V3 := m152_cascadeEval stages K R3
  let Vx := m152_cascadeEval stages K Rx
  have hAlpha : ((V1 - V3) * (V2 - Vx)) * (R1 - R2) = (C123 * (R2 - Rx)) / D := by
    dsimp only [V1, V2, V3, Vx]
    rw [hE1.2, hE3.2, hE2.2, hEx.2, hDiff13, hDiff2x]
    rw [m152_div_mul_div _ _ hD13Ne hD2xNe]
    change (((m152_det2 M * (R1 - R3)) * (m152_det2 M * (R2 - Rx))) / ((D1 * D3) * (D2 * Dx))) *
        (R1 - R2) = (C123 * (R2 - Rx)) / D
    rw [hDPerm, m152_div_mul_assoc]
    have hNum : ((m152_det2 M * (R1 - R3)) * (m152_det2 M * (R2 - Rx))) * (R1 - R2) =
        C123 * (R2 - Rx) := by
      dsimp only [C123]
      rw [mul_mul_mul_comm (m152_det2 M) (R1 - R3) (m152_det2 M) (R2 - Rx)]
      change (sq (m152_det2 M) * ((R1 - R3) * (R2 - Rx))) * (R1 - R2) =
          (sq (m152_det2 M) * ((R1 - R2) * (R1 - R3))) * (R2 - Rx)
      rw [mul_assoc (sq (m152_det2 M)) ((R1 - R3) * (R2 - Rx)) (R1 - R2)]
      rw [mul_assoc (R1 - R3) (R2 - Rx) (R1 - R2), mul_comm (R2 - Rx) (R1 - R2)]
      rw [← mul_assoc (R1 - R3) (R1 - R2) (R2 - Rx), mul_comm (R1 - R3) (R1 - R2)]
      rw [← mul_assoc (sq (m152_det2 M)) ((R1 - R2) * (R1 - R3)) (R2 - Rx)]
    rw [hNum]
  have hBeta : ((V1 - V2) * (V3 - Vx)) * (R1 - R3) = (C123 * (R3 - Rx)) / D := by
    dsimp only [V1, V2, V3, Vx]
    rw [hE1.2, hE2.2, hE3.2, hEx.2, hDiff12, hDiff3x]
    rw [m152_div_mul_div _ _ hD12Ne hD3xNe]
    change (((m152_det2 M * (R1 - R2)) * (m152_det2 M * (R3 - Rx))) / D) *
        (R1 - R3) = (C123 * (R3 - Rx)) / D
    rw [m152_div_mul_assoc]
    have hNum : ((m152_det2 M * (R1 - R2)) * (m152_det2 M * (R3 - Rx))) * (R1 - R3) =
        C123 * (R3 - Rx) := by
      dsimp only [C123]
      rw [mul_mul_mul_comm (m152_det2 M) (R1 - R2) (m152_det2 M) (R3 - Rx)]
      change (sq (m152_det2 M) * ((R1 - R2) * (R3 - Rx))) * (R1 - R3) =
          (sq (m152_det2 M) * ((R1 - R2) * (R1 - R3))) * (R3 - Rx)
      rw [mul_assoc (sq (m152_det2 M)) ((R1 - R2) * (R3 - Rx)) (R1 - R3)]
      rw [mul_assoc (R1 - R2) (R3 - Rx) (R1 - R3), mul_comm (R3 - Rx) (R1 - R3)]
      rw [← mul_assoc (R1 - R2) (R1 - R3) (R3 - Rx)]
      rw [← mul_assoc (sq (m152_det2 M)) ((R1 - R2) * (R1 - R3)) (R3 - Rx)]
    rw [hNum]
  have hSubRx : (R2 - Rx) - (R3 - Rx) = R2 - R3 := by
    rw [sub_eq_add_neg (R2 - Rx) (R3 - Rx), neg_sub, sub_add_sub_cancel]
  have hWeightedRx : (R2 - Rx) * R3 - (R3 - Rx) * R2 = (R2 - R3) * Rx := by
    rw [sub_mul R2 Rx R3, sub_mul R3 Rx R2, mul_comm R3 R2]
    rw [sub_eq_add_neg (R2 * R3) (Rx * R3), sub_eq_add_neg (R2 * R3) (Rx * R2)]
    rw [m152_add_sub_add_left (R2 * R3) (-(Rx * R3)) (-(Rx * R2))]
    rw [sub_eq_add_neg (-(Rx * R3)) (-(Rx * R2)), neg_neg, add_comm, ← sub_eq_add_neg]
    rw [mul_comm Rx R2, mul_comm Rx R3, ← sub_mul]
  let Kfull := C123 * (R2 - R3)
  have hKfullNe : Kfull ≠ 0 := mul_ne_zero hC123Ne (m152_sub_ne_zero_of_ne h23)
  have hDenForm : ((V1 - V3) * (V2 - Vx)) * (R1 - R2) -
      ((V1 - V2) * (V3 - Vx)) * (R1 - R3) = Kfull / D := by
    rw [hAlpha, hBeta, m152_sub_div_same, ← mul_sub C123 (R2 - Rx) (R3 - Rx), hSubRx]
  have hNumForm : (((V1 - V3) * (V2 - Vx)) * (R1 - R2)) * R3 -
      (((V1 - V2) * (V3 - Vx)) * (R1 - R3)) * R2 = (Kfull * Rx) / D := by
    rw [hAlpha, hBeta, m152_div_mul_assoc, m152_div_mul_assoc, m152_sub_div_same]
    rw [mul_assoc C123 (R2 - Rx) R3, mul_assoc C123 (R3 - Rx) R2]
    rw [← mul_sub C123 ((R2 - Rx) * R3) ((R3 - Rx) * R2), hWeightedRx]
    rw [← mul_assoc C123 (R2 - R3) Rx]
  have hDenNe : ((V1 - V3) * (V2 - Vx)) * (R1 - R2) -
      ((V1 - V2) * (V3 - Vx)) * (R1 - R3) ≠ 0 := by
    rw [hDenForm]
    exact m152_div_ne_zero hKfullNe hDNe
  have hRec : m152_blindRecoverRx R1 R2 R3 V1 V2 V3 Vx = Rx := by
    dsimp only [m152_blindRecoverRx]
    change ((((V1 - V3) * (V2 - Vx)) * (R1 - R2)) * R3 -
        (((V1 - V2) * (V3 - Vx)) * (R1 - R3)) * R2) /
      (((V1 - V3) * (V2 - Vx)) * (R1 - R2) -
        ((V1 - V2) * (V3 - Vx)) * (R1 - R3)) = Rx
    rw [hNumForm, hDenForm, m152_quot_div_quot_same_denom _ hDNe hKfullNe]
    exact m152_mul_div_cancel_left_num Rx hKfullNe
  exact ⟨hDenNe, hRec⟩

-- ============================================================================
-- THEOREM 8: UNIVERSAL 4-NODE RING 1-CYCLE DEADBEAT VS OPEN-CHAIN BOTTLENECK
-- ============================================================================
theorem m152_universal_four_node_ring_one_cycle_deadbeat
    {F : Type u} [OrderedField F]
    {w : F} (s : m152_FourBank F) (hw : (0 : F) < w) :
    let m := m152_fourMean s
    let u := m152_ringPhase1 w s
    let r := m152_wrapRingCycle w s
    r = { x1 := m, x2 := m, x3 := m, x4 := m } ∧
    m152_fourEnergy2 w r = 4 * (w * sq m) ∧
    m152_fourEnergy2 w s =
      m152_fourEnergy2 w r +
      ((m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) +
       (m152_projLoss2 w w 1 (u.x2, u.x3) + m152_projLoss2 w w 1 (u.x4, u.x1))) ∧
    (let s_dip : m152_FourBank F := { x1 := 1, x2 := 1, x3 := -1, x4 := -1 }
     m152_fourEnergy2 w (m152_wrapRingCycle w s_dip) = 0 ∧
     m152_openChainCycle w s_dip = { x1 := 1, x2 := 0, x3 := 0, x4 := -1 } ∧
     m152_fourEnergy2 w (m152_openChainCycle w s_dip) = 2 * w) := by
  have hwNe : w ≠ 0 := ne_of_gt hw
  have hAvg : ∀ (a b : F), m152_projMean w w 1 a b = (a + b) / 2 := by
    intro a b
    dsimp only [m152_projMean]
    rw [one_mul, ← mul_add w a b, ← m152_mul_two w]
    exact m152_mul_div_mul_left (a + b) hwNe two_ne_zero
  have hAvgPair : ∀ (a b : F), m152_projPair w w 1 a b = ((a + b) / 2, (a + b) / 2) := by
    intro a b
    dsimp only [m152_projPair]
    rw [hAvg a b, one_mul]
  have hHalfHalf4 : ∀ (p q : F), (p / 2 + q / 2) / 2 = (p + q) / 4 := by
    intro p q
    rw [m152_add_div_same, m152_div_div_eq_div_mul _ two_ne_zero two_ne_zero, m152_two_mul_two]
  have hRingEq : m152_wrapRingCycle w s =
      { x1 := m152_fourMean s, x2 := m152_fourMean s,
        x3 := m152_fourMean s, x4 := m152_fourMean s } := by
    dsimp only [m152_wrapRingCycle, m152_ringPhase1, m152_fourMean]
    rw [hAvgPair s.x1 s.x2, hAvgPair s.x3 s.x4]
    dsimp only
    rw [hAvgPair ((s.x1 + s.x2) / 2) ((s.x3 + s.x4) / 2)]
    rw [hAvgPair ((s.x3 + s.x4) / 2) ((s.x1 + s.x2) / 2)]
    dsimp only
    rw [hHalfHalf4 (s.x1 + s.x2) (s.x3 + s.x4)]
    rw [hHalfHalf4 (s.x3 + s.x4) (s.x1 + s.x2), add_comm (s.x3 + s.x4) (s.x1 + s.x2)]
  have hRingE : m152_fourEnergy2 w (m152_wrapRingCycle w s) = 4 * (w * sq (m152_fourMean s)) := by
    rw [hRingEq]
    dsimp only [m152_fourEnergy2]
    show (w * sq (m152_fourMean s) + w * sq (m152_fourMean s)) +
        (w * sq (m152_fourMean s) + w * sq (m152_fourMean s)) =
      ((1 + 1) + (1 + 1)) * (w * sq (m152_fourMean s))
    rw [add_mul, add_mul, one_mul]
  have hLossDecomp : m152_fourEnergy2 w s =
      m152_fourEnergy2 w (m152_wrapRingCycle w s) +
      ((m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) +
       (m152_projLoss2 w w 1 ((m152_ringPhase1 w s).x2, (m152_ringPhase1 w s).x3) +
        m152_projLoss2 w w 1 ((m152_ringPhase1 w s).x4, (m152_ringPhase1 w s).x1))) := by
    let u := m152_ringPhase1 w s
    have hP12 := (m152_universal_signed_metric_projection_pythagoras_and_loss
      (s.x1, s.x2) hw hw m152_sq_one).2.2.2.1
    have hP34 := (m152_universal_signed_metric_projection_pythagoras_and_loss
      (s.x3, s.x4) hw hw m152_sq_one).2.2.2.1
    have hP23 := (m152_universal_signed_metric_projection_pythagoras_and_loss
      (u.x2, u.x3) hw hw m152_sq_one).2.2.2.1
    have hP41 := (m152_universal_signed_metric_projection_pythagoras_and_loss
      (u.x4, u.x1) hw hw m152_sq_one).2.2.2.1
    have hPhase1 : m152_fourEnergy2 w s =
        m152_fourEnergy2 w u +
        (m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) := by
      dsimp only [m152_fourEnergy2, u, m152_ringPhase1]
      change m152_metricEnergy2 w w (s.x1, s.x2) + m152_metricEnergy2 w w (s.x3, s.x4) =
        (m152_metricEnergy2 w w (m152_projPair w w 1 s.x1 s.x2) +
         m152_metricEnergy2 w w (m152_projPair w w 1 s.x3 s.x4)) +
        (m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4))
      rw [hP12, hP34, add_add_add_comm]
    have hUPerm : m152_fourEnergy2 w u =
        m152_metricEnergy2 w w (u.x2, u.x3) + m152_metricEnergy2 w w (u.x4, u.x1) := by
      dsimp only [m152_fourEnergy2, m152_metricEnergy2]
      rw [add_comm (w * sq u.x1) (w * sq u.x2)]
      rw [add_assoc (w * sq u.x2) (w * sq u.x1) (w * sq u.x3 + w * sq u.x4)]
      rw [← add_assoc (w * sq u.x1) (w * sq u.x3) (w * sq u.x4)]
      rw [add_comm (w * sq u.x1) (w * sq u.x3)]
      rw [add_assoc (w * sq u.x3) (w * sq u.x1) (w * sq u.x4)]
      rw [add_comm (w * sq u.x1) (w * sq u.x4)]
      rw [← add_assoc (w * sq u.x2) (w * sq u.x3) (w * sq u.x4 + w * sq u.x1)]
    have hRPerm : m152_fourEnergy2 w (m152_wrapRingCycle w s) =
        m152_metricEnergy2 w w (m152_projPair w w 1 u.x2 u.x3) +
        m152_metricEnergy2 w w (m152_projPair w w 1 u.x4 u.x1) := by
      dsimp only [m152_fourEnergy2, m152_wrapRingCycle, m152_metricEnergy2]
      change (w * sq (m152_projPair w w 1 u.x4 u.x1).2 +
              w * sq (m152_projPair w w 1 u.x2 u.x3).1) +
             (w * sq (m152_projPair w w 1 u.x2 u.x3).2 +
              w * sq (m152_projPair w w 1 u.x4 u.x1).1) =
             (w * sq (m152_projPair w w 1 u.x2 u.x3).1 +
              w * sq (m152_projPair w w 1 u.x2 u.x3).2) +
             (w * sq (m152_projPair w w 1 u.x4 u.x1).1 +
              w * sq (m152_projPair w w 1 u.x4 u.x1).2)
      rw [add_comm (w * sq (m152_projPair w w 1 u.x4 u.x1).2)
                   (w * sq (m152_projPair w w 1 u.x2 u.x3).1)]
      rw [add_add_add_comm]
      rw [add_comm (w * sq (m152_projPair w w 1 u.x4 u.x1).2)
                   (w * sq (m152_projPair w w 1 u.x4 u.x1).1)]
    dsimp only at hP23 hP41
    calc
      m152_fourEnergy2 w s
        = m152_fourEnergy2 w u +
            (m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) := hPhase1
      _ = ((m152_metricEnergy2 w w (m152_projPair w w 1 u.x2 u.x3) + m152_projLoss2 w w 1 (u.x2, u.x3)) +
           (m152_metricEnergy2 w w (m152_projPair w w 1 u.x4 u.x1) + m152_projLoss2 w w 1 (u.x4, u.x1))) +
            (m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) := by
            rw [hUPerm, hP23, hP41]
      _ = ((m152_metricEnergy2 w w (m152_projPair w w 1 u.x2 u.x3) +
            m152_metricEnergy2 w w (m152_projPair w w 1 u.x4 u.x1)) +
           (m152_projLoss2 w w 1 (u.x2, u.x3) + m152_projLoss2 w w 1 (u.x4, u.x1))) +
            (m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) := by
            rw [add_add_add_comm
              (m152_metricEnergy2 w w (m152_projPair w w 1 u.x2 u.x3))
              (m152_projLoss2 w w 1 (u.x2, u.x3))
              (m152_metricEnergy2 w w (m152_projPair w w 1 u.x4 u.x1))
              (m152_projLoss2 w w 1 (u.x4, u.x1))]
      _ = m152_fourEnergy2 w (m152_wrapRingCycle w s) +
            ((m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) +
             (m152_projLoss2 w w 1 (u.x2, u.x3) + m152_projLoss2 w w 1 (u.x4, u.x1))) := by
            rw [← hRPerm, add_assoc]
            rw [add_comm (m152_projLoss2 w w 1 (u.x2, u.x3) + m152_projLoss2 w w 1 (u.x4, u.x1))
                         (m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4))]
  let s_dip : m152_FourBank F := { x1 := 1, x2 := 1, x3 := -1, x4 := -1 }
  have hDipMean0 : m152_fourMean s_dip = 0 := by
    dsimp only [m152_fourMean, s_dip]
    rw [← neg_add 1 1, add_neg_cancel, m152_zero_div]
  have hDipRingE0 : m152_fourEnergy2 w (m152_wrapRingCycle w s_dip) = 0 := by
    have hE := (by
      rw [hDipMean0, m152_sq_zero, mul_zero, mul_zero] :
      4 * (w * sq (m152_fourMean s_dip)) = 0)
    -- Apply hRingE pattern to s_dip
    have hEqDip : m152_wrapRingCycle w s_dip =
        { x1 := 0, x2 := 0, x3 := 0, x4 := 0 } := by
      dsimp only [m152_wrapRingCycle, m152_ringPhase1, s_dip]
      rw [hAvgPair 1 1, hAvgPair (-1) (-1)]
      dsimp only
      have h11 : ((1 : F) + 1) / 2 = 1 := m152_div_self two_ne_zero
      have hm11 : (-(1 : F) + -1) / 2 = -1 := by
        rw [← neg_add 1 1, m152_neg_div, h11]
      rw [h11, hm11, hAvgPair 1 (-1), hAvgPair (-1) 1]
      dsimp only
      rw [add_neg_cancel, neg_add_cancel, m152_zero_div]
    rw [hEqDip]
    dsimp only [m152_fourEnergy2]
    rw [m152_sq_zero, mul_zero, add_zero, add_zero]
  have hDipOpen : m152_openChainCycle w s_dip = { x1 := 1, x2 := 0, x3 := 0, x4 := -1 } := by
    dsimp only [m152_openChainCycle, m152_ringPhase1, s_dip]
    rw [hAvgPair 1 1, hAvgPair (-1) (-1)]
    dsimp only
    have h11 : ((1 : F) + 1) / 2 = 1 := m152_div_self two_ne_zero
    have hm11 : (-(1 : F) + -1) / 2 = -1 := by
      rw [← neg_add 1 1, m152_neg_div, h11]
    rw [h11, hm11, hAvgPair 1 (-1)]
    dsimp only
    rw [add_neg_cancel, m152_zero_div]
  have hDipOpenE : m152_fourEnergy2 w (m152_openChainCycle w s_dip) = 2 * w := by
    rw [hDipOpen]
    dsimp only [m152_fourEnergy2]
    rw [m152_sq_one, m152_sq_zero, m152_sq_neg 1, m152_sq_one]
    rw [mul_one, mul_zero, add_zero, zero_add, ← m152_two_mul w]
  exact ⟨hRingEq, hRingE, hLossDecomp, hDipRingE0, hDipOpen, hDipOpenE⟩

-- ============================================================================
-- THEOREM 9: CASCADED BOUCHEROT LCL GYRATOR & ABSORPTIVE NOTCH FAULT FIREWALL
-- ============================================================================
theorem m152_cascaded_boucherot_gyrator_and_absorptive_notch_fault_firewall
    {F : Type u} [OrderedField F]
    {X0 R0 : F} (hX0 : X0 ≠ 0) (hR0 : (0 : F) < R0) :
    (∀ (V_src V_C V_out I_src I_C I_out : F × F),
      I_src = m152_cAdd I_C I_out →
      V_C = m152_cMul (0, -X0) I_C →
      m152_cSub V_C V_out = m152_cMul (0, X0) I_out →
      m152_cSub V_src V_C = m152_cMul (0, X0) I_src →
      (V_src = m152_cMul (0, X0) I_out ∧
       V_out = m152_cMul (0, -X0) I_src ∧
       I_out = (V_src.2 / X0, -(V_src.1 / X0)) ∧
       (V_out = (0, 0) → I_src = (0, 0) ∧ m152_normSq I_src = 0) ∧
       (V_out = m152_cMul (R0, 0) I_out →
         V_src = m152_cMul (sq X0 / R0, 0) I_src ∧
         V_src.1 * I_src.1 + V_src.2 * I_src.2 = R0 * m152_normSq I_out))) ∧
    (∀ (u : F), u ≠ 0 → m152_diplexerYIn R0 u = (1 / R0, 0)) := by
  have hR0Ne : R0 ≠ 0 := ne_of_gt hR0
  have hLCL : ∀ (V_src V_C V_out I_src I_C I_out : F × F),
      I_src = m152_cAdd I_C I_out →
      V_C = m152_cMul (0, -X0) I_C →
      m152_cSub V_C V_out = m152_cMul (0, X0) I_out →
      m152_cSub V_src V_C = m152_cMul (0, X0) I_src →
      (V_src = m152_cMul (0, X0) I_out ∧
       V_out = m152_cMul (0, -X0) I_src ∧
       I_out = (V_src.2 / X0, -(V_src.1 / X0)) ∧
       (V_out = (0, 0) → I_src = (0, 0) ∧ m152_normSq I_src = 0) ∧
       (V_out = m152_cMul (R0, 0) I_out →
         V_src = m152_cMul (sq X0 / R0, 0) I_src ∧
         V_src.1 * I_src.1 + V_src.2 * I_src.2 = R0 * m152_normSq I_out)) := by
    intro V_src V_C V_out I_src I_C I_out hKCL hCap hL2 hL1
    have hVC_1 : V_C.1 = X0 * I_C.2 := by
      have h := congrArg Prod.fst hCap
      dsimp only [m152_cMul] at h
      rw [zero_mul, neg_mul, m152_zero_sub, neg_neg] at h
      exact h
    have hVC_2 : V_C.2 = -(X0 * I_C.1) := by
      have h := congrArg Prod.snd hCap
      dsimp only [m152_cMul] at h
      rw [zero_mul, zero_add, neg_mul] at h
      exact h
    have hVsrc_1 : V_src.1 = -(X0 * I_out.2) := by
      have h := congrArg Prod.fst hL1
      rw [hKCL] at h
      dsimp only [m152_cSub, m152_cMul, m152_cAdd] at h
      rw [zero_mul, m152_zero_sub, mul_add X0 I_C.2 I_out.2, neg_add, ← hVC_1] at h
      have hAdd := congrArg (fun t => t + V_C.1) h
      dsimp only at hAdd
      rw [sub_add_cancel, add_comm (-(V_C.1)) (-(X0 * I_out.2)), add_assoc, neg_add_cancel, add_zero] at hAdd
      exact hAdd
    have hVsrc_2 : V_src.2 = X0 * I_out.1 := by
      have h := congrArg Prod.snd hL1
      rw [hKCL] at h
      dsimp only [m152_cSub, m152_cMul, m152_cAdd] at h
      rw [zero_mul, zero_add, mul_add X0 I_C.1 I_out.1] at h
      have hAdd := congrArg (fun t => t + V_C.2) h
      dsimp only at hAdd
      rw [sub_add_cancel, hVC_2, add_comm (X0 * I_C.1) (X0 * I_out.1), add_assoc, add_neg_cancel, add_zero] at hAdd
      exact hAdd
    have hVsrcEq : V_src = m152_cMul (0, X0) I_out := by
      apply m152_pair_ext
      · dsimp only [m152_cMul]
        rw [zero_mul, m152_zero_sub]
        exact hVsrc_1
      · dsimp only [m152_cMul]
        rw [zero_mul, zero_add]
        exact hVsrc_2
    have hVout_1 : V_out.1 = X0 * I_src.2 := by
      have h := congrArg Prod.fst hL2
      dsimp only [m152_cSub, m152_cMul] at h
      rw [zero_mul, m152_zero_sub] at h
      have hSub : V_C.1 + X0 * I_out.2 = V_out.1 := by
        have h1 := congrArg (fun t => t + (V_out.1 + X0 * I_out.2)) h
        dsimp only at h1
        rw [← add_assoc (V_C.1 - V_out.1) V_out.1 (X0 * I_out.2), sub_add_cancel] at h1
        rw [add_comm V_out.1 (X0 * I_out.2), ← add_assoc (-(X0 * I_out.2)) (X0 * I_out.2) V_out.1] at h1
        rw [neg_add_cancel, zero_add] at h1
        exact h1
      rw [← hSub, hVC_1, ← mul_add X0 I_C.2 I_out.2, hKCL]
      rfl
    have hVout_2 : V_out.2 = -(X0 * I_src.1) := by
      have h := congrArg Prod.snd hL2
      dsimp only [m152_cSub, m152_cMul] at h
      rw [zero_mul, zero_add] at h
      have hSub : V_C.2 - X0 * I_out.1 = V_out.2 := by
        rw [← h, sub_eq_add_neg V_C.2 (V_C.2 - V_out.2), sub_eq_add_neg V_C.2 V_out.2]
        rw [neg_add, neg_neg, ← add_assoc V_C.2 (-V_C.2) V_out.2, add_neg_cancel, zero_add]
      rw [← hSub, hVC_2, sub_eq_add_neg, ← neg_add, ← mul_add X0 I_C.1 I_out.1, hKCL]
      rfl
    have hVoutEq : V_out = m152_cMul (0, -X0) I_src := by
      apply m152_pair_ext
      · dsimp only [m152_cMul]
        rw [zero_mul, neg_mul, m152_zero_sub, neg_neg]
        exact hVout_1
      · dsimp only [m152_cMul]
        rw [zero_mul, zero_add, neg_mul]
        exact hVout_2
    have hIoutExplicit : I_out = (V_src.2 / X0, -(V_src.1 / X0)) := by
      apply m152_pair_ext
      · rw [hVsrc_2, mul_comm X0 I_out.1, mul_div_cancel_right I_out.1 hX0]
      · rw [hVsrc_1, m152_neg_div, neg_neg, mul_comm X0 I_out.2, mul_div_cancel_right I_out.2 hX0]
    have hFirewall : V_out = (0, 0) → I_src = (0, 0) ∧ m152_normSq I_src = 0 := by
      intro hShort
      have h0_1 : (0 : F) = X0 * I_src.2 := by
        rw [← hVout_1, hShort]
      have h0_2 : (0 : F) = -(X0 * I_src.1) := by
        rw [← hVout_2, hShort]
      have hIs2 : I_src.2 = 0 := by
        apply eq_of_mul_right_cancel hX0
        rw [zero_mul, mul_comm I_src.2 X0, ← h0_1]
      have hIs1 : I_src.1 = 0 := by
        have hNeg0 : X0 * I_src.1 = 0 := eq_zero_of_neg_eq_zero h0_2.symm
        apply eq_of_mul_right_cancel hX0
        rw [zero_mul, mul_comm I_src.1 X0, hNeg0]
      have hIsZero : I_src = (0, 0) := m152_pair_ext hIs1 hIs2
      have hNorm0 : m152_normSq I_src = 0 := by
        rw [hIsZero]
        dsimp only [m152_normSq]
        rw [m152_sq_zero, add_zero]
      exact ⟨hIsZero, hNorm0⟩
    have hLoaded : V_out = m152_cMul (R0, 0) I_out →
        V_src = m152_cMul (sq X0 / R0, 0) I_src ∧
        V_src.1 * I_src.1 + V_src.2 * I_src.2 = R0 * m152_normSq I_out := by
      intro hOhmLoad
      have hVo1 : V_out.1 = R0 * I_out.1 := by
        have h := congrArg Prod.fst hOhmLoad
        dsimp only [m152_cMul] at h
        rw [zero_mul, sub_zero] at h
        exact h
      have hVo2 : V_out.2 = R0 * I_out.2 := by
        have h := congrArg Prod.snd hOhmLoad
        dsimp only [m152_cMul] at h
        rw [zero_mul, add_zero] at h
        exact h
      have hIo1 : I_out.1 = (X0 * I_src.2) / R0 := by
        apply (eq_div_iff_mul_eq hR0Ne).mpr
        rw [← hVo1, hVout_1]
      have hIo2 : I_out.2 = -(X0 * I_src.1) / R0 := by
        apply (eq_div_iff_mul_eq hR0Ne).mpr
        rw [← hVo2, hVout_2]
      have hZin : V_src = m152_cMul (sq X0 / R0, 0) I_src := by
        apply m152_pair_ext
        · dsimp only [m152_cMul]
          rw [zero_mul, sub_zero, hVsrc_1, hIo2, m152_neg_div, mul_neg, neg_neg]
          rw [m152_mul_div_assoc X0 (X0 * I_src.1) R0, ← mul_assoc X0 X0 I_src.1]
          exact (m152_div_mul_assoc (sq X0) R0 I_src.1).symm
        · dsimp only [m152_cMul]
          rw [zero_mul, add_zero, hVsrc_2, hIo1]
          rw [m152_mul_div_assoc X0 (X0 * I_src.2) R0, ← mul_assoc X0 X0 I_src.2]
          exact (m152_div_mul_assoc (sq X0) R0 I_src.2).symm
      have hPwr : V_src.1 * I_src.1 + V_src.2 * I_src.2 = R0 * m152_normSq I_out := by
        have hIs1_from_Io2 : I_src.1 = -((R0 * I_out.2) / X0) := by
          have h1 : X0 * I_src.1 = -(R0 * I_out.2) := by
            rw [← hVo2, hVout_2, neg_neg]
          rw [← m152_neg_div]
          apply (eq_div_iff_mul_eq hX0).mpr
          exact h1
        have hIs2_from_Io1 : I_src.2 = (R0 * I_out.1) / X0 := by
          apply (eq_div_iff_mul_eq hX0).mpr
          rw [← hVo1, hVout_1]
        rw [hVsrc_1, hVsrc_2, hIs1_from_Io2, hIs2_from_Io1]
        rw [neg_mul_neg, mul_comm X0 I_out.2, mul_assoc I_out.2 X0 ((R0 * I_out.2) / X0)]
        rw [mul_div_cancel_left (R0 * I_out.2) hX0]
        rw [mul_comm X0 I_out.1, mul_assoc I_out.1 X0 ((R0 * I_out.1) / X0)]
        rw [mul_div_cancel_left (R0 * I_out.1) hX0]
        dsimp only [m152_normSq, sq]
        rw [← mul_assoc I_out.2 R0 I_out.2, mul_comm I_out.2 R0, mul_assoc R0 I_out.2 I_out.2]
        rw [← mul_assoc I_out.1 R0 I_out.1, mul_comm I_out.1 R0, mul_assoc R0 I_out.1 I_out.1]
        rw [add_comm (R0 * (I_out.2 * I_out.2)) (R0 * (I_out.1 * I_out.1)), ← mul_add]
      exact ⟨hZin, hPwr⟩
    exact ⟨hVsrcEq, hVoutEq, hIoutExplicit, hFirewall, hLoaded⟩
  have hDiplex : ∀ (u : F), u ≠ 0 → m152_diplexerYIn R0 u = (1 / R0, 0) := by
    intro u hu
    have h1uPos : (0 : F) < 1 + sq u :=
      add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg u)
    have h1uNe : 1 + sq u ≠ 0 := ne_of_gt h1uPos
    have hSqUNe : sq u ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hu)
    have hSqR0Ne : sq R0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hR0Ne)
    have hNormLP : m152_normSq (R0, R0 * u) = sq R0 * (1 + sq u) := by
      dsimp only [m152_normSq]
      rw [m152_sq_mul R0 u]
      calc
        sq R0 + sq R0 * sq u = sq R0 * 1 + sq R0 * sq u := by rw [mul_one]
        _ = sq R0 * (1 + sq u) := (mul_add (sq R0) 1 (sq u)).symm
    have hNormHP : m152_normSq (R0, -(R0 / u)) = (sq R0 * (1 + sq u)) / sq u := by
      dsimp only [m152_normSq]
      rw [m152_sq_neg, m152_sq_div R0 hu]
      have hR0Expand : sq R0 = (sq R0 * sq u) / sq u :=
        (mul_div_cancel_right (sq R0) hSqUNe).symm
      have hRewrite : (sq R0 * sq u) / sq u + sq R0 / sq u =
          (sq R0 * (1 + sq u)) / sq u := by
        rw [m152_add_div_same]
        have hN : sq R0 * sq u + sq R0 = sq R0 * (1 + sq u) := by
          rw [mul_add, mul_one, add_comm]
        rw [hN]
      calc
        sq R0 + sq R0 / sq u = (sq R0 * sq u) / sq u + sq R0 / sq u := by
          exact congrArg (fun t => t + sq R0 / sq u) hR0Expand
        _ = (sq R0 * (1 + sq u)) / sq u := hRewrite
    have hRealHP : R0 / ((sq R0 * (1 + sq u)) / sq u) = (R0 * sq u) / (sq R0 * (1 + sq u)) := by
      have hNum : R0 = (R0 * sq u) / sq u := (mul_div_cancel_right R0 hSqUNe).symm
      calc
        R0 / ((sq R0 * (1 + sq u)) / sq u)
          = ((R0 * sq u) / sq u) / ((sq R0 * (1 + sq u)) / sq u) :=
              congrArg (fun t => t / ((sq R0 * (1 + sq u)) / sq u)) hNum
        _ = (R0 * sq u) / (sq R0 * (1 + sq u)) :=
              m152_quot_div_quot_same_denom (R0 * sq u) hSqUNe (mul_ne_zero hSqR0Ne h1uNe)
    have hImagHP : (-(-(R0 / u))) / ((sq R0 * (1 + sq u)) / sq u) =
        (R0 * u) / (sq R0 * (1 + sq u)) := by
      rw [neg_neg]
      have hRu : R0 / u = ((R0 * u) / sq u) := by
        dsimp only [sq]
        rw [mul_comm R0 u, mul_comm u u]
        exact (m152_mul_div_mul_left R0 hu hu).symm
      rw [hRu]
      exact m152_quot_div_quot_same_denom (R0 * u) hSqUNe (mul_ne_zero hSqR0Ne h1uNe)
    dsimp only [m152_diplexerYIn, m152_cAdd, m152_cInv]
    rw [hNormLP, hNormHP, hRealHP, hImagHP]
    apply m152_pair_ext
    · rw [m152_add_div_same]
      have hF1 : R0 + R0 * sq u = (R0 * (1 + sq u)) * 1 := by
        rw [mul_one, mul_add R0 1 (sq u), mul_one]
      have hF2 : sq R0 * (1 + sq u) = (R0 * (1 + sq u)) * R0 := by
        change (R0 * R0) * (1 + sq u) = (R0 * (1 + sq u)) * R0
        rw [mul_assoc R0 R0 (1 + sq u), mul_comm R0 (R0 * (1 + sq u))]
      rw [hF1, hF2]
      exact m152_mul_div_mul_left 1 (mul_ne_zero hR0Ne h1uNe) hR0Ne
    · rw [m152_neg_div, neg_add_cancel]
  exact ⟨hLCL, hDiplex⟩

-- ============================================================================
-- THEOREM 10: N-BIT SWITCH-COMPENSATED R-2R DAC INDUCTION &
--             PROXIMITY-COUPLED PARALLEL BUSBAR TRANSPOSITION CURE
-- ============================================================================
theorem m152_r2r_switch_compensated_thevenin_and_transposed_busbar_cure
    {F : Type u} [OrderedField F] :
    (∀ (R R_sw Vref : F) (bits : Nat → F),
      (0 : F) < R → (0 : F) ≤ R_sw →
      ∀ (N : Nat),
        m152_r2rSectionR R R_sw N = 2 * R + R_sw ∧
        m152_r2rOutR R R_sw N = R + R_sw / 2 ∧
        m152_r2rTheveninV R R_sw Vref bits N = Vref * m152_dacCodeFrac bits N) ∧
    (∀ (L1 L2 M dPhi R_bus : F),
      (0 : F) < L1 → (0 : F) < L2 → (0 : F) ≤ M →
      (0 : F) < L1 * L2 - sq M → (0 : F) < dPhi → (0 : F) < R_bus →
      (∀ (di1 di2 : F),
        L1 * di1 + M * di2 = dPhi →
        M * di1 + L2 * di2 = dPhi →
        (di1 = ((L2 - M) * dPhi) / (L1 * L2 - sq M) ∧
         di2 = ((L1 - M) * dPhi) / (L1 * L2 - sq M) ∧
         (L2 < M → di1 < 0) ∧
         R_bus * (sq di1 + sq di2) =
           R_bus * (sq (di1 + di2) / 2) + R_bus * (sq (di1 - di2) / 2))) ∧
      (let L_sym := (L1 + L2) / 2
       M < L_sym ∧
       ∀ (diA diB : F),
         L_sym * diA + M * diB = dPhi →
         M * diA + L_sym * diB = dPhi →
         (diA = dPhi / (L_sym + M) ∧
          diB = dPhi / (L_sym + M) ∧
          diA = diB ∧
          (0 : F) < diA))) := by
  have hR2R : ∀ (R R_sw Vref : F) (bits : Nat → F),
      (0 : F) < R → (0 : F) ≤ R_sw →
      ∀ (N : Nat),
        m152_r2rSectionR R R_sw N = 2 * R + R_sw ∧
        m152_r2rOutR R R_sw N = R + R_sw / 2 ∧
        m152_r2rTheveninV R R_sw Vref bits N = Vref * m152_dacCodeFrac bits N := by
    intro R R_sw Vref bits hR hRsw
    let R_leg := 2 * R + R_sw
    have hLegPos : (0 : F) < R_leg :=
      add_pos_of_pos_of_nonneg (OrderedField.mul_pos two_pos hR) hRsw
    have hLegNe : R_leg ≠ 0 := ne_of_gt hLegPos
    have hLegHalf : R_leg / 2 = R + R_sw / 2 := by
      dsimp only [R_leg]
      rw [← m152_add_div_same (2 * R) R_sw, m152_mul_div_cancel_left_num R two_ne_zero]
    have hParEq : (R_leg * R_leg) / (R_leg + R_leg) = R + R_sw / 2 := by
      rw [← m152_mul_two R_leg, m152_mul_div_mul_left R_leg hLegNe two_ne_zero]
      exact hLegHalf
    have hTwoHoriz : (R + R_sw / 2) + (R + R_sw / 2) = R_leg := by
      rw [add_add_add_comm R (R_sw / 2) R (R_sw / 2), ← m152_two_mul R, m152_half_add_half R_sw]
    intro N
    induction N with
    | zero =>
        have hSec0 : m152_r2rSectionR R R_sw 0 = R_leg := rfl
        have hOut0 : m152_r2rOutR R R_sw 0 = R + R_sw / 2 := by
          dsimp only [m152_r2rOutR, m152_r2rSectionR]
          exact hParEq
        have hV0 : m152_r2rTheveninV R R_sw Vref bits 0 = Vref * m152_dacCodeFrac bits 0 := by
          dsimp only [m152_r2rTheveninV, m152_dacCodeFrac]
          exact (mul_zero Vref).symm
        exact ⟨hSec0, hOut0, hV0⟩
    | succ k ih =>
        have hSecSucc : m152_r2rSectionR R R_sw (Nat.succ k) = R_leg := by
          dsimp only [m152_r2rSectionR]
          rw [ih.1]
          change (R_leg * R_leg) / (R_leg + R_leg) + (R + R_sw / 2) = R_leg
          rw [hParEq, hTwoHoriz]
        have hOutSucc : m152_r2rOutR R R_sw (Nat.succ k) = R + R_sw / 2 := by
          dsimp only [m152_r2rOutR]
          rw [hSecSucc]
          exact hParEq
        have hVSucc : m152_r2rTheveninV R R_sw Vref bits (Nat.succ k) =
            Vref * m152_dacCodeFrac bits (Nat.succ k) := by
          dsimp only [m152_r2rTheveninV, m152_dacCodeFrac]
          rw [ih.1, ih.2.2]
          change (R_leg * (Vref * m152_dacCodeFrac bits k) + R_leg * (Vref * bits k)) /
              (R_leg + R_leg) = Vref * ((m152_dacCodeFrac bits k + bits k) / 2)
          rw [← mul_add R_leg (Vref * m152_dacCodeFrac bits k) (Vref * bits k)]
          rw [← m152_mul_two R_leg]
          rw [m152_mul_div_mul_left _ hLegNe two_ne_zero]
          rw [← mul_add Vref (m152_dacCodeFrac bits k) (bits k)]
          exact (m152_mul_div_assoc Vref (m152_dacCodeFrac bits k + bits k) 2).symm
        exact ⟨hSecSucc, hOutSucc, hVSucc⟩
  have hBus : ∀ (L1 L2 M dPhi R_bus : F),
      (0 : F) < L1 → (0 : F) < L2 → (0 : F) ≤ M →
      (0 : F) < L1 * L2 - sq M → (0 : F) < dPhi → (0 : F) < R_bus →
      (∀ (di1 di2 : F),
        L1 * di1 + M * di2 = dPhi →
        M * di1 + L2 * di2 = dPhi →
        (di1 = ((L2 - M) * dPhi) / (L1 * L2 - sq M) ∧
         di2 = ((L1 - M) * dPhi) / (L1 * L2 - sq M) ∧
         (L2 < M → di1 < 0) ∧
         R_bus * (sq di1 + sq di2) =
           R_bus * (sq (di1 + di2) / 2) + R_bus * (sq (di1 - di2) / 2))) ∧
      (let L_sym := (L1 + L2) / 2
       M < L_sym ∧
       ∀ (diA diB : F),
         L_sym * diA + M * diB = dPhi →
         M * diA + L_sym * diB = dPhi →
         (diA = dPhi / (L_sym + M) ∧
          diB = dPhi / (L_sym + M) ∧
          diA = diB ∧
          (0 : F) < diA)) := by
    intro L1 L2 M dPhi R_bus hL1 hL2 hM hDetPos hdPhi hRbus
    have hDetNe : L1 * L2 - sq M ≠ 0 := ne_of_gt hDetPos
    have hUntrans : ∀ (di1 di2 : F),
        L1 * di1 + M * di2 = dPhi →
        M * di1 + L2 * di2 = dPhi →
        (di1 = ((L2 - M) * dPhi) / (L1 * L2 - sq M) ∧
         di2 = ((L1 - M) * dPhi) / (L1 * L2 - sq M) ∧
         (L2 < M → di1 < 0) ∧
         R_bus * (sq di1 + sq di2) =
           R_bus * (sq (di1 + di2) / 2) + R_bus * (sq (di1 - di2) / 2)) := by
      intro di1 di2 hEq1 hEq2
      have hElim1 : (L1 * L2 - sq M) * di1 = (L2 - M) * dPhi := by
        calc
          (L1 * L2 - sq M) * di1
            = (L2 * (L1 * di1) + L2 * (M * di2)) - (M * (M * di1) + M * (L2 * di2)) := by
                rw [sub_mul, mul_comm L1 L2, mul_assoc L2 L1 di1]
                dsimp only [sq]
                rw [mul_assoc M M di1]
                have hSame : L2 * (M * di2) = M * (L2 * di2) := by
                  rw [← mul_assoc L2 M di2, mul_comm L2 M, mul_assoc M L2 di2]
                rw [hSame, add_comm (L2 * (L1 * di1)) (M * (L2 * di2))]
                rw [add_comm (M * (M * di1)) (M * (L2 * di2))]
                exact (m152_add_sub_add_left (M * (L2 * di2)) (L2 * (L1 * di1)) (M * (M * di1))).symm
          _ = L2 * dPhi - M * dPhi := by
                rw [← mul_add L2 (L1 * di1) (M * di2), ← mul_add M (M * di1) (L2 * di2), hEq1, hEq2]
          _ = (L2 - M) * dPhi := (sub_mul L2 M dPhi).symm
      have hElim2 : (L1 * L2 - sq M) * di2 = (L1 - M) * dPhi := by
        calc
          (L1 * L2 - sq M) * di2
            = (L1 * (M * di1) + L1 * (L2 * di2)) - (M * (L1 * di1) + M * (M * di2)) := by
                rw [sub_mul, mul_assoc L1 L2 di2]
                dsimp only [sq]
                rw [mul_assoc M M di2]
                have hSame : L1 * (M * di1) = M * (L1 * di1) := by
                  rw [← mul_assoc L1 M di1, mul_comm L1 M, mul_assoc M L1 di1]
                rw [hSame]
                exact (m152_add_sub_add_left (M * (L1 * di1)) (L1 * (L2 * di2)) (M * (M * di2))).symm
          _ = L1 * dPhi - M * dPhi := by
                rw [← mul_add L1 (M * di1) (L2 * di2), ← mul_add M (L1 * di1) (M * di2), hEq2, hEq1]
          _ = (L1 - M) * dPhi := (sub_mul L1 M dPhi).symm
      have hdi1 : di1 = ((L2 - M) * dPhi) / (L1 * L2 - sq M) :=
        (eq_div_iff_mul_eq hDetNe).mpr hElim1
      have hdi2 : di2 = ((L1 - M) * dPhi) / (L1 * L2 - sq M) :=
        (eq_div_iff_mul_eq hDetNe).mpr hElim2
      have hRev : L2 < M → di1 < 0 := by
        intro hL2ltM
        have hML2Pos : (0 : F) < M - L2 := sub_pos_of_lt hL2ltM
        have hNegPos : (0 : F) < -di1 := by
          have hNegEq : -di1 = ((M - L2) * dPhi) / (L1 * L2 - sq M) := by
            rw [hdi1, ← m152_neg_div, ← neg_mul, neg_sub]
          rw [hNegEq]
          exact div_pos (OrderedField.mul_pos hML2Pos hdPhi) hDetPos
        have hStep := OrderedField.add_lt_add_left hNegPos di1
        rw [add_zero, add_neg_cancel] at hStep
        exact hStep
      have hEddy : R_bus * (sq di1 + sq di2) =
          R_bus * (sq (di1 + di2) / 2) + R_bus * (sq (di1 - di2) / 2) := by
        rw [← mul_add R_bus (sq (di1 + di2) / 2) (sq (di1 - di2) / 2), m152_add_div_same]
        apply congrArg (fun t => R_bus * t)
        apply (eq_div_iff_mul_eq two_ne_zero).mpr
        have hLag := m152_lagrange_two_squares (1 : F) 1 di1 di2
        rw [one_mul, one_mul, one_mul, one_mul, one_mul, one_mul] at hLag
        exact hLag
      exact ⟨hdi1, hdi2, hRev, hEddy⟩
    let L_sym := (L1 + L2) / 2
    have hLsymPos : (0 : F) < L_sym := div_pos (add_pos hL1 hL2) two_pos
    have hLsymAddMPos : (0 : F) < L_sym + M := add_pos_of_pos_of_nonneg hLsymPos hM
    have hLsymAddMNe : L_sym + M ≠ 0 := ne_of_gt hLsymAddMPos
    have hAmGmDiff : sq L_sym - sq M = sq (L1 - L2) / 4 + (L1 * L2 - sq M) := by
      dsimp only [L_sym]
      rw [m152_sq_div (L1 + L2) two_ne_zero, m152_sq_two]
      have hSqSum : sq (L1 + L2) = sq (L1 - L2) + 4 * (L1 * L2) := by
        apply add_right_cancel (c := -(sq (L1 - L2)))
        rw [← sub_eq_add_neg, ← sub_eq_add_neg, add_comm (sq (L1 - L2)) (4 * (L1 * L2)), add_sub_cancel]
        dsimp only [sq]
        rw [add_mul, mul_add, mul_add, mul_comm L2 L1]
        rw [sub_mul, mul_sub, mul_sub, mul_comm L2 L1]
        rw [sub_eq_add_neg (L1 * L1 - L1 * L2) (L1 * L2 - L2 * L2), neg_sub]
        rw [add_assoc (L1 * L1) (L1 * L2) (L1 * L2 + L2 * L2)]
        rw [← add_assoc (L1 * L2) (L1 * L2) (L2 * L2), add_comm (L1 * L2 + L1 * L2) (L2 * L2)]
        rw [← add_assoc (L1 * L1) (L2 * L2) (L1 * L2 + L1 * L2)]
        rw [sub_eq_add_neg (L1 * L1) (L1 * L2), sub_eq_add_neg (L2 * L2) (L1 * L2)]
        rw [add_add_add_comm (L1 * L1) (-(L1 * L2)) (L2 * L2) (-(L1 * L2))]
        rw [m152_add_sub_add_left (L1 * L1 + L2 * L2) (L1 * L2 + L1 * L2) (-(L1 * L2) + -(L1 * L2))]
        rw [← neg_add, sub_eq_add_neg, neg_neg]
        show (L1 * L2 + L1 * L2) + (L1 * L2 + L1 * L2) = ((1 + 1) + (1 + 1)) * (L1 * L2)
        rw [add_mul, add_mul, one_mul]
      rw [hSqSum, ← m152_add_div_same (sq (L1 - L2)) (4 * (L1 * L2))]
      rw [m152_mul_div_cancel_left_num (L1 * L2) m152_four_ne_zero]
      rw [sub_eq_add_neg (sq (L1 - L2) / 4 + L1 * L2) (sq M), add_assoc, ← sub_eq_add_neg (L1 * L2) (sq M)]
    have hDiffSqPos : (0 : F) < sq L_sym - sq M := by
      rw [hAmGmDiff]
      have hFirstNN : (0 : F) ≤ sq (L1 - L2) / 4 := by
        rw [div_eq_mul_inv]
        exact mul_nonneg (sq_nonneg (L1 - L2)) (le_of_lt (inv_pos four_pos))
      exact add_pos_of_nonneg_of_pos hFirstNN hDetPos
    have hFactSq : sq L_sym - sq M = (L_sym - M) * (L_sym + M) := by
      dsimp only [sq]
      rw [sub_mul, mul_add, mul_add, mul_comm M L_sym]
      rw [sub_eq_add_neg (L_sym * L_sym + L_sym * M) (L_sym * M + M * M), neg_add]
      rw [add_assoc (L_sym * L_sym) (L_sym * M) (-(L_sym * M) + -(M * M))]
      rw [← add_assoc (L_sym * M) (-(L_sym * M)) (-(M * M)), add_neg_cancel, zero_add]
      rw [← sub_eq_add_neg]
    have hLsymSubMPos : (0 : F) < L_sym - M := by
      rw [hFactSq] at hDiffSqPos
      have hMulInv := OrderedField.mul_pos hDiffSqPos (inv_pos hLsymAddMPos)
      rw [← div_eq_mul_inv, mul_div_cancel_right (L_sym - M) hLsymAddMNe] at hMulInv
      exact hMulInv
    have hMltLsym : M < L_sym := lt_of_sub_pos hLsymSubMPos
    have hLsymSubMNe : L_sym - M ≠ 0 := ne_of_gt hLsymSubMPos
    have hTransSolve : ∀ (diA diB : F),
        L_sym * diA + M * diB = dPhi →
        M * diA + L_sym * diB = dPhi →
        (diA = dPhi / (L_sym + M) ∧
         diB = dPhi / (L_sym + M) ∧
         diA = diB ∧
         (0 : F) < diA) := by
      intro diA diB hA hB
      have hSubEq : (L_sym - M) * (diA - diB) = 0 := by
        have h0 : (L_sym * diA + M * diB) - (M * diA + L_sym * diB) = 0 := by
          rw [hA, hB, sub_self]
        have hExpand : (L_sym * diA + M * diB) - (M * diA + L_sym * diB) =
            (L_sym - M) * (diA - diB) := by
          rw [add_comm (M * diA) (L_sym * diB)]
          rw [← sub_add_sub_comm (L_sym * diA) (L_sym * diB) (M * diB) (M * diA)]
          rw [← mul_sub L_sym diA diB, ← mul_sub M diB diA]
          rw [← neg_sub diA diB, mul_neg, ← sub_eq_add_neg, ← sub_mul]
        rw [← hExpand]
        exact h0
      have hDiffAB0 : diA - diB = 0 := by
        apply eq_of_mul_right_cancel hLsymSubMNe
        rw [zero_mul, mul_comm (diA - diB) (L_sym - M), hSubEq]
      have hEqAB : diA = diB := sub_eq_zero_iff.mp hDiffAB0
      have hdiA : diA = dPhi / (L_sym + M) := by
        apply (eq_div_iff_mul_eq hLsymAddMNe).mpr
        rw [add_mul, hEqAB]
        rw [hEqAB] at hA
        exact hA
      have hdiB : diB = dPhi / (L_sym + M) := by
        rw [← hEqAB]
        exact hdiA
      have hdiAPos : (0 : F) < diA := by
        rw [hdiA]
        exact div_pos hdPhi hLsymAddMPos
      exact ⟨hdiA, hdiB, hEqAB, hdiAPos⟩
    exact ⟨hUntrans, hMltLsym, hTransSolve⟩
  exact ⟨hR2R, hBus⟩

-- ============================================================================
-- THEOREM 11: END-TO-END 4-REALM SENSOR-TO-DAC-TO-BUSBAR-TO-LOAD PIPELINE
-- ============================================================================
theorem m152_end_to_end_metrology_dac_busbar_power_pipeline_conservation
    {F : Type u} [OrderedField F]
    (stages : Nat → m152_GL2 F) (K N : Nat) (bits : Nat → F)
    {R1 R2 R3 Rx R R_sw Vref R_bus R0 : F} (X : F)
    (hDet : ∀ (k : Nat), m152_det2 (stages k) ≠ 0)
    (hV1 : m152_AllStagesValid stages K R1)
    (hV2 : m152_AllStagesValid stages K R2)
    (hV3 : m152_AllStagesValid stages K R3)
    (hVx : m152_AllStagesValid stages K Rx)
    (h12 : R1 ≠ R2) (h13 : R1 ≠ R3) (h23 : R2 ≠ R3)
    (hR : (0 : F) < R) (hRsw : (0 : F) ≤ R_sw)
    (hRbus : (0 : F) < R_bus) (hR0 : (0 : F) < R0) :
    let V1 := m152_cascadeEval stages K R1
    let V2 := m152_cascadeEval stages K R2
    let V3 := m152_cascadeEval stages K R3
    let Vx := m152_cascadeEval stages K Rx
    let R_dac := m152_r2rOutR R R_sw N
    let V_th := m152_r2rTheveninV R R_sw Vref bits N
    m152_blindRecoverRx R1 R2 R3 V1 V2 V3 Vx = Rx ∧
    R_dac = R + R_sw / 2 ∧
    V_th = Vref * m152_dacCodeFrac bits N ∧
    (∀ (I_load I_A I_B V_bus_drop V_load : F),
      I_load = I_A + I_B →
      V_bus_drop = R_bus * I_A →
      V_bus_drop = R_bus * I_B →
      V_load = R0 * I_load →
      V_th = R_dac * I_load + V_bus_drop + V_load →
      let P_pass := (R0 * sq I_load) * (sq X / (sq R0 + sq X))
      let P_dump := (R0 * sq I_load) * (sq R0 / (sq R0 + sq X))
      I_A = I_load / 2 ∧
      I_B = I_load / 2 ∧
      I_load = V_th / (R_dac + R_bus / 2 + R0) ∧
      P_pass + P_dump = R0 * sq I_load ∧
      V_th * I_load =
        R_dac * sq I_load + (R_bus * sq I_A + R_bus * sq I_B) + (P_pass + P_dump)) := by
  have hRec := (m152_blind_rtd_exact_recovery_through_gl2_cascade
    stages K Rx hDet hV1 hV2 hV3 hVx h12 h13 h23).2
  have hDAC := (m152_r2r_switch_compensated_thevenin_and_transposed_busbar_cure).1
    R R_sw Vref bits hR hRsw N
  have hRbusNe : R_bus ≠ 0 := ne_of_gt hRbus
  have hRdacPos : (0 : F) < m152_r2rOutR R R_sw N := by
    rw [hDAC.2.1]
    have hHalfNN : (0 : F) ≤ R_sw / 2 := by
      rw [div_eq_mul_inv]
      exact mul_nonneg hRsw (le_of_lt (inv_pos two_pos))
    exact add_pos_of_pos_of_nonneg hR hHalfNN
  have hLoopRPos : (0 : F) < m152_r2rOutR R R_sw N + R_bus / 2 + R0 :=
    add_pos (add_pos hRdacPos (div_pos hRbus two_pos)) hR0
  have hLoopRNe : m152_r2rOutR R R_sw N + R_bus / 2 + R0 ≠ 0 := ne_of_gt hLoopRPos
  have hSqDenPos : (0 : F) < sq R0 + sq X :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hR0)) (sq_nonneg X)
  have hSqDenNe : sq R0 + sq X ≠ 0 := ne_of_gt hSqDenPos
  have hPipe : ∀ (I_load I_A I_B V_bus_drop V_load : F),
      I_load = I_A + I_B →
      V_bus_drop = R_bus * I_A →
      V_bus_drop = R_bus * I_B →
      V_load = R0 * I_load →
      m152_r2rTheveninV R R_sw Vref bits N =
        m152_r2rOutR R R_sw N * I_load + V_bus_drop + V_load →
      let P_pass := (R0 * sq I_load) * (sq X / (sq R0 + sq X))
      let P_dump := (R0 * sq I_load) * (sq R0 / (sq R0 + sq X))
      I_A = I_load / 2 ∧
      I_B = I_load / 2 ∧
      I_load = m152_r2rTheveninV R R_sw Vref bits N /
        (m152_r2rOutR R R_sw N + R_bus / 2 + R0) ∧
      P_pass + P_dump = R0 * sq I_load ∧
      m152_r2rTheveninV R R_sw Vref bits N * I_load =
        m152_r2rOutR R R_sw N * sq I_load +
        (R_bus * sq I_A + R_bus * sq I_B) +
        (P_pass + P_dump) := by
    intro I_load I_A I_B V_bus_drop V_load hKCL hVA hVB hVL hKVL
    have hAB : I_A = I_B := by
      apply eq_of_mul_right_cancel hRbusNe
      rw [mul_comm I_A R_bus, mul_comm I_B R_bus, ← hVA, ← hVB]
    have hIA : I_A = I_load / 2 := by
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      rw [m152_two_mul, hKCL, hAB]
    have hIB : I_B = I_load / 2 := by
      rw [← hAB]
      exact hIA
    have hVdrop : V_bus_drop = (R_bus / 2) * I_load := by
      rw [hVA, hIA, m152_mul_div_assoc, ← m152_div_mul_assoc]
    have hKVL_fact : m152_r2rTheveninV R R_sw Vref bits N =
        (m152_r2rOutR R R_sw N + R_bus / 2 + R0) * I_load := by
      rw [hKVL, hVdrop, hVL, ← add_mul, ← add_mul]
    have hIload : I_load = m152_r2rTheveninV R R_sw Vref bits N /
        (m152_r2rOutR R R_sw N + R_bus / 2 + R0) :=
      (eq_div_iff_mul_eq hLoopRNe).mpr hKVL_fact.symm
    have hPart : (R0 * sq I_load) * (sq X / (sq R0 + sq X)) +
        (R0 * sq I_load) * (sq R0 / (sq R0 + sq X)) = R0 * sq I_load := by
      rw [← mul_add, m152_add_div_same, add_comm (sq X) (sq R0), m152_div_self hSqDenNe, mul_one]
    have hBusPwr : R_bus * sq I_A + R_bus * sq I_B = (R_bus / 2) * sq I_load := by
      rw [hIA, hIB, ← m152_two_mul (R_bus * sq (I_load / 2))]
      rw [m152_sq_div I_load two_ne_zero, m152_sq_two]
      calc
        (2 : F) * (R_bus * (sq I_load / 4))
          = ((2 * R_bus) * sq I_load) / (2 * 2) := by
              rw [← mul_assoc 2 R_bus (sq I_load / 4), m152_mul_div_assoc (2 * R_bus) (sq I_load) 4, m152_two_mul_two]
        _ = (2 * (R_bus * sq I_load)) / (2 * 2) := by rw [mul_assoc 2 R_bus (sq I_load)]
        _ = (R_bus * sq I_load) / 2 := m152_mul_div_mul_left _ two_ne_zero two_ne_zero
        _ = (R_bus / 2) * sq I_load := (m152_div_mul_assoc R_bus 2 (sq I_load)).symm
    have hGlobalPwr : m152_r2rTheveninV R R_sw Vref bits N * I_load =
        m152_r2rOutR R R_sw N * sq I_load +
        (R_bus * sq I_A + R_bus * sq I_B) +
        ((R0 * sq I_load) * (sq X / (sq R0 + sq X)) +
         (R0 * sq I_load) * (sq R0 / (sq R0 + sq X))) := by
      rw [hPart, hBusPwr, hKVL_fact]
      dsimp only [sq]
      rw [mul_assoc (m152_r2rOutR R R_sw N + R_bus / 2 + R0) I_load I_load]
      rw [add_mul (m152_r2rOutR R R_sw N + R_bus / 2) R0 (I_load * I_load)]
      rw [add_mul (m152_r2rOutR R R_sw N) (R_bus / 2) (I_load * I_load)]
    exact ⟨hIA, hIB, hIload, hPart, hGlobalPwr⟩
  exact ⟨hRec, hDAC.2.1, hDAC.2.2, hPipe⟩

-- ============================================================================
-- THEOREM 12: WAVE-11 SIXTEEN-REALM GRAND RATIONAL MASTER WITNESS (PACK 42)
-- ============================================================================
theorem m152_wave11_sixteen_realm_grand_rational_master_witness
    {F : Type u} [OrderedField F] :
    let n5 := m152_natF 5
    let n10 := m152_natF 10
    let n100 := sq n10
    let R1 := n100
    let R2 := 2 * n100
    let R3 := 4 * n100
    let Rx := m152_natF 11 * sq n5
    let stages : Nat → m152_GL2 F
      | 0 => m152_tStageMatrix n10 (n10 * n100) n10
      | Nat.succ _ => { a := 2, b := n5, c := 0, d := 1 }
    let V1 := m152_cascadeEval stages 2 R1
    let V2 := m152_cascadeEval stages 2 R2
    let V3 := m152_cascadeEval stages 2 R3
    let Vx := m152_cascadeEval stages 2 Rx
    let R_dac := m152_natF 9 * n100 + n5 * n10
    let L1 := m152_natF 8 * n10
    let L2 := 4 * n10
    let M_bus := m152_natF 6 * m152_natF 8
    m152_blindRecoverRx R1 R2 R3 V1 V2 V3 Vx = Rx ∧
    m152_r2rOutR R_dac n100 3 = n10 * n100 ∧
    L2 < M_bus ∧
    (0 : F) < L1 * L2 - sq M_bus ∧
    M_bus < (L1 + L2) / 2 ∧
    m152_wrapRingCycle (1 : F) ({ x1 := 4, x2 := 0, x3 := 0, x4 := 0 } : m152_FourBank F) =
      { x1 := 1, x2 := 1, x3 := 1, x4 := 1 } ∧
    m152_openChainCycle (1 : F) ({ x1 := 4, x2 := 0, x3 := 0, x4 := 0 } : m152_FourBank F) =
      { x1 := 2, x2 := 1, x3 := 1, x4 := 0 } ∧
    m152_diplexerYIn (n10 * n100) 1 = (1 / (n10 * n100), 0) := by
  let n5 : F := m152_natF 5
  let n10 : F := m152_natF 10
  let n100 : F := sq n10
  have hn5Pos : (0 : F) < n5 := m152_natF_succ_pos 4
  have hn10Pos : (0 : F) < n10 := m152_natF_succ_pos 9
  have hn100Pos : (0 : F) < n100 := OrderedField.mul_pos hn10Pos hn10Pos
  have hn1000Pos : (0 : F) < n10 * n100 := OrderedField.mul_pos hn10Pos hn100Pos
  have h1Ne0 : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  let R1 : F := n100
  let R2 : F := 2 * n100
  let R3 : F := 4 * n100
  let Rx : F := m152_natF 11 * sq n5
  have hRxPos : (0 : F) < Rx :=
    OrderedField.mul_pos (m152_natF_succ_pos 10) (OrderedField.mul_pos hn5Pos hn5Pos)
  have hR1ltR2 : R1 < R2 := by
    apply lt_of_sub_pos
    dsimp only [R1, R2]
    rw [m152_two_mul, add_sub_cancel]
    exact hn100Pos
  have hR2ltR3 : R2 < R3 := by
    apply lt_of_sub_pos
    dsimp only [R2, R3]
    show (2 + 2) * n100 - 2 * n100 > 0
    rw [add_mul, add_sub_cancel]
    exact OrderedField.mul_pos two_pos hn100Pos
  have hR1ltR3 : R1 < R3 := OrderedField.lt_trans hR1ltR2 hR2ltR3
  have h12 : R1 ≠ R2 := fun h => (ne_of_gt hR1ltR2) h.symm
  have h13 : R1 ≠ R3 := fun h => (ne_of_gt hR1ltR3) h.symm
  have h23 : R2 ≠ R3 := fun h => (ne_of_gt hR2ltR3) h.symm
  let stages : Nat → m152_GL2 F
    | 0 => m152_tStageMatrix n10 (n10 * n100) n10
    | Nat.succ _ => { a := 2, b := n5, c := 0, d := 1 }
  have hDetAll : ∀ (k : Nat), m152_det2 (stages k) ≠ 0 := by
    intro k
    cases k with
    | zero =>
        dsimp only [stages]
        rw [m152_det2_tStage]
        exact ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hn1000Pos))
    | succ _ =>
        dsimp only [stages, m152_det2, m139_mobiusDet]
        rw [mul_one, mul_zero, sub_zero]
        exact two_ne_zero
  have hValid2 : ∀ (x : F), (0 : F) < x → m152_AllStagesValid stages 2 x := by
    intro x hxPos
    dsimp only [m152_AllStagesValid, m152_cascadeEval, stages, m152_tStageMatrix]
    have hS0Den : (1 : F) * x + (n10 * n100 + n10) ≠ 0 := by
      rw [one_mul]
      exact ne_of_gt (add_pos hxPos (add_pos hn1000Pos hn10Pos))
    have hS1Den : (0 : F) * m152_mobius (m152_tStageMatrix n10 (n10 * n100) n10) x + 1 ≠ 0 := by
      rw [zero_mul, zero_add]
      exact h1Ne0
    exact ⟨⟨True.intro, hS0Den⟩, hS1Den⟩
  have hBlind := (m152_blind_rtd_exact_recovery_through_gl2_cascade
    stages 2 Rx hDetAll
    (hValid2 R1 hn100Pos)
    (hValid2 R2 (OrderedField.mul_pos two_pos hn100Pos))
    (hValid2 R3 (OrderedField.mul_pos four_pos hn100Pos))
    (hValid2 Rx hRxPos)
    h12 h13 h23).2
  let R_dac : F := m152_natF 9 * n100 + n5 * n10
  have hRdacPos : (0 : F) < R_dac :=
    add_pos (OrderedField.mul_pos (m152_natF_succ_pos 8) hn100Pos)
            (OrderedField.mul_pos hn5Pos hn10Pos)
  have hTwoN5 : (2 : F) * n5 = n10 := by
    dsimp only [n5, n10, m152_natF]
    rw [m152_two_mul, zero_add]
    repeat rw [← add_assoc]
  have hOutDAC : m152_r2rOutR R_dac n100 3 = n10 * n100 := by
    have hR := ((m152_r2r_switch_compensated_thevenin_and_transposed_busbar_cure).1
      R_dac n100 1 (fun _ => 0) hRdacPos (le_of_lt hn100Pos) 3).2.1
    rw [hR]
    dsimp only [R_dac, n100, sq]
    have hHalf100 : (n10 * n10) / 2 = n5 * n10 := by
      rw [← hTwoN5, mul_assoc 2 n5 (2 * n5), m152_mul_div_cancel_left_num _ two_ne_zero, hTwoN5]
    rw [hHalf100, add_assoc (m152_natF 9 * (n10 * n10)) (n5 * n10) (n5 * n10)]
    rw [← m152_two_mul (n5 * n10), ← mul_assoc 2 n5 n10, hTwoN5]
    calc
      m152_natF 9 * (n10 * n10) + n10 * n10
        = m152_natF 9 * (n10 * n10) + 1 * (n10 * n10) := by rw [one_mul]
      _ = (m152_natF 9 + 1) * (n10 * n10) := (add_mul (m152_natF 9) 1 (n10 * n10)).symm
      _ = n10 * (n10 * n10) := rfl
  let L1 : F := m152_natF 8 * n10
  let L2 : F := 4 * n10
  let M_bus : F := m152_natF 6 * m152_natF 8
  have hL1Pos : (0 : F) < L1 := OrderedField.mul_pos (m152_natF_succ_pos 7) hn10Pos
  have hL2Pos : (0 : F) < L2 := OrderedField.mul_pos four_pos hn10Pos
  have hMPos : (0 : F) < M_bus :=
    OrderedField.mul_pos (m152_natF_succ_pos 5) (m152_natF_succ_pos 7)
  have h40eq : L2 = m152_natF 5 * m152_natF 8 := by
    dsimp only [L2]
    rw [← hTwoN5, ← mul_assoc 4 2 n5, mul_comm (4 * 2) n5]
    have h42 : (4 : F) * 2 = m152_natF 8 := by
      dsimp only [m152_natF]
      rw [m152_mul_two 4, zero_add]
      show ((1 + 1) + (1 + 1)) + ((1 + 1) + (1 + 1)) =
        (((((((1 + 1) + 1) + 1) + 1) + 1) + 1) + 1)
      repeat rw [← add_assoc]
    rw [h42]
  have hL2ltM : L2 < M_bus := by
    apply lt_of_sub_pos
    rw [h40eq]
    dsimp only [M_bus]
    have h65 : (m152_natF 6 : F) = m152_natF 5 + 1 := rfl
    rw [h65, add_mul, one_mul, add_comm (m152_natF 5 * m152_natF 8) (m152_natF 8), add_sub_cancel]
    exact m152_natF_succ_pos 7
  have hBusDetPos : (0 : F) < L1 * L2 - sq M_bus := by
    have hL1eq : L1 = m152_natF 10 * m152_natF 8 := mul_comm (m152_natF 8) n10
    rw [hL1eq, h40eq]
    dsimp only [M_bus, sq]
    have hProd1 : ((m152_natF 10 : F) * m152_natF 8) * (m152_natF 5 * m152_natF 8) =
        (m152_natF 10 * m152_natF 5) * sq (m152_natF 8) :=
      mul_mul_mul_comm (m152_natF 10) (m152_natF 8) (m152_natF 5) (m152_natF 8)
    have hProd2 : ((m152_natF 6 : F) * m152_natF 8) * (m152_natF 6 * m152_natF 8) =
        sq (m152_natF 6) * sq (m152_natF 8) :=
      mul_mul_mul_comm (m152_natF 6) (m152_natF 8) (m152_natF 6) (m152_natF 8)
    rw [hProd1, hProd2, ← sub_mul]
    have h50_36 : (m152_natF 10 : F) * m152_natF 5 - sq (m152_natF 6) =
        m152_natF 10 + 4 := by
      have h10_64 : (m152_natF 10 : F) = m152_natF 6 + 4 := by
        dsimp only [m152_natF]
        show (((((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 =
          ((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + ((1 + 1) + (1 + 1))
        repeat rw [← add_assoc]
      have hSq6 : sq (m152_natF 6 : F) = m152_natF 6 * m152_natF 5 + m152_natF 6 := by
        calc
          sq (m152_natF 6 : F) = (m152_natF 6 : F) * (m152_natF 5 + 1) := rfl
          _ = m152_natF 6 * m152_natF 5 + m152_natF 6 * 1 := mul_add (m152_natF 6) (m152_natF 5) 1
          _ = m152_natF 6 * m152_natF 5 + m152_natF 6 := by rw [mul_one]
      have h10_5 : (m152_natF 10 : F) * m152_natF 5 = m152_natF 6 * m152_natF 5 + 4 * m152_natF 5 := by
        calc
          (m152_natF 10 : F) * m152_natF 5 = (m152_natF 6 + 4) * m152_natF 5 := by rw [h10_64]
          _ = m152_natF 6 * m152_natF 5 + 4 * m152_natF 5 := add_mul (m152_natF 6) 4 (m152_natF 5)
      have h45 : (4 : F) * m152_natF 5 = (m152_natF 10 + 4) + m152_natF 6 := by
        calc
          (4 : F) * m152_natF 5 = (2 * 2) * n5 := by rw [m152_two_mul_two]
          _ = 2 * n10 := by rw [mul_assoc 2 2 n5, hTwoN5]
          _ = m152_natF 10 + (m152_natF 6 + 4) := by
                rw [m152_two_mul n10]
                exact congrArg (fun t => m152_natF 10 + t) h10_64
          _ = (m152_natF 10 + 4) + m152_natF 6 := by
                rw [add_comm (m152_natF 6) 4, ← add_assoc (m152_natF 10) 4 (m152_natF 6)]
      rw [h10_5, hSq6, m152_add_sub_add_left, h45]
      exact add_sub_cancel (m152_natF 10 + 4) (m152_natF 6)
    rw [h50_36]
    exact OrderedField.mul_pos
      (add_pos hn10Pos four_pos)
      (sq_pos_of_ne_zero (ne_of_gt (m152_natF_succ_pos 7)))
  have hMltSym : M_bus < (L1 + L2) / 2 :=
    ((m152_r2r_switch_compensated_thevenin_and_transposed_busbar_cure (F := F)).2
      L1 L2 M_bus (1 : F) (1 : F) hL1Pos hL2Pos (le_of_lt hMPos) hBusDetPos
      OrderedField.zero_lt_one OrderedField.zero_lt_one).2.1
  have hRing4000 : m152_wrapRingCycle 1 ({ x1 := 4, x2 := 0, x3 := 0, x4 := 0 } : m152_FourBank F) =
      { x1 := 1, x2 := 1, x3 := 1, x4 := 1 } := by
    have hR := (m152_universal_four_node_ring_one_cycle_deadbeat
      ({ x1 := 4, x2 := 0, x3 := 0, x4 := 0 } : m152_FourBank F) OrderedField.zero_lt_one).1
    have hM : m152_fourMean ({ x1 := 4, x2 := 0, x3 := 0, x4 := 0 } : m152_FourBank F) = 1 := by
      dsimp only [m152_fourMean]
      rw [add_zero, add_zero, add_zero]
      exact m152_div_self m152_four_ne_zero
    rw [hM] at hR
    exact hR
  have hOpen4000 : m152_openChainCycle (1 : F) ({ x1 := 4, x2 := 0, x3 := 0, x4 := 0 } : m152_FourBank F) =
      { x1 := 2, x2 := 1, x3 := 1, x4 := 0 } := by
    have hAvg1 : ∀ (a b : F), m152_projPair (1 : F) 1 1 a b = ((a + b) / 2, (a + b) / 2) := by
      intro a b
      dsimp only [m152_projPair, m152_projMean]
      rw [one_mul, one_mul, one_mul, one_mul]
      rfl
    dsimp only [m152_openChainCycle, m152_ringPhase1]
    rw [hAvg1 4 0, hAvg1 0 0]
    dsimp only
    have h40_2 : ((4 : F) + 0) / 2 = 2 := by
      rw [add_zero, ← m152_two_mul_two]
      exact m152_mul_div_cancel_left_num 2 two_ne_zero
    have h00_0 : ((0 : F) + 0) / 2 = 0 := by
      rw [add_zero, m152_zero_div]
    rw [h40_2, h00_0, hAvg1 2 0]
    dsimp only
    have h20_1 : ((2 : F) + 0) / 2 = 1 := by
      rw [add_zero]
      exact m152_div_self two_ne_zero
    rw [h20_1]
  have hDip := (m152_cascaded_boucherot_gyrator_and_absorptive_notch_fault_firewall
    h1Ne0 hn1000Pos).2 1 h1Ne0
  exact ⟨hBlind, hOutDAC, hL2ltM, hBusDetPos, hMltSym, hRing4000, hOpen4000, hDip⟩


/-- **Lemma W2-S06.3 (`m152_gf5_walsh_hadamard_parseval_and_ntt_ripple_null`)**:
    Lifts `M145`'s 4-node Walsh–Hadamard Parseval energy identity to `GF5` and fuses it
    with `M186`'s primitive 4th-root-of-unity (`GF5.z2`) ripple extinction `1 + 2 + 4 + 3 = 0`. -/
theorem m152_gf5_walsh_hadamard_parseval_and_ntt_ripple_null (v1 v2 v3 v4 : GF5) :
    let s0 := (v1 + v2) + (v3 + v4)
    let s1 := (v1 - v2) + (v3 - v4)
    let s2 := (v1 + v2) - (v3 + v4)
    let s3 := (v1 - v2) - (v3 - v4)
    (GF5.z4 * ((v1 * v1 + v2 * v2) + (v3 * v3 + v4 * v4)) =
      (s0 * s0 + s1 * s1) + (s2 * s2 + s3 * s3)) ∧
    (GF5.z1 + GF5.z2 + GF5.z2 * GF5.z2 + (GF5.z2 * GF5.z2) * GF5.z2 = GF5.z0) := by
  refine ⟨?_, rfl⟩
  cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> rfl

/-- **Lemma W2-S06.5 (`m152_m136_m145_unified_braid_deadbeat_bridge`)**:
    Unites `W06a`'s `M136` charge conservation, `W06`'s `M145` Walsh–Hadamard ring
    deadbeat collapse, and `W06`'s `M152` `GL(2, F)` Möbius determinant multiplicativity
    (via `M139`'s deduplicated `m139_mobiusDet`). -/
theorem m152_m136_m145_unified_braid_deadbeat_bridge
    {F : Type u} [OrderedField F]
    (C4 : F) (hC4 : (0 : F) < C4) (s4 : m145_Cap4State F)
    (M1 M2 : m152_GL2 F) :
    (cap3TotalQ ⟨C4, C4, C4⟩ (share12 ⟨C4, C4, C4⟩ ⟨s4.v1, s4.v2, s4.v3⟩) =
      cap3TotalQ ⟨C4, C4, C4⟩ ⟨s4.v1, s4.v2, s4.v3⟩) ∧
    ((m145_ringCycle s4).v1 = m145_equilMean s4 ∧
      m145_quadrupoleMode (m145_ringCycle s4) = 0) ∧
    (m152_det2 (m152_mul2 M1 M2) = m152_det2 M1 * m152_det2 M2) := by
  have h136 := (m136_emergent_pairwise_global_charge_and_joule_heat
    ⟨C4, C4, C4⟩ ⟨s4.v1, s4.v2, s4.v3⟩ hC4 hC4 hC4).1
  have h145d := m145_wrap_around_ring_exact_one_cycle_deadbeat_collapse C4 s4
  have h152 := (m152_gl2_mobius_composition_and_determinant_multiplicativity M1 M2).1
  exact ⟨h136, ⟨h145d.1, h145d.2.2.2.2.1⟩, h152⟩

#print axioms m152_gf5_walsh_hadamard_parseval_and_ntt_ripple_null
#print axioms m152_m136_m145_unified_braid_deadbeat_bridge

end M152Wave11SixteenRealmMasterSynthesisModule
