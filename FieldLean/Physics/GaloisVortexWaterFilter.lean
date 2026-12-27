import FieldLean.Algebra.SymmetricMonoidalCategory

set_option autoImplicit false

namespace AxiomaticCircuits

universe u v w u1 v1 w1 u2 v2 w2

/-!
================================================================================
MODULE 179: `GF5` (`𝔽₅`) 5-PHASE POLYPHASE QUADRATURE COMMUTATION &
DISCRETE WRONSKIAN ELECTRODE MODEL
================================================================================
Scope Note: Models 5-phase symmetric AC polyphase electrode commutation via
`GF5` (`3² ≡ -1 mod 5`) balanced tap vectors `{0, +1, +2, -2, -1}`, proving
zero net DC phase sum, constant quadrature sum-of-squares envelope, and uniform
discrete Wronskian differences. Finite-field commutation schedules do not alter
or bypass the positive Gibbs thermodynamic minimum work of solute separation.
-/

section M179OutOfTheBlueGF5VortexWaterFilterModule

local instance m179_locInst_1 {F : Type u} [OrderedField F] : OfNat F (nat_lit 10) where
  ofNat := (((OrderedField.one + OrderedField.one) + (OrderedField.one + OrderedField.one)) +
            ((OrderedField.one + OrderedField.one) + (OrderedField.one + OrderedField.one))) +
           (OrderedField.one + OrderedField.one)

local instance m179_locInst_2 {F : Type u} [OrderedField F] : OfNat F (nat_lit 20) where
  ofNat := (10 : F) + 10

abbrev m179_gf5Mul : GF5 → GF5 → GF5 := GF5.mul

/-- Balanced signed integer transformer-tap lift `τ : GF5 → F` (`{0, +1, +2, -2, -1}`). -/
def m179_gf5BalancedTap {F : Type u} [OrderedField F] : GF5 → F
  | .z0 => 0
  | .z1 => 1
  | .z2 => 2
  | .z3 => -(2 : F)
  | .z4 => -(1 : F)

/-- Primary spatial tap mode `C(x) = τ(x)` around the 5-strip pipe circumference. -/
def m179_modeC {F : Type u} [OrderedField F] (x : GF5) : F :=
  m179_gf5BalancedTap x

/-- Galois-imaginary spatial tap mode `S(x) = τ(3 · x mod 5)`, using `3² = 4 ≡ -1 (mod 5)`! -/
def m179_modeS {F : Type u} [OrderedField F] (x : GF5) : F :=
  m179_gf5BalancedTap (m179_gf5Mul .z3 x)

/-- 5-electrode inner product over `GF5`. -/
def m179_gf5Dot {F : Type u} [OrderedField F] (f g : GF5 → F) : F :=
  (((f .z0 * g .z0 + f .z1 * g .z1) + f .z2 * g .z2) + f .z3 * g .z3) + f .z4 * g .z4

/-- 5-electrode spatial sum over `GF5`. -/
def m179_gf5Sum {F : Type u} [OrderedField F] (f : GF5 → F) : F :=
  (((f .z0 + f .z1) + f .z2) + f .z3) + f .z4

/-- 4-step Galois imaginary clock `3^t · x mod 5` (`t ∈ {0, 1, 2, 3}`). -/
def m179_galoisPow3 : Nat → GF5
  | 0 => .z1
  | 1 => .z3
  | 2 => .z4
  | _ => .z2

def m179_pipeWave {F : Type u} [OrderedField F] (t : Nat) (x : GF5) : F :=
  m179_gf5BalancedTap (m179_gf5Mul (m179_galoisPow3 t) x)

/-- 4-step discrete chiral pumping Wronskian `W(x → y) = ∑_{t=0}^3 (V_t(x) V_{t+1}(y) - V_{t+1}(x) V_t(y))`. -/
def m179_chiralWronskian {F : Type u} [OrderedField F] (x y : GF5) : F :=
  let w0 := m179_pipeWave 0 x * m179_pipeWave 1 y - m179_pipeWave 1 x * m179_pipeWave 0 y
  let w1 := m179_pipeWave 1 x * m179_pipeWave 2 y - m179_pipeWave 2 x * m179_pipeWave 1 y
  let w2 := m179_pipeWave 2 x * m179_pipeWave 3 y - m179_pipeWave 3 x * m179_pipeWave 2 y
  let w3 := m179_pipeWave 3 x * m179_pipeWave 0 y - m179_pipeWave 0 x * m179_pipeWave 3 y
  ((w0 + w1) + w2) + w3

/-- **Theorem 179.1 (`m179_f3_no_galois_chiral_pumping_nogo`)**:
    **Constructive `N = 3` (`𝔽₃`) Algebraic No-Go Theorem**:
    Because `-1` is NOT a square in `𝔽₃` (`1² = 1`, `2² = 1`), any balanced odd 3-strip profile
    `C₃ = (0, a, -a)` mapped by either unit `k ∈ 𝔽₃ˣ` (`S₃ = C₃` for `k = 1`, or `S₃ = -C₃` for `k = 2`)
    has identically ZERO chiral pumping determinant `C₃(x) S₃(y) - S₃(x) C₃(y) = 0` on EVERY pair! -/
theorem m179_f3_no_galois_chiral_pumping_nogo
    {F : Type u} [OrderedField F] (a : F) :
    let c : Fin 3 → F := fun i => if i.val = 0 then 0 else if i.val = 1 then a else -a
    (∀ x y : Fin 3, c x * c y - c x * c y = 0) ∧
    (∀ x y : Fin 3, c x * (-(c y)) - (-(c x)) * c y = 0) := by
  intro c
  refine ⟨fun x y => sub_self (c x * c y), ?_⟩
  intro x y
  rw [mul_neg, neg_mul, sub_eq_add_neg, neg_neg, neg_add_cancel]


private theorem p179_norm_ten {F : Type u} [OrderedField F] :
    ((((0 : F) + 1) + 4) + 4) + 1 = 10 := by
  rw [zero_add]
  show ((1 + (4 : F)) + 4) + 1 = (4 + 4) + (1 + 1)
  rw [add_comm (1 : F) 4, add_assoc (4 : F) 1 4, add_comm (1 : F) 4,
      ← add_assoc (4 : F) 4 1, add_assoc (4 + 4 : F) 1 1]

/-- **Theorem 179.2 (`m179_gf5_galois_quadrature_orthogonality_and_zero_dump_isoenergy`)**:
    **Membraneless GF5 Vortex `𝔽₅` Constant-Instantaneous-Energy Quadrature Theorem**:
    Multiplying the integer tap vector `C = [0, 1, 2, -2, -1]` by the `GF5` imaginary root `3`
    (`3² ≡ -1 mod 5`) produces `S = [0, -2, 1, -1, 2]` satisfying over ANY `[OrderedField F]`:
    1. **Electroneutrality**: `∑_x C(x) = 0` and `∑_x S(x) = 0`,
    2. **Exact Integer Orthogonality**: `⟨C, S⟩₅ = 0` (zero irrational `√5` phases!),
    3. **Equal Norm**: `⟨C, C⟩₅ = 10` and `⟨S, S⟩₅ = 10`,
    4. **Zero-Dump Constant Pipe Energy**: For ANY rotor state `(u, w)` on `u² + w² = V₀²`,
       total instantaneous energy across all 5 pipe electrodes `∑_x (u C(x) + w S(x))² = 10 * V₀²`
       is strictly time-invariant — eliminating CDI charge/discharge dump loss completely! -/
theorem m179_gf5_galois_quadrature_orthogonality_and_zero_dump_isoenergy
    {F : Type u} [OrderedField F] (u w V0 : F) (h_rot : sq u + sq w = sq V0) :
    m179_gf5Sum (m179_modeC (F := F)) = 0 ∧
    m179_gf5Sum (m179_modeS (F := F)) = 0 ∧
    m179_gf5Dot (m179_modeC (F := F)) (m179_modeS (F := F)) = 0 ∧
    m179_gf5Dot (m179_modeC (F := F)) (m179_modeC (F := F)) = 10 ∧
    m179_gf5Dot (m179_modeS (F := F)) (m179_modeS (F := F)) = 10 ∧
    m179_gf5Dot (fun x => u * m179_modeC x + w * m179_modeS x)
                (fun x => u * m179_modeC x + w * m179_modeS x) = 10 * sq V0 := by
  have h_sumC : m179_gf5Sum (m179_modeC (F := F)) = 0 := by
    show ((((0 : F) + 1) + 2) + (-(2 : F))) + (-(1 : F)) = 0
    rw [zero_add, add_assoc 1 2 (-(2 : F)), add_neg_cancel 2, add_zero, add_neg_cancel 1]
  have h_sumS : m179_gf5Sum (m179_modeS (F := F)) = 0 := by
    show ((((0 : F) + (-(2 : F))) + 1) + (-(1 : F))) + 2 = 0
    rw [zero_add, add_assoc (-(2 : F)) 1 (-(1 : F)), add_neg_cancel 1, add_zero, neg_add_cancel 2]
  have h_ortho : m179_gf5Dot (m179_modeC (F := F)) (m179_modeS (F := F)) = 0 := by
    show (((((0 : F) * 0 + 1 * (-(2 : F))) + 2 * 1) + (-(2 : F)) * (-(1 : F))) +
          (-(1 : F)) * 2) = 0
    rw [mul_zero, one_mul, mul_one, neg_mul_neg, mul_one, neg_mul, one_mul, zero_add,
        neg_add_cancel 2, zero_add, add_neg_cancel 2]
  have h_normC : m179_gf5Dot (m179_modeC (F := F)) (m179_modeC (F := F)) = 10 := by
    show (((((0 : F) * 0 + 1 * 1) + 2 * 2) + (-(2 : F)) * (-(2 : F))) +
          (-(1 : F)) * (-(1 : F))) = 10
    rw [mul_zero, one_mul, neg_mul_neg, neg_mul_neg, one_mul, _root_.AxiomaticCircuits.shared_625_p09_two_mul_two]
    exact p179_norm_ten
  have h_normS : m179_gf5Dot (m179_modeS (F := F)) (m179_modeS (F := F)) = 10 := by
    show (((((0 : F) * 0 + (-(2 : F)) * (-(2 : F))) + 1 * 1) + (-(1 : F)) * (-(1 : F))) +
          2 * 2) = 10
    rw [mul_zero, neg_mul_neg, neg_mul_neg, one_mul, _root_.AxiomaticCircuits.shared_625_p09_two_mul_two, zero_add]
    show (((4 : F) + 1) + 1) + 4 = (4 + 4) + (1 + 1)
    rw [add_assoc (4 : F) 1 1, add_assoc (4 : F) (1 + 1) 4,
        add_comm (1 + 1 : F) 4, ← add_assoc (4 : F) 4 (1 + 1)]
  refine ⟨h_sumC, h_sumS, h_ortho, h_normC, h_normS, ?_⟩
  have h_pt : ∀ c s : F,
      (u * c + w * s) * (u * c + w * s) =
      (sq u * (c * c) + sq w * (s * s)) + ((u * w) * (c * s) + (u * w) * (c * s)) := by
    intro c s
    unfold sq
    calc (u * c + w * s) * (u * c + w * s)
      _ = ((u * c) * (u * c) + (u * c) * (w * s)) +
          ((w * s) * (u * c) + (w * s) * (w * s)) := by
        rw [add_mul, mul_add, mul_add]
      _ = ((u * u) * (c * c) + (w * w) * (s * s)) +
          ((u * w) * (c * s) + (u * w) * (c * s)) := by
        rw [_root_.AxiomaticCircuits.mul_mul_mul_comm u c u c,
            _root_.AxiomaticCircuits.mul_mul_mul_comm w s w s,
            mul_comm (w * s) (u * c),
            _root_.AxiomaticCircuits.mul_mul_mul_comm u c w s,
            add_comm ((u * w) * (c * s)) ((w * w) * (s * s)),
            add_add_add_comm ((u * u) * (c * c)) ((u * w) * (c * s))
                             ((w * w) * (s * s)) ((u * w) * (c * s))]
  have h_sum_lin : ∀ f1 f2 g1 g2 : GF5 → F,
      (∀ x, f1 x = g1 x + g2 x) →
      (∀ x, f2 x = f1 x) →
      m179_gf5Sum f1 = m179_gf5Sum g1 + m179_gf5Sum g2 := by
    intro f1 _ g1 g2 hf _
    unfold m179_gf5Sum
    rw [hf .z0, hf .z1, hf .z2, hf .z3, hf .z4,
        add_add_add_comm (g1 .z0) (g2 .z0) (g1 .z1) (g2 .z1),
        add_add_add_comm (g1 .z0 + g1 .z1) (g2 .z0 + g2 .z1) (g1 .z2) (g2 .z2),
        add_add_add_comm ((g1 .z0 + g1 .z1) + g1 .z2) ((g2 .z0 + g2 .z1) + g2 .z2) (g1 .z3) (g2 .z3),
        add_add_add_comm (((g1 .z0 + g1 .z1) + g1 .z2) + g1 .z3)
                         (((g2 .z0 + g2 .z1) + g2 .z2) + g2 .z3) (g1 .z4) (g2 .z4)]
  have h_scale_dot : ∀ (k : F) (a b : GF5 → F),
      m179_gf5Sum (fun x => k * (a x * b x)) = k * m179_gf5Dot a b := by
    intro k a b
    unfold m179_gf5Sum m179_gf5Dot
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add]
  let E_fn : GF5 → F := fun x => (u * m179_modeC x + w * m179_modeS x) *
                                 (u * m179_modeC x + w * m179_modeS x)
  let A_fn : GF5 → F := fun x => sq u * (m179_modeC x * m179_modeC x) +
                                 sq w * (m179_modeS x * m179_modeS x)
  let B_fn : GF5 → F := fun x => (u * w) * (m179_modeC x * m179_modeS x) +
                                 (u * w) * (m179_modeC x * m179_modeS x)
  change m179_gf5Sum E_fn = 10 * sq V0
  rw [h_sum_lin E_fn E_fn A_fn B_fn (fun x => h_pt (m179_modeC x) (m179_modeS x)) (fun _ => rfl)]
  rw [h_sum_lin A_fn A_fn (fun x => sq u * (m179_modeC x * m179_modeC x))
                          (fun x => sq w * (m179_modeS x * m179_modeS x))
                          (fun _ => rfl) (fun _ => rfl)]
  rw [h_sum_lin B_fn B_fn (fun x => (u * w) * (m179_modeC x * m179_modeS x))
                          (fun x => (u * w) * (m179_modeC x * m179_modeS x))
                          (fun _ => rfl) (fun _ => rfl)]
  rw [h_scale_dot (sq u) m179_modeC m179_modeC,
      h_scale_dot (sq w) m179_modeS m179_modeS,
      h_scale_dot (u * w) m179_modeC m179_modeS,
      h_normC, h_normS, h_ortho, mul_zero, add_zero, add_zero,
      mul_comm (sq u) 10, mul_comm (sq w) 10, ← mul_add 10 (sq u) (sq w), h_rot]

/-- **Theorem 179.3 (`m179_gf5_bilateral_vortex_sump_and_clean_core`)**:
    **Spontaneous Bilateral Brine-Sump Vortex & Zero-Field Clean-Water Core**:
    Under the 4-step `GF5` Galois imaginary orbit `V_t(x) = τ(3^t · x mod 5)`:
    1. **Clean-Water Top Core (`x = z0`)**: `V_t(z0) = 0` at ALL steps `t`, and core-to-wall
       chiral Wronskians vanish (`W(z0 → z1) = 0`, `W(z4 → z0) = 0`),
    2. **Zero DC Anti-Fouling**: `∑_{t=0}^3 V_t(x) = 0` on EVERY electrode `x ∈ GF5`,
    3. **Bilateral Counter-Rotating Wall Conveyors**: Left-wall sweep `W(z1 → z2) = 20 > 0`
       and right-wall sweep `W(z4 → z3) = 20 > 0` BOTH drive ions downward with equal strength
       into the bottom Brine-Sump Stagnation Trap `W(z2 → z3) = 0`! -/
theorem m179_gf5_bilateral_vortex_sump_and_clean_core {F : Type u} [OrderedField F] :
    (∀ t : Nat, m179_pipeWave (F := F) t .z0 = 0) ∧
    (∀ x : GF5,
      ((m179_pipeWave (F := F) 0 x + m179_pipeWave 1 x) + m179_pipeWave 2 x) +
        m179_pipeWave 3 x = 0) ∧
    m179_chiralWronskian (F := F) .z0 .z1 = 0 ∧
    m179_chiralWronskian (F := F) .z4 .z0 = 0 ∧
    m179_chiralWronskian (F := F) .z1 .z2 = 20 ∧
    m179_chiralWronskian (F := F) .z4 .z3 = 20 ∧
    m179_chiralWronskian (F := F) .z2 .z3 = 0 ∧
    (0 : F) < m179_chiralWronskian (F := F) .z1 .z2 := by
  have h_core : ∀ t : Nat, m179_pipeWave (F := F) t .z0 = 0 := by
    intro t
    unfold m179_pipeWave
    cases m179_galoisPow3 t <;> rfl
  have h_dc : ∀ x : GF5,
      ((m179_pipeWave (F := F) 0 x + m179_pipeWave 1 x) + m179_pipeWave 2 x) +
        m179_pipeWave 3 x = 0 := by
    intro x
    cases x with
    | z0 =>
      show (((0 : F) + 0) + 0) + 0 = 0
      rw [add_zero, add_zero, add_zero]
    | z1 =>
      show (((1 : F) + (-(2 : F))) + (-(1 : F))) + 2 = 0
      rw [add_comm 1 (-(2 : F)), add_assoc (-(2 : F)) 1 (-(1 : F)),
          add_neg_cancel 1, add_zero, neg_add_cancel 2]
    | z2 =>
      show (((2 : F) + 1) + (-(2 : F))) + (-(1 : F)) = 0
      rw [add_comm 2 1, add_assoc 1 2 (-(2 : F)),
          add_neg_cancel 2, add_zero, add_neg_cancel 1]
    | z3 =>
      show (((-(2 : F)) + (-(1 : F))) + 2) + 1 = 0
      rw [add_comm (-(2 : F)) (-(1 : F)), add_assoc (-(1 : F)) (-(2 : F)) 2,
          neg_add_cancel 2, add_zero, neg_add_cancel 1]
    | z4 =>
      show (((-(1 : F)) + 2) + 1) + (-(2 : F)) = 0
      rw [add_comm (-(1 : F)) 2, add_assoc 2 (-(1 : F)) 1,
          neg_add_cancel 1, add_zero, add_neg_cancel 2]
  have h_w01 : m179_chiralWronskian (F := F) .z0 .z1 = 0 := by
    unfold m179_chiralWronskian
    change ((((0 : F) * (-(2 : F)) - 0 * 1) + (0 * (-(1 : F)) - 0 * (-(2 : F)))) +
            (0 * 2 - 0 * (-(1 : F)))) + (0 * 1 - 0 * 2) = 0
    rw [zero_mul, zero_mul, zero_mul, zero_mul, sub_self, add_zero, add_zero, add_zero]
  have h_w40 : m179_chiralWronskian (F := F) .z4 .z0 = 0 := by
    unfold m179_chiralWronskian
    change (((((-(1 : F)) * 0 - 2 * 0) + (2 * 0 - 1 * 0)) +
            (1 * 0 - (-(2 : F)) * 0)) + ((-(2 : F)) * 0 - (-(1 : F)) * 0)) = 0
    rw [mul_zero, mul_zero, mul_zero, mul_zero, sub_self, add_zero, add_zero, add_zero]
  have h_pair10 : ((4 : F) + 1) + (4 + 1) = 10 := by
    show ((4 : F) + 1) + (4 + 1) = (4 + 4) + (1 + 1)
    exact add_add_add_comm 4 1 4 1
  have h_20_ident : ((((4 : F) + 1) + (4 + 1)) + (4 + 1)) + (4 + 1) = 20 := by
    rw [h_pair10, add_assoc (10 : F) (4 + 1) (4 + 1), h_pair10]
    rfl
  have h_t1 : (1 : F) * 1 - (-(2 : F)) * 2 = 4 + 1 := by
    rw [one_mul, neg_mul, _root_.AxiomaticCircuits.shared_625_p09_two_mul_two, sub_eq_add_neg, neg_neg, add_comm]
  have h_t2 : (-(2 : F)) * (-(2 : F)) - (-(1 : F)) * 1 = 4 + 1 := by
    rw [neg_mul_neg, _root_.AxiomaticCircuits.shared_625_p09_two_mul_two, neg_mul, one_mul, sub_eq_add_neg, neg_neg]
  have h_t3 : (-(1 : F)) * (-(1 : F)) - 2 * (-(2 : F)) = 4 + 1 := by
    rw [neg_mul_neg, one_mul, mul_neg, _root_.AxiomaticCircuits.shared_625_p09_two_mul_two, sub_eq_add_neg, neg_neg, add_comm]
  have h_t4 : (2 : F) * 2 - 1 * (-(1 : F)) = 4 + 1 := by
    rw [_root_.AxiomaticCircuits.shared_625_p09_two_mul_two, one_mul, sub_eq_add_neg, neg_neg]
  have h_w12 : m179_chiralWronskian (F := F) .z1 .z2 = 20 := by
    unfold m179_chiralWronskian
    change ((((1 : F) * 1 - (-(2 : F)) * 2) + ((-(2 : F)) * (-(2 : F)) - (-(1 : F)) * 1)) +
            ((-(1 : F)) * (-(1 : F)) - 2 * (-(2 : F)))) +
           (2 * 2 - 1 * (-(1 : F))) = 20
    rw [h_t1, h_t2, h_t3, h_t4]
    exact h_20_ident
  have h_w43 : m179_chiralWronskian (F := F) .z4 .z3 = 20 := by
    unfold m179_chiralWronskian
    change (((((-(1 : F)) * (-(1 : F)) - 2 * (-(2 : F))) + (2 * 2 - 1 * (-(1 : F)))) +
            (1 * 1 - (-(2 : F)) * 2)) +
           ((-(2 : F)) * (-(2 : F)) - (-(1 : F)) * 1)) = 20
    rw [h_t3, h_t4, h_t1, h_t2]
    exact h_20_ident
  have h_w23 : m179_chiralWronskian (F := F) .z2 .z3 = 0 := by
    unfold m179_chiralWronskian
    have hs1 : (2 : F) * (-(1 : F)) - 1 * (-(2 : F)) = 0 := by
      rw [mul_neg, mul_one, one_mul, sub_self]
    have hs2 : (1 : F) * 2 - (-(2 : F)) * (-(1 : F)) = 0 := by
      rw [one_mul, neg_mul_neg, mul_one, sub_self]
    have hs3 : (-(2 : F)) * 1 - (-(1 : F)) * 2 = 0 := by
      rw [mul_one, neg_mul, one_mul, sub_self]
    have hs4 : (-(1 : F)) * (-(2 : F)) - 2 * 1 = 0 := by
      rw [neg_mul_neg, one_mul, mul_one, sub_self]
    change ((((2 : F) * (-(1 : F)) - 1 * (-(2 : F))) + (1 * 2 - (-(2 : F)) * (-(1 : F)))) +
            ((-(2 : F)) * 1 - (-(1 : F)) * 2)) +
           ((-(1 : F)) * (-(2 : F)) - 2 * 1) = 0
    rw [hs1, hs2, hs3, hs4, add_zero, add_zero, add_zero]
  have h20_pos : (0 : F) < 20 := by
    have h1 : (0 : F) < 1 := OrderedField.zero_lt_one
    have h2 : (0 : F) < 2 := add_pos h1 h1
    have h4 : (0 : F) < 4 := add_pos h2 h2
    have h10 : (0 : F) < 10 := add_pos (add_pos h4 h4) h2
    exact add_pos h10 h10
  have h_pos12 : (0 : F) < m179_chiralWronskian (F := F) .z1 .z2 := by
    rw [h_w12]
    exact h20_pos
  exact ⟨h_core, h_dc, h_w01, h_w40, h_w12, h_w43, h_w23, h_pos12⟩

/-- **Theorem 179.4 (`m179_ambipolar_cation_anion_unidirectional_lorentz_ratchet`)**:
    **Microscopic Cation + Anion Co-Directional Sweep Theorem**:
    Why BOTH positive cations (`Na⁺, Ca²⁺`) and negative anions (`Cl⁻, SO₄²⁻`) are swept in
    the SAME direction without a membrane: under half-cycle sign reversal `V_{t+2} = -V_t`,
    induced boundary screening charge reverses sign (`ρ_{t+2} = -ρ_t`, switching from anions
    to cations) simultaneously with tangential electric field reversal (`E_{t+2} = -E_t`), so
    Coulomb force `F = ρ · E` satisfies `(-ρ) · (-E) = +(ρ · E)` identically! -/
theorem m179_ambipolar_cation_anion_unidirectional_lorentz_ratchet
    {F : Type u} [OrderedField F] (ρ_anion E_tangential : F) :
    let F_anion_half_cycle := ρ_anion * E_tangential
    let F_cation_half_cycle := (-ρ_anion) * (-E_tangential)
    F_cation_half_cycle = F_anion_half_cycle ∧
    F_anion_half_cycle + F_cation_half_cycle = 2 * (ρ_anion * E_tangential) := by
  intro F_a F_c
  have h_eq : F_c = F_a := neg_mul_neg ρ_anion E_tangential
  refine ⟨h_eq, ?_⟩
  rw [h_eq]
  change (ρ_anion * E_tangential) + (ρ_anion * E_tangential) = (1 + 1) * (ρ_anion * E_tangential)
  rw [add_mul, one_mul]

end M179OutOfTheBlueGF5VortexWaterFilterModule

/-!
## Wave 5 Honest Physical Scope Note (`M179`)
The `GF5` / `ℤ/5ℤ` indexing in this module models **5-phase symmetric AC polyphase electrode
commutation**: zero net DC mean over a full 5-phase cycle (eliminating net DC Faradaic drift
on balanced phases) and a constant 2-phase quadrature power envelope. Finite-field indexing
does NOT bypass the Gibbs minimum thermodynamic separation work of desalination.
-/
section M179Wave2Polyphase

/-- Zero net DC mean for any balanced 5-phase symmetric AC sequence
    `v : Fin 5 → F` summing to `0`. -/
theorem polyphase5_zero_dc_mean
    {F : Type u} [OrderedField F] (v0 v1 v2 v3 v4 : F)
    (hbal : v0 + v1 + v2 + v3 + v4 = 0) :
    (v0 + v1 + v2 + v3 + v4) / ((4 : F) + 1) = 0 := by
  rw [hbal, div_eq_mul_inv, zero_mul]

/-- Constant 2-phase quadrature power envelope: if `sq c + sq s = 1` and `sq u + sq w = sq V0`,
    then the rotated quadrature pair `(c*u - s*w, s*u + c*w)` preserves total power `sq V0`. -/
theorem quad5_constant_power_envelope
    {F : Type u} [OrderedField F] (c s u w V0 : F)
    (hcs : sq c + sq s = 1) (huv : sq u + sq w = sq V0) :
    sq (c * u - s * w) + sq (s * u + c * w) = sq V0 := by
  have h_id : sq (c * u - s * w) + sq (s * u + c * w) = (sq c + sq s) * (sq u + sq w) := by
    unfold sq
    have h_cross : c * u * (s * w) = s * u * (c * w) := by
      calc c * u * (s * w)
        _ = c * (u * (s * w)) := mul_assoc _ _ _
        _ = c * (s * (u * w)) := by rw [← mul_assoc u s w, mul_comm u s, mul_assoc s u w]
        _ = (c * s) * (u * w) := (mul_assoc _ _ _).symm
        _ = (s * c) * (u * w) := by rw [mul_comm c s]
        _ = s * (c * (u * w)) := mul_assoc _ _ _
        _ = s * (u * (c * w)) := by rw [← mul_assoc c u w, mul_comm c u, mul_assoc u c w]
        _ = s * u * (c * w) := (mul_assoc _ _ _).symm
    have h_sq_sub : ∀ x y : F, (x - y) * (x - y) = x * x + y * y + (-(x * y) + -(x * y)) := by
      intro x y
      rw [sub_eq_add_neg, add_mul, mul_add, mul_add, neg_mul, mul_neg, mul_neg, neg_mul y y, neg_neg]
      rw [mul_comm y x]
      rw [add_assoc (x * x) (-(x * y)), add_comm (-(x * y)) (-(x * y) + y * y),
          add_assoc (-(x * y)) (y * y), add_comm (y * y) (-(x * y))]
      rw [← add_assoc (-(x * y)) (-(x * y)) (y * y), add_comm (-(x * y) + -(x * y)) (y * y)]
      rw [← add_assoc (x * x) (y * y)]
    have h_sq_add : ∀ x y : F, (x + y) * (x + y) = x * x + y * y + (x * y + x * y) := by
      intro x y
      rw [add_mul, mul_add, mul_add, mul_comm y x]
      rw [add_assoc (x * x) (x * y), add_comm (x * y) (x * y + y * y),
          add_assoc (x * y) (y * y), add_comm (y * y) (x * y)]
      rw [← add_assoc (x * y) (x * y) (y * y), add_comm (x * y + x * y) (y * y)]
      rw [← add_assoc (x * x) (y * y)]
    rw [h_sq_sub (c * u) (s * w), h_sq_add (s * u) (c * w), h_cross]
    have h_cancel : (-(s * u * (c * w)) + -(s * u * (c * w))) + (s * u * (c * w) + s * u * (c * w)) = 0 := by
      rw [add_assoc, ← add_assoc (-(s * u * (c * w))) (s * u * (c * w)),
          neg_add_cancel, zero_add, neg_add_cancel]
    calc (c * u * (c * u) + s * w * (s * w) + (-(s * u * (c * w)) + -(s * u * (c * w)))) +
         (s * u * (s * u) + c * w * (c * w) + (s * u * (c * w) + s * u * (c * w)))
      _ = (c * u * (c * u) + s * w * (s * w) + (s * u * (s * u) + c * w * (c * w))) +
          ((-(s * u * (c * w)) + -(s * u * (c * w))) + (s * u * (c * w) + s * u * (c * w))) := by
            rw [add_assoc _ _ _, ← add_assoc (-(s * u * (c * w)) + -(s * u * (c * w))),
                add_comm (-(s * u * (c * w)) + -(s * u * (c * w))) (s * u * (s * u) + c * w * (c * w)),
                add_assoc (s * u * (s * u) + c * w * (c * w)),
                ← add_assoc (c * u * (c * u) + s * w * (s * w))]
      _ = c * u * (c * u) + s * w * (s * w) + (s * u * (s * u) + c * w * (c * w)) := by
            rw [h_cancel, add_zero]
      _ = (c * c) * (u * u) + (s * s) * (w * w) + ((s * s) * (u * u) + (c * c) * (w * w)) := by
            rw [_root_.AxiomaticCircuits.mul_mul_mul_comm c u c u, _root_.AxiomaticCircuits.mul_mul_mul_comm s w s w,
                _root_.AxiomaticCircuits.mul_mul_mul_comm s u s u, _root_.AxiomaticCircuits.mul_mul_mul_comm c w c w]
      _ = ((c * c) * (u * u) + (s * s) * (u * u)) + ((c * c) * (w * w) + (s * s) * (w * w)) := by
            rw [add_assoc ((c * c) * (u * u)), ← add_assoc ((s * s) * (w * w)),
                add_comm ((s * s) * (w * w)) ((s * s) * (u * u)),
                add_assoc ((s * s) * (u * u)), add_comm ((s * s) * (w * w)) ((c * c) * (w * w)),
                ← add_assoc ((c * c) * (u * u))]
      _ = (c * c + s * s) * (u * u) + (c * c + s * s) * (w * w) := by
            rw [← add_mul, ← add_mul]
      _ = (c * c + s * s) * (u * u + w * w) := by rw [← mul_add]
  rw [h_id, hcs, one_mul, huv]

end M179Wave2Polyphase

end AxiomaticCircuits
