/-!
================================================================================
MODULE M148: EMERGENT N-BIT R-2R LADDER SELF-REPLICATION INDUCTION,
CODE-INVARIANT OUTPUT IMPEDANCE UNDER CMOS SWITCH MATCHING &
THERMOMETER-SEGMENTED MAJOR-CARRY MONOTONICITY
================================================================================
Constructed strictly bottom-up from raw nodal KCL and resistive branch laws over
an arbitrary `OrderedField F` (`Init`-only, zero external imports, zero `simp`,
zero `funext`, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero
`sorryAx`, zero custom `axiom`, zero local `OfNat` instances, zero postulated
Thevenin or superposition decrees).
================================================================================
-/

section M148R2RSelfSimilaritySwitchMatchingDNLModule

def m148_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m148_natF k + 1

def m148_pow2 {F : Type u} [OrderedField F] : Nat → F
  | 0 => 1
  | Nat.succ k => 2 * m148_pow2 k

/-- Parallel combination `(Ra * Rb) / (Ra + Rb)` derived from raw nodal KCL. -/
def m148_parR {F : Type u} [OrderedField F] (Ra Rb : F) : F :=
  (Ra * Rb) / (Ra + Rb)

/-- Open-circuit voltage divider `(Rb * Va + Ra * Vb) / (Ra + Rb)` derived from raw nodal KCL. -/
def m148_stageVth {F : Type u} [OrderedField F] (Ra Rb Va Vb : F) : F :=
  (Rb * Va + Ra * Vb) / (Ra + Rb)

/-- Recursive N-stage R-2R ladder Thevenin output resistance starting from `2R = R + R` ground termination. -/
def m148_r2rRth {F : Type u} [OrderedField F] (R : F) : Nat → F
  | 0 => R
  | Nat.succ k => m148_parR (m148_r2rRth R k + R) (2 * R)

/-- Recursive N-stage R-2R ladder open-circuit output voltage for digital bit weights `bits : Nat → F`. -/
def m148_r2rVout {F : Type u} [OrderedField F] (R Vref : F) (bits : Nat → F) : Nat → F
  | 0 => 0
  | Nat.succ k =>
      m148_stageVth (m148_r2rRth R k + R) (2 * R) (m148_r2rVout R Vref bits k) (bits k * Vref)

/-- Binary-weighted digital code numerator `∑_{j < N} bits(j) · 2^j`. -/
def m148_binWeightSum {F : Type u} [OrderedField F] (bits : Nat → F) : Nat → F
  | 0 => 0
  | Nat.succ k => m148_binWeightSum bits k + bits k * m148_pow2 k

/-- Recursive N-stage R-2R ladder Thevenin resistance with matched CMOS switch `R_sw`
    and absorbed horizontal resistance `R_horiz = R + R_sw / 2` (vertical leg `2R + R_sw`). -/
def m148_r2rSwRth {F : Type u} [OrderedField F] (R R_sw : F) : Nat → F
  | 0 => R + R_sw / 2
  | Nat.succ k => m148_parR (m148_r2rSwRth R R_sw k + (R + R_sw / 2)) (2 * R + R_sw)

/-- Recursive N-stage R-2R ladder output voltage with matched CMOS switch `R_sw`
    and absorbed horizontal resistance `R_horiz = R + R_sw / 2`. -/
def m148_r2rSwVout {F : Type u} [OrderedField F] (R R_sw Vref : F) (bits : Nat → F) : Nat → F
  | 0 => 0
  | Nat.succ k =>
      m148_stageVth
        (m148_r2rSwRth R R_sw k + (R + R_sw / 2))
        (2 * R + R_sw)
        (m148_r2rSwVout R R_sw Vref bits k)
        (bits k * Vref)

/-- Cumulative thermometer unary cell sum `∑_{j < m} w(j)`. -/
def m148_thermSum {F : Type u} [OrderedField F] (w : Nat → F) : Nat → F
  | 0 => 0
  | Nat.succ m => m148_thermSum w m + w m

-- ============================================================================
-- PRIVATE PURE-RW ALGEBRAIC HELPERS (ZERO AXIOMS, ZERO SIMP, ZERO PROPEXT)
-- ============================================================================

private theorem m148_div_self {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) :
    a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m148_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * a = c) : c / b = a :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m148_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m148_div_mul_assoc {F : Type u} [OrderedField F] (a b c : F) :
    (a / b) * c = (a * c) / b := by
  rw [mul_comm (a / b) c, m148_mul_div_assoc, mul_comm c a]

private theorem m148_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m148_cancel_common_left {F : Type u} [OrderedField F]
    {k a b : F} (hk : k ≠ 0) (hb : b ≠ 0) : (k * a) / (k * b) = a / b := by
  apply m148_div_eq_of_mul_eq (mul_ne_zero hk hb)
  calc
    (k * b) * (a / b) = k * (b * (a / b)) := mul_assoc k b (a / b)
    _ = k * a := by rw [mul_div_cancel_left a hb]

private theorem m148_add_div {F : Type u} [OrderedField F] (a b c : F) :
    (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m148_sub_div {F : Type u} [OrderedField F] (a b c : F) :
    (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m148_neg_div {F : Type u} [OrderedField F] (a b : F) :
    (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m148_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m148_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m148_natF (a + b) : F) = m148_natF a + m148_natF b
  | 0 => by
      have h0 : (m148_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m148_natF (a + Nat.succ b) : F) = m148_natF (a + b) + 1 := rfl
      have hsb : (m148_natF (Nat.succ b) : F) = m148_natF b + 1 := rfl
      rw [hs, hsb, m148_natF_add a b, add_assoc]

private theorem m148_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m148_natF (a * b) : F) = m148_natF a * m148_natF b
  | 0 => by
      have h0 : (m148_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m148_natF (a * Nat.succ b) : F) = m148_natF (a * b + a) := rfl
      have hsb : (m148_natF (Nat.succ b) : F) = m148_natF b + 1 := rfl
      rw [hm, m148_natF_add (a * b) a, m148_natF_mul a b, hsb, mul_add, mul_one]

private theorem m148_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m148_natF (Nat.succ k)
  | 0 => by
      have h1 : (m148_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m148_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m148_pow2_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m148_pow2 k
  | 0 => OrderedField.zero_lt_one
  | Nat.succ k => OrderedField.mul_pos two_pos (m148_pow2_pos k)

private theorem m148_pow2_ne_zero {F : Type u} [OrderedField F] (k : Nat) :
    (m148_pow2 k : F) ≠ 0 :=
  ne_of_gt (m148_pow2_pos k)

-- ============================================================================
-- THEOREM 1: EMERGENT LADDER STAGE EQUILIBRIUM FROM RAW NODAL KCL
-- ============================================================================
theorem m148_raw_kcl_ladder_stage_equilibrium
    {F : Type u} [OrderedField F]
    {R_left R_leg V_prev V_bit V_node i_left i_leg I_out : F}
    (hRleft : R_left ≠ 0)
    (hRleg : R_leg ≠ 0)
    (hRsum : R_left + R_leg ≠ 0)
    (hOhmLeft : i_left = (V_node - V_prev) / R_left)
    (hOhmLeg : i_leg = (V_node - V_bit) / R_leg)
    (hKCL : (i_left + i_leg) + I_out = 0) :
    V_node = m148_stageVth R_left R_leg V_prev V_bit -
             m148_parR R_left R_leg * I_out ∧
    (I_out = 0 → V_node = m148_stageVth R_left R_leg V_prev V_bit) := by
  have hProdNe : R_left * R_leg ≠ 0 := mul_ne_zero hRleft hRleg
  have hScale : (R_left * R_leg) * ((i_left + i_leg) + I_out) = 0 := by
    rw [hKCL, mul_zero]
  have hTermL : (R_left * R_leg) * ((V_node - V_prev) / R_left) =
      R_leg * V_node - R_leg * V_prev := by
    calc
      (R_left * R_leg) * ((V_node - V_prev) / R_left)
        = R_leg * (R_left * ((V_node - V_prev) / R_left)) := by
            rw [mul_comm R_left R_leg, mul_assoc]
      _ = R_leg * (V_node - V_prev) := by rw [mul_div_cancel_left _ hRleft]
      _ = R_leg * V_node - R_leg * V_prev := mul_sub R_leg V_node V_prev
  have hTermR : (R_left * R_leg) * ((V_node - V_bit) / R_leg) =
      R_left * V_node - R_left * V_bit := by
    calc
      (R_left * R_leg) * ((V_node - V_bit) / R_leg)
        = R_left * (R_leg * ((V_node - V_bit) / R_leg)) := mul_assoc _ _ _
      _ = R_left * (V_node - V_bit) := by rw [mul_div_cancel_left _ hRleg]
      _ = R_left * V_node - R_left * V_bit := mul_sub R_left V_node V_bit
  rw [hOhmLeft, hOhmLeg, mul_add, mul_add, hTermL, hTermR] at hScale
  rw [sub_add_sub_comm, ← add_mul R_leg R_left V_node, add_comm R_leg R_left] at hScale
  have hLinear :
      (R_left + R_leg) * V_node =
      (R_leg * V_prev + R_left * V_bit) - (R_left * R_leg) * I_out := by
    apply add_right_cancel (c := -((R_leg * V_prev + R_left * V_bit) - (R_left * R_leg) * I_out))
    rw [← sub_eq_add_neg ((R_leg * V_prev + R_left * V_bit) - (R_left * R_leg) * I_out) _,
        sub_self]
    rw [sub_eq_add_neg (R_leg * V_prev + R_left * V_bit) ((R_left * R_leg) * I_out),
        neg_add, neg_neg,
        ← add_assoc ((R_left + R_leg) * V_node) (-(R_leg * V_prev + R_left * V_bit)) _,
        ← sub_eq_add_neg]
    exact hScale
  have hVnode :
      V_node = m148_stageVth R_left R_leg V_prev V_bit -
               m148_parR R_left R_leg * I_out := by
    dsimp only [m148_stageVth, m148_parR]
    rw [m148_div_mul_assoc, ← m148_sub_div]
    exact (eq_div_iff_mul_eq hRsum).mpr hLinear
  refine ⟨hVnode, ?_⟩
  intro hI0
  rw [hVnode, hI0, mul_zero, sub_zero]

-- ============================================================================
-- THEOREM 2: SELF-REPLICATING (R + R) || 2R = R & HALF-SUM STAGE INVARIANCE
-- ============================================================================
theorem m148_parallel_two_r_self_replication_step
    {F : Type u} [OrderedField F]
    {R V_prev V_bit V_node i_left i_leg I_out : F}
    (hR : R ≠ 0) :
    m148_parR (R + R) (2 * R) = R ∧
    m148_stageVth (R + R) (2 * R) V_prev V_bit = (V_prev + V_bit) / 2 ∧
    (i_left = (V_node - V_prev) / (R + R) →
     i_leg = (V_node - V_bit) / (2 * R) →
     (i_left + i_leg) + I_out = 0 →
     V_node = (V_prev + V_bit) / 2 - R * I_out) := by
  have h2R_ne : (2 : F) * R ≠ 0 := mul_ne_zero two_ne_zero hR
  have hRR : R + R = 2 * R := (m148_two_mul R).symm
  have hDen4R : (2 : F) * R + 2 * R = (2 * R) * 2 := by
    have hTwo2 : (2 : F) * R + 2 * R = 2 * (2 * R) := (m148_two_mul (2 * R)).symm
    rw [hTwo2, mul_comm 2 (2 * R)]
  have hDenNe : (R + R) + 2 * R ≠ 0 := by
    rw [hRR, hDen4R]
    exact mul_ne_zero h2R_ne two_ne_zero
  have hPar : m148_parR (R + R) (2 * R) = R := by
    dsimp only [m148_parR]
    rw [hRR, hDen4R]
    have hNum : (2 * R) * (2 * R) = (2 * R) * (R * 2) := by
      rw [mul_comm 2 R]
    rw [hNum, m148_cancel_common_left h2R_ne two_ne_zero, mul_div_cancel_right R two_ne_zero]
  have hVth : m148_stageVth (R + R) (2 * R) V_prev V_bit = (V_prev + V_bit) / 2 := by
    dsimp only [m148_stageVth]
    rw [hRR, hDen4R, ← mul_add (2 * R) V_prev V_bit]
    exact m148_cancel_common_left h2R_ne two_ne_zero
  refine ⟨hPar, hVth, ?_⟩
  intro hL hG hK
  have hRR_ne : R + R ≠ 0 := by
    rw [hRR]
    exact h2R_ne
  have hEq := (m148_raw_kcl_ladder_stage_equilibrium hRR_ne h2R_ne hDenNe hL hG hK).1
  rw [hPar, hVth] at hEq
  exact hEq

-- ============================================================================
-- THEOREM 3: N-BIT R-2R EXACT OUTPUT IMPEDANCE & BINARY SUPERPOSITION INDUCTION
-- ============================================================================
theorem m148_n_bit_r2r_exact_output_impedance_and_binary_superposition
    {F : Type u} [OrderedField F]
    {R : F} (Vref : F) (bits a b : Nat → F)
    (hR : R ≠ 0) :
    ∀ (N : Nat),
      m148_r2rRth R N = R ∧
      m148_r2rVout R Vref bits N = Vref * (m148_binWeightSum bits N / m148_pow2 N) ∧
      m148_r2rVout R Vref (fun k => a k + b k) N =
        m148_r2rVout R Vref a N + m148_r2rVout R Vref b N := by
  have hStep := fun (Vp Vb : F) =>
    m148_parallel_two_r_self_replication_step
      (V_prev := Vp) (V_bit := Vb) (V_node := 0) (i_left := 0) (i_leg := 0) (I_out := 0) hR
  have hMain : ∀ (g : Nat → F) (N : Nat),
      m148_r2rRth R N = R ∧
      m148_r2rVout R Vref g N = Vref * (m148_binWeightSum g N / m148_pow2 N) := by
    intro g N
    induction N with
    | zero =>
        refine ⟨rfl, ?_⟩
        dsimp only [m148_r2rVout, m148_binWeightSum, m148_pow2]
        rw [div_eq_mul_inv 0 1, zero_mul, mul_zero]
    | succ k ih =>
        have hRth_next : m148_r2rRth R (Nat.succ k) = R := by
          dsimp only [m148_r2rRth]
          rw [ih.1]
          exact (hStep 0 0).1
        have hV_next :
            m148_r2rVout R Vref g (Nat.succ k) =
            Vref * (m148_binWeightSum g (Nat.succ k) / m148_pow2 (Nat.succ k)) := by
          dsimp only [m148_r2rVout]
          rw [ih.1, (hStep (m148_r2rVout R Vref g k) (g k * Vref)).2.1, ih.2]
          dsimp only [m148_binWeightSum, m148_pow2]
          have hPk_ne : (m148_pow2 k : F) ≠ 0 := m148_pow2_ne_zero k
          have h2Pk_ne : (2 : F) * m148_pow2 k ≠ 0 := mul_ne_zero two_ne_zero hPk_ne
          have hBitRewrite :
              g k * Vref = Vref * ((g k * m148_pow2 k) / m148_pow2 k) := by
            rw [mul_div_cancel_right (g k) hPk_ne, mul_comm Vref (g k)]
          rw [hBitRewrite, ← mul_add Vref _ _, ← m148_add_div]
          rw [m148_mul_div_assoc Vref _ (m148_pow2 k)]
          apply m148_div_eq_of_mul_eq two_ne_zero
          rw [m148_mul_div_assoc Vref _ (2 * m148_pow2 k)]
          apply Eq.symm
          apply m148_div_eq_of_mul_eq hPk_ne
          calc
            m148_pow2 k * (2 * ((Vref * (m148_binWeightSum g k + g k * m148_pow2 k)) /
              (2 * m148_pow2 k)))
              = (2 * m148_pow2 k) * ((Vref * (m148_binWeightSum g k + g k * m148_pow2 k)) /
                  (2 * m148_pow2 k)) := by
                  rw [← mul_assoc (m148_pow2 k) 2 _, mul_comm (m148_pow2 k) 2]
            _ = Vref * (m148_binWeightSum g k + g k * m148_pow2 k) :=
                  mul_div_cancel_left _ h2Pk_ne
        exact ⟨hRth_next, hV_next⟩
  have hSumAdd : ∀ (N : Nat),
      m148_binWeightSum (fun k => a k + b k) N =
      m148_binWeightSum a N + m148_binWeightSum b N := by
    intro N
    induction N with
    | zero =>
        dsimp only [m148_binWeightSum]
        exact (add_zero 0).symm
    | succ k ih =>
        dsimp only [m148_binWeightSum]
        rw [ih, add_mul, add_add_add_comm]
  intro N
  have hB := hMain bits N
  have hAB := (hMain (fun k => a k + b k) N).2
  have hA := (hMain a N).2
  have hBn := (hMain b N).2
  have hLin :
      m148_r2rVout R Vref (fun k => a k + b k) N =
      m148_r2rVout R Vref a N + m148_r2rVout R Vref b N := by
    rw [hAB, hA, hBn, hSumAdd N, m148_add_div, mul_add]
  exact ⟨hB.1, hB.2, hLin⟩

-- ============================================================================
-- THEOREM 4: EXPLICIT 3-BIT R-2R BINARY WEIGHTS (1/2, 1/4, 1/8)
-- ============================================================================
theorem m148_three_bit_explicit_binary_weights
    {F : Type u} [OrderedField F]
    {R : F} (Vref : F) (bits : Nat → F)
    (hR : R ≠ 0) :
    m148_r2rRth R 3 = R ∧
    m148_r2rVout R Vref bits 3 =
      Vref * (((bits 0 + 2 * bits 1) + (m148_natF 4) * bits 2) / m148_natF 8) := by
  have hGen := m148_n_bit_r2r_exact_output_impedance_and_binary_superposition
    Vref bits bits bits hR 3
  refine ⟨hGen.1, ?_⟩
  rw [hGen.2.1]
  have h1 : (m148_natF 1 : F) = 1 := zero_add 1
  have h2 : (m148_natF 2 : F) = 2 := by
    have hr : (m148_natF 2 : F) = m148_natF 1 + 1 := rfl
    rw [hr, h1]
    rfl
  have h4 : (m148_pow2 2 : F) = m148_natF 4 := by
    dsimp only [m148_pow2]
    rw [mul_one, ← h2, ← m148_natF_mul 2 2]
  have h8 : (m148_pow2 3 : F) = m148_natF 8 := by
    have hp3 : (m148_pow2 3 : F) = 2 * m148_pow2 2 := rfl
    rw [hp3, h4, ← h2, ← m148_natF_mul 2 4]
  have hSum :
      m148_binWeightSum bits 3 = (bits 0 + 2 * bits 1) + (m148_natF 4) * bits 2 := by
    have hs3 : m148_binWeightSum bits 3 =
        ((0 + bits 0 * m148_pow2 0) + bits 1 * m148_pow2 1) + bits 2 * m148_pow2 2 := rfl
    have hp0 : (m148_pow2 0 : F) = 1 := rfl
    have hp1 : (m148_pow2 1 : F) = 2 := mul_one 2
    rw [hs3, hp0, hp1, h4, zero_add, mul_one,
        mul_comm (bits 1) 2, mul_comm (bits 2) (m148_natF 4)]
  rw [hSum, h8]

-- ============================================================================
-- THEOREM 5: BINARY-WEIGHTED EXPONENTIAL RESISTOR SPREAD VS R-2R CONSTANT TWO
-- ============================================================================
theorem m148_binary_weighted_exponential_spread_vs_r2r_constant_two
    {F : Type u} [OrderedField F]
    {R : F} (hR_pos : (0 : F) < R) :
    (2 * R) / R = 2 ∧
    (∀ k : Nat, (2 : F) < m148_pow2 (k + 2)) ∧
    (∀ M : Nat, (m148_natF M : F) < m148_pow2 M) := by
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hConst2 : (2 * R) / R = 2 := mul_div_cancel_right 2 hR_ne
  have hGt2 : ∀ k : Nat, (2 : F) < m148_pow2 (k + 2) := by
    intro k
    induction k with
    | zero =>
        have hp2 : (m148_pow2 2 : F) = 2 + 2 := by
          dsimp only [m148_pow2]
          rw [mul_one, m148_two_mul]
        rw [hp2]
        apply lt_of_sub_pos
        rw [add_sub_cancel]
        exact two_pos
    | succ m ih =>
        have hNext : (m148_pow2 (Nat.succ m + 2) : F) =
            (m148_pow2 (m + 2) : F) + m148_pow2 (m + 2) :=
          m148_two_mul (m148_pow2 (m + 2) : F)
        rw [hNext]
        have hStep : (m148_pow2 (m + 2) : F) < (m148_pow2 (m + 2) : F) + m148_pow2 (m + 2) := by
          apply lt_of_sub_pos
          rw [add_sub_cancel]
          exact m148_pow2_pos (m + 2)
        exact OrderedField.lt_trans ih hStep
  have hExp : ∀ M : Nat, (m148_natF M : F) < m148_pow2 M := by
    intro M
    induction M with
    | zero =>
        dsimp only [m148_natF, m148_pow2]
        exact OrderedField.zero_lt_one
    | succ m ih =>
        have hNatS : (m148_natF (Nat.succ m) : F) = (m148_natF m : F) + 1 := rfl
        have hPowS : (m148_pow2 (Nat.succ m) : F) = (m148_pow2 m : F) + m148_pow2 m :=
          m148_two_mul (m148_pow2 m : F)
        rw [hNatS, hPowS]
        have h1_le_pow : ∀ j : Nat, (1 : F) ≤ m148_pow2 j := by
          intro j
          induction j with
          | zero => exact le_refl 1
          | succ r ihr =>
              have hPr : (m148_pow2 (Nat.succ r) : F) = (m148_pow2 r : F) + m148_pow2 r :=
                m148_two_mul (m148_pow2 r : F)
              rw [hPr]
              have hGrow : (m148_pow2 r : F) < (m148_pow2 r : F) + m148_pow2 r := by
                apply lt_of_sub_pos
                rw [add_sub_cancel]
                exact m148_pow2_pos r
              exact hyst_le_trans ihr (le_of_lt hGrow)
        have hA : (m148_natF m : F) + 1 < (m148_pow2 m : F) + 1 := by
          apply lt_of_sub_pos
          have hSub : ((m148_pow2 m : F) + 1) - ((m148_natF m : F) + 1) =
              (m148_pow2 m : F) - m148_natF m := by
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
          rw [hSub]
          exact sub_pos_of_lt ih
        cases (le_iff_lt_or_eq (1 : F) (m148_pow2 m : F)).mp (h1_le_pow m) with
        | inr hEq1 =>
            have hA' := hA
            rw [← hEq1] at hA' ⊢
            exact hA'
        | inl hLt1 =>
            have hB : (m148_pow2 m : F) + 1 < (m148_pow2 m : F) + m148_pow2 m := by
              apply lt_of_sub_pos
              have hSub2 : ((m148_pow2 m : F) + m148_pow2 m) - ((m148_pow2 m : F) + 1) =
                  (m148_pow2 m : F) - 1 := by
                rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
              rw [hSub2]
              exact sub_pos_of_lt hLt1
            exact OrderedField.lt_trans hA hB
  exact ⟨hConst2, hGt2, hExp⟩

-- ============================================================================
-- THEOREM 6: ASYMMETRIC PMOS/NMOS SWITCH RESISTANCE CODE-DEPENDENT CORRUPTION
-- ============================================================================
theorem m148_asymmetric_pmos_nmos_switch_resistance_code_dependent_corruption
    {F : Type u} [OrderedField F]
    {R R_left RonH RonL Vref : F}
    (hR_pos : (0 : F) < R)
    (hRleft_pos : (0 : F) < R_left)
    (hRonH_nn : (0 : F) ≤ RonH)
    (hRonL_nn : (0 : F) ≤ RonL) :
    let RlegH := 2 * R + RonH
    let RlegL := 2 * R + RonL
    let Rth1 := m148_parR R_left RlegH
    let Rth0 := m148_parR R_left RlegL
    -- (1) Exact stage output impedance mismatch formula & non-zero code dependence iff RonH != RonL
    Rth1 - Rth0 =
      (sq R_left * (RonH - RonL)) / ((R_left + RlegH) * (R_left + RlegL)) ∧
    (RonH ≠ RonL → Rth1 ≠ Rth0) ∧
    -- (2) Under RonL < RonH and Vref > 0, 2-stage open-circuit binary superposition fails strictly!
    (RonL < RonH → (0 : F) < Vref →
      let V00 : F := 0
      let V01 : F := m148_stageVth (Rth0 + R) RlegH 0 Vref
      let Vth1_lsb : F := m148_stageVth R_left RlegH 0 Vref
      let V10 : F := m148_stageVth (Rth1 + R) RlegL Vth1_lsb 0
      let V11 : F := m148_stageVth (Rth1 + R) RlegH Vth1_lsb Vref
      V10 + V01 < V11 + V00) := by
  let RlegH : F := 2 * R + RonH
  let RlegL : F := 2 * R + RonL
  have h2R_pos : (0 : F) < 2 * R := OrderedField.mul_pos two_pos hR_pos
  have hLegH_pos : (0 : F) < RlegH := add_pos_of_pos_of_nonneg h2R_pos hRonH_nn
  have hLegL_pos : (0 : F) < RlegL := add_pos_of_pos_of_nonneg h2R_pos hRonL_nn
  have hDenH_pos : (0 : F) < R_left + RlegH := add_pos hRleft_pos hLegH_pos
  have hDenL_pos : (0 : F) < R_left + RlegL := add_pos hRleft_pos hLegL_pos
  have hDenH_ne : R_left + RlegH ≠ 0 := ne_of_gt hDenH_pos
  have hDenL_ne : R_left + RlegL ≠ 0 := ne_of_gt hDenL_pos
  have hProdDen_pos : (0 : F) < (R_left + RlegH) * (R_left + RlegL) :=
    OrderedField.mul_pos hDenH_pos hDenL_pos
  have hProdDen_ne : (R_left + RlegH) * (R_left + RlegL) ≠ 0 := ne_of_gt hProdDen_pos
  have hDiffId :
      m148_parR R_left RlegH - m148_parR R_left RlegL =
      (sq R_left * (RonH - RonL)) / ((R_left + RlegH) * (R_left + RlegL)) := by
    dsimp only [m148_parR]
    apply (eq_div_iff_mul_eq hProdDen_ne).mpr
    rw [mul_sub]
    have hT1 :
        ((R_left + RlegH) * (R_left + RlegL)) * ((R_left * RlegH) / (R_left + RlegH)) =
        (R_left * RlegH) * (R_left + RlegL) := by
      rw [mul_comm (R_left + RlegH) (R_left + RlegL), mul_assoc,
          mul_div_cancel_left _ hDenH_ne, mul_comm]
    have hT2 :
        ((R_left + RlegH) * (R_left + RlegL)) * ((R_left * RlegL) / (R_left + RlegL)) =
        (R_left * RlegL) * (R_left + RlegH) := by
      rw [mul_assoc, mul_div_cancel_left _ hDenL_ne, mul_comm]
    rw [hT1, hT2]
    have hCancelCross :
        (R_left * RlegH) * (R_left + RlegL) - (R_left * RlegL) * (R_left + RlegH) =
        sq R_left * (RlegH - RlegL) := by
      rw [mul_add (R_left * RlegH) R_left RlegL, mul_add (R_left * RlegL) R_left RlegH]
      have c1 : (R_left * RlegH) * R_left = sq R_left * RlegH := by
        dsimp only [sq]
        rw [mul_assoc, mul_comm RlegH R_left, ← mul_assoc]
      have c2 : (R_left * RlegL) * R_left = sq R_left * RlegL := by
        dsimp only [sq]
        rw [mul_assoc, mul_comm RlegL R_left, ← mul_assoc]
      have c3 : (R_left * RlegL) * RlegH = (R_left * RlegH) * RlegL := by
        rw [mul_assoc, mul_comm RlegL RlegH, ← mul_assoc]
      rw [c1, c2, c3]
      rw [sub_eq_add_neg, neg_add,
          add_add_add_comm (sq R_left * RlegH) ((R_left * RlegH) * RlegL) _ _,
          add_neg_cancel, add_zero, ← sub_eq_add_neg, ← mul_sub]
    rw [hCancelCross]
    have hLegSub : RlegH - RlegL = RonH - RonL := by
      dsimp only [RlegH, RlegL]
      rw [sub_eq_add_neg, neg_add, add_add_add_comm (2 * R) RonH (-(2 * R)) (-RonL),
          add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hLegSub]
  have hNe : RonH ≠ RonL → m148_parR R_left RlegH ≠ m148_parR R_left RlegL := by
    intro hRonNe hEq
    have hZero : m148_parR R_left RlegH - m148_parR R_left RlegL = 0 := by
      rw [hEq, sub_self]
    rw [hDiffId] at hZero
    have hNum0 : (sq R_left * (RonH - RonL)) = 0 := by
      calc
        sq R_left * (RonH - RonL)
          = ((sq R_left * (RonH - RonL)) / ((R_left + RlegH) * (R_left + RlegL))) *
              ((R_left + RlegH) * (R_left + RlegL)) :=
            (div_mul_cancel _ hProdDen_ne).symm
        _ = 0 := by rw [hZero, zero_mul]
    have hSqPos : (0 : F) < sq R_left := sq_pos_of_ne_zero (ne_of_gt hRleft_pos)
    have hDiffNe : RonH - RonL ≠ 0 := fun h0 => hRonNe (sub_eq_zero_iff.mp h0)
    exact mul_ne_zero (ne_of_gt hSqPos) hDiffNe hNum0
  refine ⟨hDiffId, hNe, ?_⟩
  intro hLtRon hVref_pos
  let Rth1 : F := m148_parR R_left RlegH
  let Rth0 : F := m148_parR R_left RlegL
  let A1 : F := Rth1 + R
  let A0 : F := Rth0 + R
  have hRonDiff_pos : (0 : F) < RonH - RonL := sub_pos_of_lt hLtRon
  have hRth_diff_pos : (0 : F) < Rth1 - Rth0 := by
    dsimp only [Rth1, Rth0]
    rw [hDiffId]
    exact div_pos
      (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hRleft_pos)) hRonDiff_pos)
      hProdDen_pos
  have hRth0_pos : (0 : F) < Rth0 :=
    div_pos (OrderedField.mul_pos hRleft_pos hLegL_pos) hDenL_pos
  have hRth1_pos : (0 : F) < Rth1 :=
    div_pos (OrderedField.mul_pos hRleft_pos hLegH_pos) hDenH_pos
  have hA0_pos : (0 : F) < A0 := add_pos hRth0_pos hR_pos
  have hA1_pos : (0 : F) < A1 := add_pos hRth1_pos hR_pos
  have hA1_gt_A0 : A0 < A1 := by
    apply lt_of_sub_pos
    dsimp only [A1, A0]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
    exact hRth_diff_pos
  -- Helper: x / (x + C) is strictly increasing in x when C > 0 and x + C > 0!
  have hFracMono : ∀ {x y C : F},
      (0 : F) < C → (0 : F) < x + C → (0 : F) < y + C → x < y →
      x / (x + C) < y / (y + C) := by
    intro x y C hC hxC hyC hxy
    apply lt_of_sub_pos
    have hxC_ne : x + C ≠ 0 := ne_of_gt hxC
    have hyC_ne : y + C ≠ 0 := ne_of_gt hyC
    have hDiffFrac : y / (y + C) - x / (x + C) =
        (C * (y - x)) / ((y + C) * (x + C)) := by
      apply (eq_div_iff_mul_eq (mul_ne_zero hyC_ne hxC_ne)).mpr
      rw [mul_sub]
      have t1 : ((y + C) * (x + C)) * (y / (y + C)) = y * (x + C) := by
        rw [mul_comm (y + C) (x + C), mul_assoc, mul_div_cancel_left y hyC_ne, mul_comm]
      have t2 : ((y + C) * (x + C)) * (x / (x + C)) = x * (y + C) := by
        rw [mul_assoc, mul_div_cancel_left x hxC_ne, mul_comm]
      rw [t1, t2, mul_add, mul_add, mul_comm x y]
      rw [sub_eq_add_neg, neg_add,
          add_add_add_comm (y * x) (y * C) (-(y * x)) (-(x * C)),
          add_neg_cancel, zero_add, ← sub_eq_add_neg,
          mul_comm y C, mul_comm x C, ← mul_sub]
    rw [hDiffFrac]
    exact div_pos (OrderedField.mul_pos hC (sub_pos_of_lt hxy)) (OrderedField.mul_pos hyC hxC)
  let Vth1_lsb : F := m148_stageVth R_left RlegH 0 Vref
  have hVlsb_pos : (0 : F) < Vth1_lsb := by
    dsimp only [Vth1_lsb, m148_stageVth]
    rw [mul_zero, zero_add]
    exact div_pos (OrderedField.mul_pos hRleft_pos hVref_pos) hDenH_pos
  -- V11 = (RlegH * Vth1_lsb + A1 * Vref) / (A1 + RlegH)
  --     = (RlegH / (RlegH + A1)) * Vth1_lsb + (A1 / (A1 + RlegH)) * Vref
  -- V10 = (RlegL / (RlegL + A1)) * Vth1_lsb
  -- V01 = (A0 / (A0 + RlegH)) * Vref, V00 = 0
  have hV01_eq : m148_stageVth A0 RlegH 0 Vref = (A0 / (A0 + RlegH)) * Vref := by
    dsimp only [m148_stageVth]
    rw [mul_zero, zero_add, m148_div_mul_assoc]
  have hV10_eq : m148_stageVth A1 RlegL Vth1_lsb 0 = (RlegL / (RlegL + A1)) * Vth1_lsb := by
    dsimp only [m148_stageVth]
    rw [mul_zero, add_zero, add_comm A1 RlegL, m148_div_mul_assoc]
  have hV11_eq : m148_stageVth A1 RlegH Vth1_lsb Vref =
      (RlegH / (RlegH + A1)) * Vth1_lsb + (A1 / (A1 + RlegH)) * Vref := by
    dsimp only [m148_stageVth]
    rw [m148_add_div, m148_div_mul_assoc, m148_div_mul_assoc]
    rw [add_comm RlegH A1]
  dsimp only
  change m148_stageVth A1 RlegL Vth1_lsb 0 + m148_stageVth A0 RlegH 0 Vref <
         m148_stageVth A1 RlegH Vth1_lsb Vref + 0
  rw [add_zero, hV01_eq, hV10_eq, hV11_eq]
  have hLegL_lt_H : RlegL < RlegH := by
    apply lt_of_sub_pos
    have hSub : RlegH - RlegL = RonH - RonL := by
      dsimp only [RlegH, RlegL]
      rw [sub_eq_add_neg, neg_add, add_add_add_comm (2 * R) RonH (-(2 * R)) (-RonL),
          add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hSub]
    exact hRonDiff_pos
  have hPart1Lt : (RlegL / (RlegL + A1)) * Vth1_lsb < (RlegH / (RlegH + A1)) * Vth1_lsb :=
    mul_lt_mul_of_pos_right
      (hFracMono hA1_pos (add_pos hLegL_pos hA1_pos) (add_pos hLegH_pos hA1_pos) hLegL_lt_H)
      hVlsb_pos
  have hPart2Lt : (A0 / (A0 + RlegH)) * Vref < (A1 / (A1 + RlegH)) * Vref :=
    mul_lt_mul_of_pos_right
      (hFracMono hLegH_pos (add_pos hA0_pos hLegH_pos) (add_pos hA1_pos hLegH_pos) hA1_gt_A0)
      hVref_pos
  apply lt_of_sub_pos
  rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
  exact add_pos (sub_pos_of_lt hPart1Lt) (sub_pos_of_lt hPart2Lt)

-- ============================================================================
-- THEOREM 7: MATCHED CMOS SWITCH ABSORPTION EXACT INVARIANCE (R_horiz = R + R_sw/2)
-- ============================================================================
theorem m148_matched_cmos_switch_absorption_exact_invariance
    {F : Type u} [OrderedField F]
    {R R_sw : F} (Vref : F) (bits : Nat → F)
    (hR_pos : (0 : F) < R)
    (hRsw_nn : (0 : F) ≤ R_sw) :
    ∀ (N : Nat),
      m148_r2rSwRth R R_sw N = R + R_sw / 2 ∧
      m148_r2rSwVout R R_sw Vref bits N = Vref * (m148_binWeightSum bits N / m148_pow2 N) ∧
      m148_r2rSwVout R R_sw Vref bits N = m148_r2rVout R Vref bits N := by
  let Reff : F := R + R_sw / 2
  have hHalf_nn : (0 : F) ≤ R_sw / 2 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg hRsw_nn (le_of_lt (inv_pos two_pos))
  have hReff_pos : (0 : F) < Reff := add_pos_of_pos_of_nonneg hR_pos hHalf_nn
  have hReff_ne : Reff ≠ 0 := ne_of_gt hReff_pos
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hLegEq : (2 : F) * R + R_sw = 2 * Reff := by
    dsimp only [Reff]
    rw [mul_add, mul_div_cancel_left R_sw two_ne_zero]
  have hIso : ∀ (N : Nat),
      m148_r2rSwRth R R_sw N = m148_r2rRth Reff N ∧
      m148_r2rSwVout R R_sw Vref bits N = m148_r2rVout Reff Vref bits N := by
    intro N
    induction N with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
        refine ⟨?_, ?_⟩
        · dsimp only [m148_r2rSwRth, m148_r2rRth]
          rw [ih.1, hLegEq]
        · dsimp only [m148_r2rSwVout, m148_r2rVout]
          rw [ih.1, ih.2, hLegEq]
  intro N
  have hEqN := hIso N
  have hEffGen := m148_n_bit_r2r_exact_output_impedance_and_binary_superposition
    Vref bits bits bits hReff_ne N
  have hIdealGen := m148_n_bit_r2r_exact_output_impedance_and_binary_superposition
    Vref bits bits bits hR_ne N
  have hRthEq : m148_r2rSwRth R R_sw N = R + R_sw / 2 := by
    rw [hEqN.1, hEffGen.1]
  have hVoutFormula :
      m148_r2rSwVout R R_sw Vref bits N = Vref * (m148_binWeightSum bits N / m148_pow2 N) := by
    rw [hEqN.2, hEffGen.2.1]
  have hVoutIdeal :
      m148_r2rSwVout R R_sw Vref bits N = m148_r2rVout R Vref bits N := by
    rw [hVoutFormula, hIdealGen.2.1]
  exact ⟨hRthEq, hVoutFormula, hVoutIdeal⟩

-- ============================================================================
-- THEOREM 8: EXTERNAL RESISTIVE LOAD ATTENUATION CODE-INVARIANCE VS CORRUPTION
-- ============================================================================
theorem m148_loaded_r2r_attenuation_factor_code_invariance
    {F : Type u} [OrderedField F]
    {R R_sw R_load Rth1 Rth0 : F}
    (Vref : F) (bits : Nat → F) (N : Nat)
    (hR_pos : (0 : F) < R)
    (hRsw_nn : (0 : F) ≤ R_sw)
    (hRload_pos : (0 : F) < R_load)
    (hRth1_pos : (0 : F) < Rth1)
    (hRth0_pos : (0 : F) < Rth0) :
    let Reff := R + R_sw / 2
    -- (1) Under matched CMOS switch absorption, loaded output V_load across R_load
    --     scales by a SINGLE code-independent gain factor R_load / (R_load + Reff)!
    (∀ (V_load I_load : F),
      V_load = m148_r2rSwVout R R_sw Vref bits N - m148_r2rSwRth R R_sw N * I_load →
      V_load = R_load * I_load →
      V_load = (R_load / (R_load + Reff)) * (Vref * (m148_binWeightSum bits N / m148_pow2 N))) ∧
    -- (2) Conversely, whenever Rth1 != Rth0, the loaded gain factor varies across codes!
    (Rth1 ≠ Rth0 → R_load / (R_load + Rth1) ≠ R_load / (R_load + Rth0)) := by
  let Reff : F := R + R_sw / 2
  have hHalf_nn : (0 : F) ≤ R_sw / 2 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg hRsw_nn (le_of_lt (inv_pos two_pos))
  have hReff_pos : (0 : F) < Reff := add_pos_of_pos_of_nonneg hR_pos hHalf_nn
  have hSumEff_ne : R_load + Reff ≠ 0 := ne_of_gt (add_pos hRload_pos hReff_pos)
  have hRload_ne : R_load ≠ 0 := ne_of_gt hRload_pos
  refine ⟨?_, ?_⟩
  · intro V_load I_load hThev hLoad
    have hSw := m148_matched_cmos_switch_absorption_exact_invariance Vref bits hR_pos hRsw_nn N
    rw [hSw.1, hSw.2.1] at hThev
    have hI : I_load = V_load / R_load := (eq_div_iff_mul_eq hRload_ne).mpr hLoad.symm
    rw [hI] at hThev
    have hSolve : (R_load + Reff) * V_load =
        R_load * (Vref * (m148_binWeightSum bits N / m148_pow2 N)) := by
      calc
        (R_load + Reff) * V_load
          = R_load * V_load + R_load * (Reff * (V_load / R_load)) := by
              rw [add_mul]
              have hMid : Reff * V_load = R_load * (Reff * (V_load / R_load)) := by
                rw [← mul_assoc R_load Reff _, mul_comm R_load Reff,
                    mul_assoc Reff R_load _, mul_div_cancel_left V_load hRload_ne]
              rw [hMid]
        _ = R_load * (V_load + Reff * (V_load / R_load)) := (mul_add _ _ _).symm
        _ = R_load * (Vref * (m148_binWeightSum bits N / m148_pow2 N)) := by
              have hSumV : V_load + Reff * (V_load / R_load) =
                  Vref * (m148_binWeightSum bits N / m148_pow2 N) := by
                calc
                  V_load + Reff * (V_load / R_load)
                    = ((Vref * (m148_binWeightSum bits N / m148_pow2 N)) -
                        Reff * (V_load / R_load)) + Reff * (V_load / R_load) := by
                        rw [← hThev]
                  _ = Vref * (m148_binWeightSum bits N / m148_pow2 N) := sub_add_cancel _ _
              rw [hSumV]
    rw [m148_div_mul_assoc]
    exact (eq_div_iff_mul_eq hSumEff_ne).mpr hSolve
  · intro hNe hEqGain
    have hS1_ne : R_load + Rth1 ≠ 0 := ne_of_gt (add_pos hRload_pos hRth1_pos)
    have hS0_ne : R_load + Rth0 ≠ 0 := ne_of_gt (add_pos hRload_pos hRth0_pos)
    have hCross : R_load * (R_load + Rth0) = R_load * (R_load + Rth1) := by
      calc
        R_load * (R_load + Rth0)
          = ((R_load / (R_load + Rth1)) * (R_load + Rth1)) * (R_load + Rth0) := by
              rw [div_mul_cancel R_load hS1_ne]
        _ = ((R_load / (R_load + Rth0)) * (R_load + Rth0)) * (R_load + Rth1) := by
              rw [hEqGain, mul_assoc, mul_comm (R_load + Rth1) (R_load + Rth0), ← mul_assoc]
        _ = R_load * (R_load + Rth1) := by rw [div_mul_cancel R_load hS0_ne]
    have hSumEq : R_load + Rth0 = R_load + Rth1 :=
      eq_of_mul_right_cancel hRload_ne
        (by rw [mul_comm (R_load + Rth0) R_load, hCross, mul_comm R_load (R_load + Rth1)])
    exact hNe (add_left_cancel hSumEq).symm

-- ============================================================================
-- THEOREM 9: MAJOR-CARRY MIDSCALE WORST-CASE DNL & MONOTONICITY THRESHOLD IFF
-- ============================================================================
theorem m148_major_carry_midscale_worst_case_dnl_and_monotonicity_iff
    {F : Type u} [OrderedField F]
    {L dLSB eps : F}
    (hL_pos : (0 : F) < L)
    (hdLSB_pos : (0 : F) < dLSB) :
    let V_pre  := (L - 1) * dLSB
    let V_post := (L * (1 + eps)) * dLSB
    let DNL_mid := (V_post - V_pre) / dLSB - 1
    V_post - V_pre = (1 + L * eps) * dLSB ∧
    DNL_mid = L * eps ∧
    (V_pre < V_post ↔ -(1 / L) < eps) := by
  let V_pre : F := (L - 1) * dLSB
  let V_post : F := (L * (1 + eps)) * dLSB
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hd_ne : dLSB ≠ 0 := ne_of_gt hdLSB_pos
  have hStep : V_post - V_pre = (1 + L * eps) * dLSB := by
    dsimp only [V_post, V_pre]
    rw [← sub_mul]
    have hInner : L * (1 + eps) - (L - 1) = 1 + L * eps := by
      rw [mul_add, mul_one, sub_eq_add_neg (L + L * eps) (L - 1),
          neg_sub, sub_eq_add_neg (1 : F) L,
          add_comm (L + L * eps) (1 + -L),
          add_assoc 1 (-L) (L + L * eps),
          ← add_assoc (-L) L (L * eps),
          neg_add_cancel, zero_add]
    rw [hInner]
  have hDNL : (V_post - V_pre) / dLSB - 1 = L * eps := by
    rw [hStep, mul_div_cancel_right (1 + L * eps) hd_ne,
        add_comm 1 (L * eps), add_sub_cancel]
  have hMonoIff : V_pre < V_post ↔ -(1 / L) < eps := by
    constructor
    · intro hLt
      have hDiffPos : (0 : F) < (1 + L * eps) * dLSB := by
        rw [← hStep]
        exact sub_pos_of_lt hLt
      have h1p_pos : (0 : F) < (1 + L * eps) * (dLSB * inv dLSB) := by
        rw [← mul_assoc]
        exact OrderedField.mul_pos hDiffPos (inv_pos hdLSB_pos)
      rw [mul_inv_cancel hd_ne, mul_one] at h1p_pos
      have hDivL : (0 : F) < (1 + L * eps) / L := div_pos h1p_pos hL_pos
      have hSplit : (1 + L * eps) / L = eps - (-(1 / L)) := by
        rw [m148_add_div, mul_comm L eps, mul_div_cancel_right eps hL_ne,
            add_comm (1 / L) eps, sub_eq_add_neg, neg_neg]
      rw [hSplit] at hDivL
      exact lt_of_sub_pos hDivL
    · intro hEpsGt
      apply lt_of_sub_pos
      rw [hStep]
      have hSubPos : (0 : F) < eps - (-(1 / L)) := sub_pos_of_lt hEpsGt
      rw [sub_eq_add_neg, neg_neg] at hSubPos
      have hMulL : (0 : F) < L * (eps + 1 / L) := OrderedField.mul_pos hL_pos hSubPos
      rw [mul_add, mul_div_cancel_left 1 hL_ne, add_comm (L * eps) 1] at hMulL
      exact OrderedField.mul_pos hMulL hdLSB_pos
  exact ⟨hStep, hDNL, hMonoIff⟩

-- ============================================================================
-- THEOREM 10: MICROSCOPIC R-2R MSB LEG TOLERANCE EXACT MONOTONICITY THRESHOLD
-- ============================================================================
theorem m148_r2r_msb_resistor_mismatch_exact_monotonicity_threshold
    {F : Type u} [OrderedField F]
    {R L eta Vref : F}
    (hR_pos : (0 : F) < R)
    (hL_gt1 : (1 : F) < L)
    (h2pEta_pos : (0 : F) < 2 + eta)
    (hVref_pos : (0 : F) < Vref) :
    let R_left := R + R
    let R_msb  := (2 * R) * (1 + eta)
    let V_prev_pre := ((L - 1) / L) * Vref
    let V_pre  := m148_stageVth R_left R_msb V_prev_pre 0
    let V_post := m148_stageVth R_left R_msb 0 Vref
    V_post - V_pre = ((1 - (L - 1) * eta) / ((2 + eta) * L)) * Vref ∧
    (V_pre < V_post ↔ eta < 1 / (L - 1)) := by
  let R_left : F := R + R
  let R_msb : F := (2 * R) * (1 + eta)
  let V_prev_pre : F := ((L - 1) / L) * Vref
  let V_pre : F := m148_stageVth R_left R_msb V_prev_pre 0
  let V_post : F := m148_stageVth R_left R_msb 0 Vref
  have h2R_ne : (2 : F) * R ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hR_pos)
  have hL_pos : (0 : F) < L := OrderedField.lt_trans OrderedField.zero_lt_one hL_gt1
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hLm1_pos : (0 : F) < L - 1 := sub_pos_of_lt hL_gt1
  have hLm1_ne : L - 1 ≠ 0 := ne_of_gt hLm1_pos
  have h2p_ne : (2 : F) + eta ≠ 0 := ne_of_gt h2pEta_pos
  have hRR : R_left = 2 * R := (m148_two_mul R).symm
  have hDenFact : R_left + R_msb = (2 * R) * (2 + eta) := by
    dsimp only [R_msb]
    rw [hRR]
    calc
      (2 * R) + (2 * R) * (1 + eta)
        = (2 * R) * 1 + (2 * R) * (1 + eta) := by rw [mul_one]
      _ = (2 * R) * (1 + (1 + eta)) := (mul_add _ _ _).symm
      _ = (2 * R) * (2 + eta) := by
            have h11 : (1 : F) + (1 + eta) = 2 + eta := by
              rw [← add_assoc]
              rfl
            rw [h11]
  have hVpost_eq : V_post = (1 / (2 + eta)) * Vref := by
    dsimp only [V_post, m148_stageVth]
    rw [mul_zero, zero_add, hDenFact, hRR]
    have hNum : (2 * R) * Vref = (2 * R) * (1 * Vref) := by rw [one_mul]
    rw [hNum, m148_cancel_common_left h2R_ne h2p_ne, ← m148_div_mul_assoc]
  have hVpre_eq : V_pre = (((1 + eta) * (L - 1)) / ((2 + eta) * L)) * Vref := by
    dsimp only [V_pre, m148_stageVth, V_prev_pre, R_msb]
    rw [mul_zero, add_zero, hDenFact]
    have hNum : ((2 * R) * (1 + eta)) * (((L - 1) / L) * Vref) =
        (2 * R) * ((1 + eta) * (((L - 1) / L) * Vref)) := mul_assoc _ _ _
    rw [hNum, m148_cancel_common_left h2R_ne h2p_ne]
    rw [← mul_assoc (1 + eta) ((L - 1) / L) Vref,
        m148_mul_div_assoc (1 + eta) (L - 1) L,
        ← m148_div_mul_assoc]
    have hDivDiv : (((1 + eta) * (L - 1)) / L) / (2 + eta) =
        ((1 + eta) * (L - 1)) / ((2 + eta) * L) := by
      apply m148_div_eq_of_mul_eq h2p_ne
      apply Eq.symm
      apply m148_div_eq_of_mul_eq hL_ne
      rw [← mul_assoc L (2 + eta) _, mul_comm L (2 + eta),
          mul_div_cancel_left _ (mul_ne_zero h2p_ne hL_ne)]
    rw [hDivDiv]
  have hDiff : V_post - V_pre = ((1 - (L - 1) * eta) / ((2 + eta) * L)) * Vref := by
    rw [hVpost_eq, hVpre_eq, ← sub_mul]
    have hExpand1 : (1 : F) / (2 + eta) = L / ((2 + eta) * L) := by
      apply Eq.symm
      have hNumL : L = L * 1 := (mul_one L).symm
      have hDenL : (2 + eta) * L = L * (2 + eta) := mul_comm _ _
      rw [hDenL]
      calc
        L / (L * (2 + eta)) = (L * 1) / (L * (2 + eta)) := by
          exact congrArg (fun x => x / (L * (2 + eta))) hNumL
        _ = 1 / (2 + eta) := m148_cancel_common_left hL_ne h2p_ne
    rw [hExpand1, ← m148_sub_div]
    have hTop : L - (1 + eta) * (L - 1) = 1 - (L - 1) * eta := by
      rw [add_mul 1 eta (L - 1), one_mul, mul_comm eta (L - 1)]
      rw [sub_eq_add_neg L ((L - 1) + (L - 1) * eta), neg_add,
          ← add_assoc L (-(L - 1)) (-((L - 1) * eta)),
          ← sub_eq_add_neg L (L - 1)]
      have hLsub : L - (L - 1) = 1 := by
        rw [sub_eq_add_neg L (L - 1), neg_sub, sub_eq_add_neg 1 L,
            add_comm 1 (-L), ← add_assoc L (-L) 1,
            add_neg_cancel, zero_add]
      rw [hLsub, ← sub_eq_add_neg]
    rw [hTop]
  have hDenPos : (0 : F) < (2 + eta) * L := OrderedField.mul_pos h2pEta_pos hL_pos
  have hIff : V_pre < V_post ↔ eta < 1 / (L - 1) := by
    constructor
    · intro hLt
      have hPos : (0 : F) < ((1 - (L - 1) * eta) / ((2 + eta) * L)) * Vref := by
        rw [← hDiff]
        exact sub_pos_of_lt hLt
      have hPos2 : (0 : F) < (((1 - (L - 1) * eta) / ((2 + eta) * L)) * Vref) * inv Vref :=
        OrderedField.mul_pos hPos (inv_pos hVref_pos)
      rw [mul_assoc, mul_inv_cancel (ne_of_gt hVref_pos), mul_one] at hPos2
      have hPos3 : (0 : F) < ((1 - (L - 1) * eta) / ((2 + eta) * L)) * ((2 + eta) * L) :=
        OrderedField.mul_pos hPos2 hDenPos
      rw [div_mul_cancel _ (ne_of_gt hDenPos)] at hPos3
      have hPos4 : (0 : F) < (1 - (L - 1) * eta) / (L - 1) := div_pos hPos3 hLm1_pos
      rw [m148_sub_div, mul_comm (L - 1) eta, mul_div_cancel_right eta hLm1_ne] at hPos4
      exact lt_of_sub_pos hPos4
    · intro hEtaLt
      apply lt_of_sub_pos
      rw [hDiff]
      have hSubPos : (0 : F) < (1 / (L - 1)) - eta := sub_pos_of_lt hEtaLt
      have hMulPos : (0 : F) < (L - 1) * ((1 / (L - 1)) - eta) :=
        OrderedField.mul_pos hLm1_pos hSubPos
      rw [mul_sub, mul_div_cancel_left 1 hLm1_ne] at hMulPos
      exact OrderedField.mul_pos (div_pos hMulPos hDenPos) hVref_pos
  exact ⟨hDiff, hIff⟩

-- ============================================================================
-- THEOREM 11: THERMOMETER MSB SEGMENTATION UNCONDITIONAL MONOTONICITY & DNL RESCUE
-- ============================================================================
theorem m148_thermometer_msb_segmentation_unconditional_major_carry_monotonicity
    {F : Type u} [OrderedField F]
    (w : Nat → F)
    {L_sub L_bin dLSB eps : F}
    (hw_pos : ∀ j : Nat, (0 : F) < w j)
    (hLsub_pos : (0 : F) < L_sub)
    (hSubLtBin : L_sub < L_bin)
    (hdLSB_pos : (0 : F) < dLSB) :
    -- (1) Pure unary thermometer step m -> m + 1 is UNCONDITIONALLY monotonic for ALL w(m) > 0!
    (∀ m : Nat,
      m148_thermSum w (Nat.succ m) - m148_thermSum w m = w m ∧
      m148_thermSum w m < m148_thermSum w (Nat.succ m)) ∧
    -- (2) Hybrid M-MSB thermometer + K-LSB binary major-carry DNL compression (L_sub vs L_bin):
    --     In the critical negative-mismatch window -(1 / L_sub) < eps <= -(1 / L_bin),
    --     the unsegmented binary DAC fails monotonicity while the segmented DAC stays strictly monotonic!
    (-(1 / L_sub) < eps → eps ≤ -(1 / L_bin) →
      let V_pre := (L_bin - 1) * dLSB
      let V_post_bin := (L_bin * (1 + eps)) * dLSB
      let V_post_seg := ((L_bin - L_sub) + L_sub * (1 + eps)) * dLSB
      V_post_bin ≤ V_pre ∧ V_pre < V_post_seg) := by
  have hLbin_pos : (0 : F) < L_bin := OrderedField.lt_trans hLsub_pos hSubLtBin
  have hLbin_ne : L_bin ≠ 0 := ne_of_gt hLbin_pos
  refine ⟨?_, ?_⟩
  · intro m
    have hDiff : m148_thermSum w (Nat.succ m) - m148_thermSum w m = w m := by
      dsimp only [m148_thermSum]
      rw [add_comm (m148_thermSum w m) (w m), add_sub_cancel]
    have hLt : m148_thermSum w m < m148_thermSum w (Nat.succ m) := by
      apply lt_of_sub_pos
      rw [hDiff]
      exact hw_pos m
    exact ⟨hDiff, hLt⟩
  · intro hEpsGtSub hEpsLeBin
    dsimp only
    -- Binary reversal: V_pre - V_post_bin = (-(1 + L_bin * eps)) * dLSB >= 0
    have hBinRev : (L_bin * (1 + eps)) * dLSB ≤ (L_bin - 1) * dLSB := by
      apply hyst_sub_nonneg_iff.mp
      have hStepBin := (m148_major_carry_midscale_worst_case_dnl_and_monotonicity_iff
        (eps := eps) hLbin_pos hdLSB_pos).1
      have hFlip : (L_bin - 1) * dLSB - (L_bin * (1 + eps)) * dLSB =
          (-(1 + L_bin * eps)) * dLSB := by
        rw [← neg_sub ((L_bin * (1 + eps)) * dLSB) ((L_bin - 1) * dLSB),
            hStepBin, ← neg_mul]
      rw [hFlip]
      have hNegEps : (0 : F) ≤ (-(1 / L_bin)) - eps := hyst_sub_nonneg_iff.mpr hEpsLeBin
      have hMulL : (0 : F) ≤ L_bin * ((-(1 / L_bin)) - eps) :=
        mul_nonneg (le_of_lt hLbin_pos) hNegEps
      have hSimpl : L_bin * ((-(1 / L_bin)) - eps) = -(1 + L_bin * eps) := by
        rw [mul_sub, mul_neg, mul_div_cancel_left 1 hLbin_ne,
            sub_eq_add_neg (-1) (L_bin * eps), ← neg_add]
      rw [← hSimpl]
      exact mul_nonneg hMulL (le_of_lt hdLSB_pos)
    -- Segmented rescue: V_post_seg - V_pre = (1 + L_sub * eps) * dLSB > 0
    have hSegMono : (L_bin - 1) * dLSB < ((L_bin - L_sub) + L_sub * (1 + eps)) * dLSB := by
      have hSubMono := (m148_major_carry_midscale_worst_case_dnl_and_monotonicity_iff
        (L := L_sub) (dLSB := dLSB) (eps := eps) hLsub_pos hdLSB_pos).2.2.mpr hEpsGtSub
      have hStepSub := (m148_major_carry_midscale_worst_case_dnl_and_monotonicity_iff
        (L := L_sub) (dLSB := dLSB) (eps := eps) hLsub_pos hdLSB_pos).1
      have hPosSub : (0 : F) < (1 + L_sub * eps) * dLSB := by
        rw [← hStepSub]
        exact sub_pos_of_lt hSubMono
      apply lt_of_sub_pos
      have hSegDiff :
          ((L_bin - L_sub) + L_sub * (1 + eps)) * dLSB - (L_bin - 1) * dLSB =
          (1 + L_sub * eps) * dLSB := by
        rw [← sub_mul]
        have hCore : ((L_bin - L_sub) + L_sub * (1 + eps)) - (L_bin - 1) =
            1 + L_sub * eps := by
          rw [mul_add L_sub 1 eps, mul_one,
              ← add_assoc (L_bin - L_sub) L_sub (L_sub * eps),
              sub_add_cancel L_bin L_sub,
              sub_eq_add_neg (L_bin + L_sub * eps) (L_bin - 1),
              neg_sub, sub_eq_add_neg (1 : F) L_bin,
              add_comm (L_bin + L_sub * eps) (1 + -L_bin),
              add_assoc 1 (-L_bin) (L_bin + L_sub * eps),
              ← add_assoc (-L_bin) L_bin (L_sub * eps),
              neg_add_cancel, zero_add]
        rw [hCore]
      rw [hSegDiff]
      exact hPosSub
    exact ⟨hBinRev, hSegMono⟩

-- ============================================================================
-- THEOREM 12: PRECISION R-2R & SEGMENTED DAC RATIONAL HARDWARE MASTER WITNESS
-- ============================================================================
theorem m148_precision_r2r_dac_rational_master_witness
    {F : Type u} [OrderedField F] :
    let n10 : F := m148_natF 10
    let n100 : F := n10 * n10
    let R : F := n100 * n100
    let R_sw : F := m148_natF 2 * n100
    let Vref : F := m148_natF 4
    let bits101 : Nat → F
      | 0 => 1
      | 1 => 0
      | 2 => 1
      | _ => 0
    let L_bin : F := m148_pow2 7
    let L_sub : F := m148_pow2 4
    let eps_neg1pct : F := -(1 / n100)
    -- (1) Ideal 3-bit R-2R at code 101_2 = 5 (R = 10 kOhm, Vref = 4 V): Rth = 10 kOhm, Vout = 5/2 V
    m148_r2rRth R 3 = R ∧
    m148_r2rVout R Vref bits101 3 = m148_natF 5 / 2 ∧
    -- (2) Matched CMOS switch absorption (R_sw = 200 Ohm, R_horiz = 10.1 kOhm):
    --     exact Rth = 10.1 kOhm & exact unchanged Vout = 5/2 V, while asymmetric 300/100 Ohm corrupts Rth!
    m148_r2rSwRth R R_sw 3 = R + n100 ∧
    m148_r2rSwVout R R_sw Vref bits101 3 = m148_natF 5 / 2 ∧
    m148_parR (R + R) (2 * R + m148_natF 3 * n100) ≠
      m148_parR (R + R) (2 * R + n100) ∧
    -- (3) 8-bit midscale (-1% MSB mismatch): binary R-2R reverses non-monotonically (V_post <= V_pre),
    --     whereas 4-MSB thermometer + 4-LSB R-2R segmentation stays strictly monotonic (V_pre < V_post)!
    (L_bin * (1 + eps_neg1pct)) * 1 ≤ (L_bin - 1) * 1 ∧
    (L_bin - 1) * 1 < ((L_bin - L_sub) + L_sub * (1 + eps_neg1pct)) * 1 := by
  let n10 : F := m148_natF 10
  let n100 : F := n10 * n10
  let R : F := n100 * n100
  let R_sw : F := m148_natF 2 * n100
  let Vref : F := m148_natF 4
  let bits101 : Nat → F
    | 0 => 1
    | 1 => 0
    | 2 => 1
    | _ => 0
  let L_bin : F := m148_pow2 7
  let L_sub : F := m148_pow2 4
  let eps_neg1pct : F := -(1 / n100)
  have h1 : (m148_natF 1 : F) = 1 := zero_add 1
  have h2_eq : (m148_natF 2 : F) = 2 := by
    have hr : (m148_natF 2 : F) = m148_natF 1 + 1 := rfl
    rw [hr, h1]
    rfl
  have h2_pos : (0 : F) < m148_natF 2 := m148_natF_succ_pos 1
  have h3_pos : (0 : F) < m148_natF 3 := m148_natF_succ_pos 2
  have h4_pos : (0 : F) < m148_natF 4 := m148_natF_succ_pos 3
  have h8_pos : (0 : F) < m148_natF 8 := m148_natF_succ_pos 7
  have h10_pos : (0 : F) < n10 := m148_natF_succ_pos 9
  have h100_pos : (0 : F) < n100 := OrderedField.mul_pos h10_pos h10_pos
  have hR_pos : (0 : F) < R := OrderedField.mul_pos h100_pos h100_pos
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hRsw_nn : (0 : F) ≤ R_sw := le_of_lt (OrderedField.mul_pos h2_pos h100_pos)
  -- (1) 3-bit explicit weights at code 101_2 = 5
  have h3Bit := m148_three_bit_explicit_binary_weights Vref bits101 hR_ne
  have hCode5 :
      Vref * (((bits101 0 + 2 * bits101 1) + (m148_natF 4) * bits101 2) / m148_natF 8) =
      m148_natF 5 / 2 := by
    dsimp only [bits101, Vref]
    rw [mul_zero, add_zero, mul_one, ← h1, add_comm (m148_natF 1) (m148_natF 4),
        ← m148_natF_add 4 1, m148_mul_div_assoc]
    have h8eq : (m148_natF 8 : F) = m148_natF 4 * 2 := by
      rw [← h2_eq, ← m148_natF_mul 4 2]
    rw [h8eq]
    exact m148_cancel_common_left (ne_of_gt h4_pos) two_ne_zero
  have hVout3 : m148_r2rVout R Vref bits101 3 = m148_natF 5 / 2 := by
    rw [h3Bit.2, hCode5]
  -- (2) Matched CMOS switch absorption vs asymmetric corruption
  have hSw := m148_matched_cmos_switch_absorption_exact_invariance
    Vref bits101 hR_pos hRsw_nn 3
  have hSwRth : m148_r2rSwRth R R_sw 3 = R + n100 := by
    rw [hSw.1]
    dsimp only [R_sw]
    rw [h2_eq, mul_comm 2 n100, mul_div_cancel_right n100 two_ne_zero]
  have hSwVout : m148_r2rSwVout R R_sw Vref bits101 3 = m148_natF 5 / 2 := by
    rw [hSw.2.2, hVout3]
  have hRon300_ne_100 : m148_natF 3 * n100 ≠ n100 := by
    apply ne_of_gt
    apply lt_of_sub_pos
    have hSub : m148_natF 3 * n100 - n100 = m148_natF 2 * n100 := by
      have h3split : (m148_natF 3 : F) = m148_natF 2 + 1 := rfl
      rw [h3split, add_mul, one_mul, add_sub_cancel]
    rw [hSub]
    exact OrderedField.mul_pos h2_pos h100_pos
  have hAsymNe := (m148_asymmetric_pmos_nmos_switch_resistance_code_dependent_corruption
    (R := R) (R_left := R + R) (RonH := m148_natF 3 * n100) (RonL := n100) (Vref := Vref)
    hR_pos (add_pos hR_pos hR_pos)
    (le_of_lt (OrderedField.mul_pos h3_pos h100_pos))
    (le_of_lt h100_pos)).2.1 hRon300_ne_100
  -- (3) 8-bit midscale major-carry failure vs 4-MSB thermometer rescue at eps = -1/100
  have hPow4 : (L_sub : F) = m148_natF 16 := by
    dsimp only [L_sub, m148_pow2]
    rw [mul_one, ← h2_eq, ← m148_natF_mul 2 2, ← m148_natF_mul 2 4, ← m148_natF_mul 2 8]
  have hPow7 : (L_bin : F) = m148_natF 16 * m148_natF 8 := by
    have hp7 : (L_bin : F) = 2 * (2 * (2 * L_sub)) := rfl
    rw [hp7, hPow4, ← h2_eq,
        ← mul_assoc (m148_natF 2) (m148_natF 2) _,
        ← mul_assoc ((m148_natF 2) * (m148_natF 2)) (m148_natF 2) _,
        ← m148_natF_mul 2 2, ← m148_natF_mul 4 2,
        mul_comm (m148_natF 8) (m148_natF 16)]
  have h100_eq : n100 = m148_natF 100 := by
    dsimp only [n100, n10]
    exact (m148_natF_mul 10 10).symm
  have h16_lt_100 : (L_sub : F) < n100 := by
    rw [hPow4, h100_eq]
    have hSplit : (m148_natF 100 : F) = m148_natF 16 + m148_natF 84 := m148_natF_add 16 84
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_comm (m148_natF 16) (m148_natF 84), add_sub_cancel]
    exact m148_natF_succ_pos 83
  have h100_lt_128 : n100 < L_bin := by
    rw [h100_eq, hPow7]
    -- 16 * 8 = (10 + 6) * 8 = 80 + 48 = 100 + 28
    have h128_split : (m148_natF 16 : F) * m148_natF 8 = m148_natF 100 + m148_natF 28 := by
      have s16 : (m148_natF 16 : F) = m148_natF 10 + m148_natF 6 := m148_natF_add 10 6
      have s48 : (m148_natF 48 : F) = m148_natF 20 + m148_natF 28 := m148_natF_add 20 28
      rw [s16, add_mul, ← m148_natF_mul 10 8, ← m148_natF_mul 6 8]
      have r80 : (m148_natF (10 * 8) : F) = m148_natF 80 := rfl
      have r48 : (m148_natF (6 * 8) : F) = m148_natF 48 := rfl
      rw [r80, r48, s48, ← add_assoc, ← m148_natF_add 80 20]
    rw [h128_split]
    apply lt_of_sub_pos
    rw [add_comm (m148_natF 100) (m148_natF 28), add_sub_cancel]
    exact m148_natF_succ_pos 27
  have hSubLtBin : L_sub < L_bin := OrderedField.lt_trans h16_lt_100 h100_lt_128
  have hLsub_pos : (0 : F) < L_sub := m148_pow2_pos 4
  have hLbin_pos : (0 : F) < L_bin := m148_pow2_pos 7
  -- Show 1 / n100 < 1 / L_sub, hence -(1 / L_sub) < -(1 / n100) = eps_neg1pct
  have hInvLt1 : (1 : F) / n100 < 1 / L_sub := by
    have hStep := mul_lt_mul_of_pos_right h16_lt_100
      (inv_pos (OrderedField.mul_pos h100_pos hLsub_pos))
    have hL : L_sub * inv (n100 * L_sub) = 1 / n100 := by
      rw [← div_eq_mul_inv, mul_comm n100 L_sub]
      have hL1 : L_sub = L_sub * 1 := (mul_one L_sub).symm
      calc
        L_sub / (L_sub * n100) = (L_sub * 1) / (L_sub * n100) :=
          congrArg (fun x => x / (L_sub * n100)) hL1
        _ = 1 / n100 := m148_cancel_common_left (ne_of_gt hLsub_pos) (ne_of_gt h100_pos)
    have hR_id : n100 * inv (n100 * L_sub) = 1 / L_sub := by
      rw [← div_eq_mul_inv]
      have h100_1 : n100 = n100 * 1 := (mul_one n100).symm
      calc
        n100 / (n100 * L_sub) = (n100 * 1) / (n100 * L_sub) :=
          congrArg (fun x => x / (n100 * L_sub)) h100_1
        _ = 1 / L_sub := m148_cancel_common_left (ne_of_gt h100_pos) (ne_of_gt hLsub_pos)
    rw [hL, hR_id] at hStep
    exact hStep
  have hEpsGtSub : -(1 / L_sub) < eps_neg1pct := by
    dsimp only [eps_neg1pct]
    apply lt_of_sub_pos
    rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
    exact sub_pos_of_lt hInvLt1
  -- Show 1 / L_bin < 1 / n100, hence eps_neg1pct <= -(1 / L_bin)
  have hInvLt2 : (1 : F) / L_bin < 1 / n100 := by
    have hStep := mul_lt_mul_of_pos_right h100_lt_128
      (inv_pos (OrderedField.mul_pos hLbin_pos h100_pos))
    have hL : n100 * inv (L_bin * n100) = 1 / L_bin := by
      rw [← div_eq_mul_inv, mul_comm L_bin n100]
      have h100_1 : n100 = n100 * 1 := (mul_one n100).symm
      calc
        n100 / (n100 * L_bin) = (n100 * 1) / (n100 * L_bin) :=
          congrArg (fun x => x / (n100 * L_bin)) h100_1
        _ = 1 / L_bin := m148_cancel_common_left (ne_of_gt h100_pos) (ne_of_gt hLbin_pos)
    have hR_id : L_bin * inv (L_bin * n100) = 1 / n100 := by
      rw [← div_eq_mul_inv]
      have hLb1 : L_bin = L_bin * 1 := (mul_one L_bin).symm
      calc
        L_bin / (L_bin * n100) = (L_bin * 1) / (L_bin * n100) :=
          congrArg (fun x => x / (L_bin * n100)) hLb1
        _ = 1 / n100 := m148_cancel_common_left (ne_of_gt hLbin_pos) (ne_of_gt h100_pos)
    rw [hL, hR_id] at hStep
    exact hStep
  have hEpsLeBin : eps_neg1pct ≤ -(1 / L_bin) := by
    apply le_of_lt
    dsimp only [eps_neg1pct]
    apply lt_of_sub_pos
    rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
    exact sub_pos_of_lt hInvLt2
  have hSegThm := (m148_thermometer_msb_segmentation_unconditional_major_carry_monotonicity
    (fun _ => (1 : F)) (L_sub := L_sub) (L_bin := L_bin) (dLSB := 1) (eps := eps_neg1pct)
    (fun _ => OrderedField.zero_lt_one) hLsub_pos hSubLtBin OrderedField.zero_lt_one).2
    hEpsGtSub hEpsLeBin
  exact ⟨h3Bit.1, hVout3, hSwRth, hSwVout, hAsymNe, hSegThm.1, hSegThm.2⟩

end M148R2RSelfSimilaritySwitchMatchingDNLModule
