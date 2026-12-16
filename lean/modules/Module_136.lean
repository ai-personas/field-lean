/-!
================================================================================
MODULE M136: NON-COMMUTATIVE CHARGE-SHARING BRAID ALGEBRA, ALL-HORIZON GREEDY
HEAT DOMINANCE & SINGLE-PIN FOUR-SAMPLE HANKEL EQUILIBRIUM DIAGNOSTICS
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks over
an arbitrary `OrderedField F` (`Init`-only, zero external imports, zero `simp`,
zero `funext`, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero
`sorryAx`, zero postulated conservation laws or thermodynamic No-Go axioms).
================================================================================
-/

section ChargeSharingBraidHankelDiagnosticsModule

structure Cap3Bank (F : Type u) where
  C1 : F
  C2 : F
  C3 : F

structure Cap3State (F : Type u) where
  v1 : F
  v2 : F
  v3 : F

def cap3TotalC {F : Type u} [OrderedField F] (B : Cap3Bank F) : F :=
  (B.C1 + B.C2) + B.C3

def cap3TotalQ {F : Type u} [OrderedField F] (B : Cap3Bank F) (s : Cap3State F) : F :=
  (B.C1 * s.v1 + B.C2 * s.v2) + B.C3 * s.v3

def cap3TwoE {F : Type u} [OrderedField F] (B : Cap3Bank F) (s : Cap3State F) : F :=
  (B.C1 * sq s.v1 + B.C2 * sq s.v2) + B.C3 * sq s.v3

def cap3TwoFreeE {F : Type u} [OrderedField F] (B : Cap3Bank F) (s : Cap3State F) : F :=
  cap3TwoE B s - sq (cap3TotalQ B s) / cap3TotalC B

def cap3EquilV {F : Type u} [OrderedField F] (B : Cap3Bank F) (s : Cap3State F) : F :=
  cap3TotalQ B s / cap3TotalC B

def share12 {F : Type u} [OrderedField F] (B : Cap3Bank F) (s : Cap3State F) : Cap3State F :=
  let vm := (B.C1 * s.v1 + B.C2 * s.v2) / (B.C1 + B.C2)
  { v1 := vm, v2 := vm, v3 := s.v3 }

def share23 {F : Type u} [OrderedField F] (B : Cap3Bank F) (s : Cap3State F) : Cap3State F :=
  let vm := (B.C2 * s.v2 + B.C3 * s.v3) / (B.C2 + B.C3)
  { v1 := s.v1, v2 := vm, v3 := vm }

def twoHeat12 {F : Type u} [OrderedField F] (B : Cap3Bank F) (s : Cap3State F) : F :=
  (B.C1 * B.C2 * sq (s.v1 - s.v2)) / (B.C1 + B.C2)

def twoHeat23 {F : Type u} [OrderedField F] (B : Cap3Bank F) (s : Cap3State F) : F :=
  (B.C2 * B.C3 * sq (s.v2 - s.v3)) / (B.C2 + B.C3)

def kappa123 {F : Type u} [OrderedField F] (B : Cap3Bank F) : F :=
  (B.C1 * B.C3) / ((B.C1 + B.C2) * (B.C2 + B.C3))

def powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ k => x * powF x k

def natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => natF k + 1

def isEvenStep : Nat → Bool
  | 0 => true
  | Nat.succ k =>
      match isEvenStep k with
      | true => false
      | false => true

def schedA {F : Type u} [OrderedField F] (B : Cap3Bank F) : Nat → Cap3State F → Cap3State F
  | 0, s => share12 B s
  | Nat.succ k, s =>
      match isEvenStep k with
      | true => share23 B (schedA B k s)
      | false => share12 B (schedA B k s)

def schedB {F : Type u} [OrderedField F] (B : Cap3Bank F) : Nat → Cap3State F → Cap3State F
  | 0, s => share23 B s
  | Nat.succ k, s =>
      match isEvenStep k with
      | true => share12 B (schedB B k s)
      | false => share23 B (schedB B k s)

-- Four consecutive single-pin bridge-capacitor (`v2`) voltage observations
def bridgeU1 {F : Type u} [OrderedField F] (B : Cap3Bank F) (s : Cap3State F) : F :=
  (schedA B 0 s).v2

def bridgeU2 {F : Type u} [OrderedField F] (B : Cap3Bank F) (s : Cap3State F) : F :=
  (schedA B 1 s).v2

def bridgeU3 {F : Type u} [OrderedField F] (B : Cap3Bank F) (s : Cap3State F) : F :=
  (schedA B 2 s).v2

def bridgeU4 {F : Type u} [OrderedField F] (B : Cap3Bank F) (s : Cap3State F) : F :=
  (schedA B 3 s).v2

-- Pure-rw algebraic & natural-embedding helpers (0 axioms)
private theorem m136_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (natF (a + b) : F) = natF a + natF b
  | 0 => by
      have h0 : (natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (natF (a + Nat.succ b) : F) = natF (a + b) + 1 := rfl
      have hsb : (natF (Nat.succ b) : F) = natF b + 1 := rfl
      rw [hs, hsb, m136_natF_add a b, add_assoc]

private theorem m136_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (natF (a * b) : F) = natF a * natF b
  | 0 => by
      have h0 : (natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (natF (a * Nat.succ b) : F) = natF (a * b + a) := rfl
      have hsb : (natF (Nat.succ b) : F) = natF b + 1 := rfl
      rw [hm, m136_natF_add (a * b) a, m136_natF_mul a b, hsb, mul_add, mul_one]

private theorem m136_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < natF (Nat.succ k)
  | 0 => by
      have h1 : (natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m136_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m136_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m136_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m136_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m136_div_mul_div a a hb hb

private theorem m136_pos_mul_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a * b :=
  OrderedField.mul_pos ha hb

private theorem m136_powF_pos {F : Type u} [OrderedField F]
    {x : F} (hx : (0 : F) < x) : ∀ (k : Nat), (0 : F) < powF x k
  | 0 => by
      dsimp only [powF]
      exact OrderedField.zero_lt_one
  | Nat.succ k => by
      dsimp only [powF]
      exact m136_pos_mul_pos hx (m136_powF_pos hx k)

private theorem m136_lagrange_two_squares {F : Type u} [OrderedField F]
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
    have hAA : (A * x) * (A * x) = A * (A * (x * x)) := by
      rw [mul_mul_mul_comm, mul_assoc]
    have hBB : (B * y) * (B * y) = B * (B * (y * y)) := by
      rw [mul_mul_mul_comm, mul_assoc]
    have hAB : (A * x) * (B * y) = (A * B) * (x * y) := by
      rw [mul_mul_mul_comm]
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
    have hBxx : (A * B) * (x * x) = B * (A * (x * x)) := by
      rw [mul_comm A B, mul_assoc]
    rw [hByy, hBxx]
  rw [hL, h1, h2]
  have hCancel : ∀ (P Q R : F), (P + R) + (Q - R) = P + Q := by
    intro P Q R
    calc
      (P + R) + (Q - R) = P + (R + (Q - R)) := by rw [add_assoc]
      _ = P + ((Q - R) + R) := by rw [add_comm R (Q - R)]
      _ = P + Q := by rw [sub_add_cancel]
  rw [hCancel]

private theorem m136_two_node_energy_drop {F : Type u} [OrderedField F]
    {A B : F} (x y : F) (hAB : A + B ≠ 0) :
    (A * sq x + B * sq y) - (A * sq ((A * x + B * y) / (A + B)) + B * sq ((A * x + B * y) / (A + B))) =
      (A * B * sq (x - y)) / (A + B) := by
  have hMerge : A * sq ((A * x + B * y) / (A + B)) + B * sq ((A * x + B * y) / (A + B)) =
      sq (A * x + B * y) / (A + B) := by
    rw [← add_mul, m136_sq_div (A * x + B * y) hAB]
    apply (eq_div_iff_mul_eq hAB).mpr
    dsimp only [sq]
    have hSqNe : (A + B) * (A + B) ≠ 0 := mul_ne_zero hAB hAB
    apply eq_of_mul_right_cancel hAB
    calc
      ((A + B) * ((A + B) * (((A * x + B * y) * (A * x + B * y)) / ((A + B) * (A + B))))) * (A + B)
        = (A + B) * (((A + B) * (A + B)) * (((A * x + B * y) * (A * x + B * y)) / ((A + B) * (A + B)))) := by
            rw [mul_assoc (A + B) (A + B) _, mul_comm ((A + B) * _) (A + B), ← mul_assoc (A + B) (A + B) _]
      _ = (A + B) * ((A * x + B * y) * (A * x + B * y)) := by
            rw [mul_div_cancel_left _ hSqNe]
      _ = ((A * x + B * y) * (A * x + B * y)) * (A + B) := by rw [mul_comm]
  rw [hMerge]
  apply (eq_div_iff_mul_eq hAB).mpr
  rw [mul_sub, mul_div_cancel_left _ hAB, m136_lagrange_two_squares A B x y]
  rw [add_comm (sq (A * x + B * y)) _, add_sub_cancel]

-- ============================================================================
-- THEOREM 1: EMERGENT TWO-NODE SHARED POTENTIAL FROM RAW BRANCH PRIMITIVES
-- ============================================================================
theorem m136_emergent_two_node_shared_potential {F : Type u} [OrderedField F]
    {Ca Cb va vb qa qb qa' qb' va' vb' dq Gab : F}
    (hqa : qa = Ca * va)
    (hqb : qb = Cb * vb)
    (hqa' : qa' = Ca * va')
    (hqb' : qb' = Cb * vb')
    (hKCLa : qa' = qa - dq)
    (hKCLb : qb' = qb + dq)
    (hWireEq : Gab * (va' - vb') = 0)
    (hGab : Gab ≠ 0)
    (hCab : Ca + Cb ≠ 0) :
    va' = (Ca * va + Cb * vb) / (Ca + Cb) ∧
    vb' = (Ca * va + Cb * vb) / (Ca + Cb) ∧
    dq = (Ca * Cb * (va - vb)) / (Ca + Cb) := by
  have hDiffZero : va' - vb' = 0 := by
    apply eq_of_mul_right_cancel hGab
    rw [mul_comm, hWireEq, zero_mul]
  have hEqV : va' = vb' := sub_eq_zero_iff.mp hDiffZero
  have hSumQ : qa' + qb' = Ca * va + Cb * vb := by
    calc
      qa' + qb' = (qa - dq) + (qb + dq) := by rw [hKCLa, hKCLb]
      _ = ((qa - dq) + dq) + qb := by
            rw [add_comm qb dq, ← add_assoc (qa - dq) dq qb]
      _ = qa + qb := by rw [sub_add_cancel]
      _ = Ca * va + Cb * vb := by rw [hqa, hqb]
  have hSumLHS : qa' + qb' = (Ca + Cb) * va' := by
    rw [hqa', hqb', ← hEqV, ← add_mul]
  have hva' : va' = (Ca * va + Cb * vb) / (Ca + Cb) := by
    apply (eq_div_iff_mul_eq hCab).mpr
    rw [← hSumLHS, hSumQ]
  have hvb' : vb' = (Ca * va + Cb * vb) / (Ca + Cb) := by
    rw [← hEqV, hva']
  have hdq : dq = (Ca * Cb * (va - vb)) / (Ca + Cb) := by
    have hdq1 : dq = qa - qa' := by
      calc
        dq = qa - (qa - dq) := by
          rw [sub_eq_add_neg qa (qa - dq), sub_eq_add_neg qa dq, neg_add, neg_neg]
          rw [← add_assoc qa (-qa) dq, add_neg_cancel, zero_add]
        _ = qa - qa' := by rw [← hKCLa]
    rw [hdq1, hqa, hqa', hva']
    apply (eq_div_iff_mul_eq hCab).mpr
    rw [mul_sub, m136_mul_div_assoc Ca (Ca * va + Cb * vb) (Ca + Cb)]
    rw [mul_div_cancel_left _ hCab]
    calc
      (Ca + Cb) * (Ca * va) - Ca * (Ca * va + Cb * vb)
        = (Ca * (Ca * va) + Cb * (Ca * va)) - (Ca * (Ca * va) + Ca * (Cb * vb)) := by
            rw [add_mul, mul_add]
      _ = Cb * (Ca * va) - Ca * (Cb * vb) := by
            rw [sub_eq_add_neg (_ + _) (_ + _), neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
      _ = Ca * Cb * (va - vb) := by
            rw [mul_sub]
            have ht1 : Cb * (Ca * va) = (Ca * Cb) * va := by
              rw [← mul_assoc, mul_comm Cb Ca]
            have ht2 : Ca * (Cb * vb) = (Ca * Cb) * vb := by
              rw [← mul_assoc]
            rw [ht1, ht2]
  exact ⟨hva', hvb', hdq⟩

-- ============================================================================
-- THEOREM 2: EMERGENT GLOBAL 3-CELL CHARGE CONSERVATION & PAIRWISE JOULE HEAT
-- ============================================================================
theorem m136_emergent_pairwise_global_charge_and_joule_heat {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s : Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    cap3TotalQ B (share12 B s) = cap3TotalQ B s ∧
    cap3TotalQ B (share23 B s) = cap3TotalQ B s ∧
    cap3TwoE B s - cap3TwoE B (share12 B s) = twoHeat12 B s ∧
    cap3TwoE B s - cap3TwoE B (share23 B s) = twoHeat23 B s ∧
    (0 : F) ≤ twoHeat12 B s ∧
    (0 : F) ≤ twoHeat23 B s := by
  have h12pos : (0 : F) < B.C1 + B.C2 := add_pos hC1 hC2
  have h23pos : (0 : F) < B.C2 + B.C3 := add_pos hC2 hC3
  have h12ne : B.C1 + B.C2 ≠ 0 := ne_of_gt h12pos
  have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt h23pos
  have hQ12 : cap3TotalQ B (share12 B s) = cap3TotalQ B s := by
    dsimp only [cap3TotalQ, share12]
    rw [← add_mul, mul_div_cancel_left _ h12ne]
  have hQ23 : cap3TotalQ B (share23 B s) = cap3TotalQ B s := by
    dsimp only [cap3TotalQ, share23]
    rw [add_assoc (B.C1 * s.v1) _ _, ← add_mul, mul_div_cancel_left _ h23ne, ← add_assoc]
  have hE12 : cap3TwoE B s - cap3TwoE B (share12 B s) = twoHeat12 B s := by
    dsimp only [cap3TwoE, share12, twoHeat12]
    have hSubCancel : ∀ (X Y Z : F), (X + Z) - (Y + Z) = X - Y := by
      intro X Y Z
      rw [sub_eq_add_neg (X + Z) (Y + Z), neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
    rw [hSubCancel]
    exact m136_two_node_energy_drop s.v1 s.v2 h12ne
  have hE23 : cap3TwoE B s - cap3TwoE B (share23 B s) = twoHeat23 B s := by
    dsimp only [cap3TwoE, share23, twoHeat23]
    have hSubL : ∀ (X U V : F), (X + U) - (X + V) = U - V := by
      intro X U V
      rw [sub_eq_add_neg (X + U) (X + V), neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [add_assoc (B.C1 * sq s.v1) (B.C2 * sq s.v2) (B.C3 * sq s.v3)]
    rw [add_assoc (B.C1 * sq s.v1) _ _]
    rw [hSubL]
    exact m136_two_node_energy_drop s.v2 s.v3 h23ne
  have hH12nn : (0 : F) ≤ twoHeat12 B s := by
    dsimp only [twoHeat12]
    rw [div_eq_mul_inv]
    apply mul_nonneg
    · apply mul_nonneg
      · exact le_of_lt (m136_pos_mul_pos hC1 hC2)
      · exact sq_nonneg (s.v1 - s.v2)
    · exact le_of_lt (inv_pos h12pos)
  have hH23nn : (0 : F) ≤ twoHeat23 B s := by
    dsimp only [twoHeat23]
    rw [div_eq_mul_inv]
    apply mul_nonneg
    · apply mul_nonneg
      · exact le_of_lt (m136_pos_mul_pos hC2 hC3)
      · exact sq_nonneg (s.v2 - s.v3)
    · exact le_of_lt (inv_pos h23pos)
  exact ⟨hQ12, hQ23, hE12, hE23, hH12nn, hH23nn⟩

-- ============================================================================
-- THEOREM 3: MERGED-STATE FREE ELECTROSTATIC ENERGY FACTORIZATION
-- ============================================================================
theorem m136_merged_state_free_energy_factorization {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (u v3 v1 w : F)
    (hTot : cap3TotalC B ≠ 0) :
    cap3TwoFreeE B { v1 := u, v2 := u, v3 := v3 } =
      (((B.C1 + B.C2) * B.C3) * sq (u - v3)) / cap3TotalC B ∧
    cap3TwoFreeE B { v1 := v1, v2 := w, v3 := w } =
      ((B.C1 * (B.C2 + B.C3)) * sq (v1 - w)) / cap3TotalC B := by
  have h1 : cap3TwoFreeE B { v1 := u, v2 := u, v3 := v3 } =
      (((B.C1 + B.C2) * B.C3) * sq (u - v3)) / cap3TotalC B := by
    dsimp only [cap3TwoFreeE, cap3TwoE, cap3TotalQ]
    rw [← add_mul B.C1 B.C2 (sq u), ← add_mul B.C1 B.C2 u]
    apply (eq_div_iff_mul_eq hTot).mpr
    rw [mul_sub, mul_div_cancel_left _ hTot]
    dsimp only [cap3TotalC]
    rw [m136_lagrange_two_squares (B.C1 + B.C2) B.C3 u v3]
    rw [add_comm (sq ((B.C1 + B.C2) * u + B.C3 * v3)) _, add_sub_cancel]
  have h2 : cap3TwoFreeE B { v1 := v1, v2 := w, v3 := w } =
      ((B.C1 * (B.C2 + B.C3)) * sq (v1 - w)) / cap3TotalC B := by
    dsimp only [cap3TwoFreeE, cap3TwoE, cap3TotalQ]
    have hTotRe : cap3TotalC B = B.C1 + (B.C2 + B.C3) := by
      dsimp only [cap3TotalC]
      rw [add_assoc]
    have hTot2 : B.C1 + (B.C2 + B.C3) ≠ 0 := by
      rw [← hTotRe]
      exact hTot
    rw [add_assoc (B.C1 * sq v1) (B.C2 * sq w) (B.C3 * sq w), ← add_mul B.C2 B.C3 (sq w)]
    rw [add_assoc (B.C1 * v1) (B.C2 * w) (B.C3 * w), ← add_mul B.C2 B.C3 w]
    rw [hTotRe]
    apply (eq_div_iff_mul_eq hTot2).mpr
    rw [mul_sub, mul_div_cancel_left _ hTot2]
    rw [m136_lagrange_two_squares B.C1 (B.C2 + B.C3) v1 w]
    rw [add_comm (sq (B.C1 * v1 + (B.C2 + B.C3) * w)) _, add_sub_cancel]
  exact ⟨h1, h2⟩

-- ============================================================================
-- THEOREM 4: ONE-STEP SPECTRAL COLLAPSE & EXACT GEOMETRIC CONTRACTION
-- ============================================================================
theorem m136_one_step_spectral_collapse_contraction {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (u v3 v1 w : F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    cap3TwoFreeE B (share23 B { v1 := u, v2 := u, v3 := v3 }) =
      kappa123 B * cap3TwoFreeE B { v1 := u, v2 := u, v3 := v3 } ∧
    cap3TwoFreeE B (share12 B { v1 := v1, v2 := w, v3 := w }) =
      kappa123 B * cap3TwoFreeE B { v1 := v1, v2 := w, v3 := w } ∧
    (0 : F) < kappa123 B ∧
    kappa123 B < 1 ∧
    1 - kappa123 B = (B.C2 * cap3TotalC B) / ((B.C1 + B.C2) * (B.C2 + B.C3)) := by
  have h12pos : (0 : F) < B.C1 + B.C2 := add_pos hC1 hC2
  have h23pos : (0 : F) < B.C2 + B.C3 := add_pos hC2 hC3
  have hTotPos : (0 : F) < cap3TotalC B := add_pos h12pos hC3
  have h12ne : B.C1 + B.C2 ≠ 0 := ne_of_gt h12pos
  have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt h23pos
  have hTotNe : cap3TotalC B ≠ 0 := ne_of_gt hTotPos
  have hDenPos : (0 : F) < (B.C1 + B.C2) * (B.C2 + B.C3) := m136_pos_mul_pos h12pos h23pos
  have hDenNe : (B.C1 + B.C2) * (B.C2 + B.C3) ≠ 0 := ne_of_gt hDenPos

  have hFac1 := (m136_merged_state_free_energy_factorization B u v3 u
    ((B.C2 * u + B.C3 * v3) / (B.C2 + B.C3)) hTotNe)
  have hGap23 : u - (B.C2 * u + B.C3 * v3) / (B.C2 + B.C3) =
      (B.C3 * (u - v3)) / (B.C2 + B.C3) := by
    apply (eq_div_iff_mul_eq h23ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h23ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have hStep23 : cap3TwoFreeE B (share23 B { v1 := u, v2 := u, v3 := v3 }) =
      kappa123 B * cap3TwoFreeE B { v1 := u, v2 := u, v3 := v3 } := by
    dsimp only [share23]
    rw [hFac1.2, hFac1.1, hGap23, m136_sq_div _ h23ne]
    dsimp only [kappa123]
    rw [m136_div_mul_div _ _ hDenNe hTotNe]
    have hNum : (B.C1 * (B.C2 + B.C3)) * (sq (B.C3 * (u - v3)) / sq (B.C2 + B.C3)) =
        ((B.C1 * B.C3) * (((B.C1 + B.C2) * B.C3) * sq (u - v3))) /
          ((B.C1 + B.C2) * (B.C2 + B.C3)) := by
      apply (eq_div_iff_mul_eq hDenNe).mpr
      have hSq23 : (B.C2 + B.C3) * (B.C2 + B.C3) ≠ 0 := mul_ne_zero h23ne h23ne
      apply eq_of_mul_right_cancel h23ne
      dsimp only [sq]
      calc
        (((B.C1 + B.C2) * (B.C2 + B.C3)) *
          ((B.C1 * (B.C2 + B.C3)) *
            (((B.C3 * (u - v3)) * (B.C3 * (u - v3))) / ((B.C2 + B.C3) * (B.C2 + B.C3))))) * (B.C2 + B.C3)
          = ((B.C1 + B.C2) * B.C1) * ((B.C2 + B.C3) *
              (((B.C2 + B.C3) * (B.C2 + B.C3)) *
                (((B.C3 * (u - v3)) * (B.C3 * (u - v3))) / ((B.C2 + B.C3) * (B.C2 + B.C3))))) := by
              rw [mul_mul_mul_comm (B.C1 + B.C2) (B.C2 + B.C3) (B.C1 * (B.C2 + B.C3)) _]
              rw [mul_assoc ((B.C1 + B.C2) * (B.C1 * (B.C2 + B.C3))) _ (B.C2 + B.C3)]
              rw [← mul_assoc (B.C1 + B.C2) B.C1 (B.C2 + B.C3)]
              rw [mul_assoc ((B.C1 + B.C2) * B.C1) (B.C2 + B.C3) _]
              have hInner : ∀ (S Q : F), (S * Q) * S = (S * S) * Q := by
                intro S Q
                rw [mul_comm (S * Q) S, ← mul_assoc S S Q]
              rw [hInner (B.C2 + B.C3) _]
        _ = ((B.C1 + B.C2) * B.C1) * ((B.C2 + B.C3) * ((B.C3 * (u - v3)) * (B.C3 * (u - v3)))) := by
              rw [mul_div_cancel_left _ hSq23]
        _ = ((B.C1 * B.C3) * (((B.C1 + B.C2) * B.C3) * ((u - v3) * (u - v3)))) * (B.C2 + B.C3) := by
              have hProd : (B.C3 * (u - v3)) * (B.C3 * (u - v3)) =
                  (B.C3 * B.C3) * ((u - v3) * (u - v3)) := by rw [mul_mul_mul_comm]
              rw [hProd]
              rw [mul_comm (B.C2 + B.C3) _, ← mul_assoc ((B.C1 + B.C2) * B.C1) _ (B.C2 + B.C3)]
              have hCore : ((B.C1 + B.C2) * B.C1) * ((B.C3 * B.C3) * ((u - v3) * (u - v3))) =
                  (B.C1 * B.C3) * (((B.C1 + B.C2) * B.C3) * ((u - v3) * (u - v3))) := by
                rw [← mul_assoc ((B.C1 + B.C2) * B.C1) (B.C3 * B.C3) _]
                rw [mul_comm (B.C1 + B.C2) B.C1, mul_mul_mul_comm B.C1 (B.C1 + B.C2) B.C3 B.C3]
                rw [mul_assoc (B.C1 * B.C3) ((B.C1 + B.C2) * B.C3) _]
              rw [hCore]
    rw [hNum]
    apply (eq_div_iff_mul_eq (mul_ne_zero hDenNe hTotNe)).mpr
    calc
      (((B.C1 + B.C2) * (B.C2 + B.C3)) * cap3TotalC B) *
        ((((B.C1 * B.C3) * (((B.C1 + B.C2) * B.C3) * sq (u - v3))) /
          ((B.C1 + B.C2) * (B.C2 + B.C3))) / cap3TotalC B)
        = ((B.C1 + B.C2) * (B.C2 + B.C3)) *
          (cap3TotalC B *
            ((((B.C1 * B.C3) * (((B.C1 + B.C2) * B.C3) * sq (u - v3))) /
              ((B.C1 + B.C2) * (B.C2 + B.C3))) / cap3TotalC B)) := by rw [mul_assoc]
      _ = ((B.C1 * B.C3) * (((B.C1 + B.C2) * B.C3) * sq (u - v3))) := by
          rw [mul_div_cancel_left _ hTotNe, mul_div_cancel_left _ hDenNe]

  have hFac2 := (m136_merged_state_free_energy_factorization B
    ((B.C1 * v1 + B.C2 * w) / (B.C1 + B.C2)) w v1 w hTotNe)
  have hGap12 : (B.C1 * v1 + B.C2 * w) / (B.C1 + B.C2) - w =
      (B.C1 * (v1 - w)) / (B.C1 + B.C2) := by
    apply (eq_div_iff_mul_eq h12ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h12ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have hStep12 : cap3TwoFreeE B (share12 B { v1 := v1, v2 := w, v3 := w }) =
      kappa123 B * cap3TwoFreeE B { v1 := v1, v2 := w, v3 := w } := by
    dsimp only [share12]
    rw [hFac2.1, hFac2.2, hGap12, m136_sq_div _ h12ne]
    dsimp only [kappa123]
    rw [m136_div_mul_div _ _ hDenNe hTotNe]
    have hNum : ((B.C1 + B.C2) * B.C3) * (sq (B.C1 * (v1 - w)) / sq (B.C1 + B.C2)) =
        ((B.C1 * B.C3) * ((B.C1 * (B.C2 + B.C3)) * sq (v1 - w))) /
          ((B.C1 + B.C2) * (B.C2 + B.C3)) := by
      apply (eq_div_iff_mul_eq hDenNe).mpr
      have hSq12 : (B.C1 + B.C2) * (B.C1 + B.C2) ≠ 0 := mul_ne_zero h12ne h12ne
      apply eq_of_mul_right_cancel h12ne
      dsimp only [sq]
      calc
        (((B.C1 + B.C2) * (B.C2 + B.C3)) *
          (((B.C1 + B.C2) * B.C3) *
            (((B.C1 * (v1 - w)) * (B.C1 * (v1 - w))) / ((B.C1 + B.C2) * (B.C1 + B.C2))))) * (B.C1 + B.C2)
          = ((B.C2 + B.C3) * B.C3) * ((B.C1 + B.C2) *
              (((B.C1 + B.C2) * (B.C1 + B.C2)) *
                (((B.C1 * (v1 - w)) * (B.C1 * (v1 - w))) / ((B.C1 + B.C2) * (B.C1 + B.C2))))) := by
              rw [mul_comm (B.C1 + B.C2) (B.C2 + B.C3)]
              rw [mul_mul_mul_comm (B.C2 + B.C3) (B.C1 + B.C2) ((B.C1 + B.C2) * B.C3) _]
              rw [mul_comm (B.C1 + B.C2) B.C3]
              rw [mul_assoc ((B.C2 + B.C3) * (B.C3 * (B.C1 + B.C2))) _ (B.C1 + B.C2)]
              rw [← mul_assoc (B.C2 + B.C3) B.C3 (B.C1 + B.C2)]
              rw [mul_assoc ((B.C2 + B.C3) * B.C3) (B.C1 + B.C2) _]
              have hInner : ∀ (S Q : F), (S * Q) * S = (S * S) * Q := by
                intro S Q
                rw [mul_comm (S * Q) S, ← mul_assoc S S Q]
              rw [hInner (B.C1 + B.C2) _]
        _ = ((B.C2 + B.C3) * B.C3) * ((B.C1 + B.C2) * ((B.C1 * (v1 - w)) * (B.C1 * (v1 - w)))) := by
              rw [mul_div_cancel_left _ hSq12]
        _ = ((B.C1 * B.C3) * ((B.C1 * (B.C2 + B.C3)) * ((v1 - w) * (v1 - w)))) * (B.C1 + B.C2) := by
              have hProd : (B.C1 * (v1 - w)) * (B.C1 * (v1 - w)) =
                  (B.C1 * B.C1) * ((v1 - w) * (v1 - w)) := by rw [mul_mul_mul_comm]
              rw [hProd]
              rw [mul_comm (B.C1 + B.C2) _, ← mul_assoc ((B.C2 + B.C3) * B.C3) _ (B.C1 + B.C2)]
              have hCore : ((B.C2 + B.C3) * B.C3) * ((B.C1 * B.C1) * ((v1 - w) * (v1 - w))) =
                  (B.C1 * B.C3) * ((B.C1 * (B.C2 + B.C3)) * ((v1 - w) * (v1 - w))) := by
                rw [← mul_assoc ((B.C2 + B.C3) * B.C3) (B.C1 * B.C1) _]
                rw [mul_mul_mul_comm (B.C2 + B.C3) B.C3 B.C1 B.C1]
                rw [mul_comm (B.C2 + B.C3) B.C1, mul_comm B.C3 B.C1]
                rw [mul_comm (B.C1 * (B.C2 + B.C3)) (B.C1 * B.C3)]
                rw [mul_assoc (B.C1 * B.C3) (B.C1 * (B.C2 + B.C3)) _]
              rw [hCore]
    rw [hNum]
    apply (eq_div_iff_mul_eq (mul_ne_zero hDenNe hTotNe)).mpr
    calc
      (((B.C1 + B.C2) * (B.C2 + B.C3)) * cap3TotalC B) *
        ((((B.C1 * B.C3) * ((B.C1 * (B.C2 + B.C3)) * sq (v1 - w))) /
          ((B.C1 + B.C2) * (B.C2 + B.C3))) / cap3TotalC B)
        = ((B.C1 + B.C2) * (B.C2 + B.C3)) *
          (cap3TotalC B *
            ((((B.C1 * B.C3) * ((B.C1 * (B.C2 + B.C3)) * sq (v1 - w))) /
              ((B.C1 + B.C2) * (B.C2 + B.C3))) / cap3TotalC B)) := by rw [mul_assoc]
      _ = ((B.C1 * B.C3) * ((B.C1 * (B.C2 + B.C3)) * sq (v1 - w))) := by
          rw [mul_div_cancel_left _ hTotNe, mul_div_cancel_left _ hDenNe]

  have hKapPos : (0 : F) < kappa123 B :=
    div_pos (m136_pos_mul_pos hC1 hC3) hDenPos
  have hOneSub : 1 - kappa123 B = (B.C2 * cap3TotalC B) / ((B.C1 + B.C2) * (B.C2 + B.C3)) := by
    dsimp only [kappa123, cap3TotalC]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    rw [mul_sub, mul_one, mul_div_cancel_left _ hDenNe]
    calc
      (B.C1 + B.C2) * (B.C2 + B.C3) - B.C1 * B.C3
        = (B.C1 * B.C2 + B.C1 * B.C3) + (B.C2 * B.C2 + B.C2 * B.C3) - B.C1 * B.C3 := by
            rw [add_mul, mul_add, mul_add]
      _ = (B.C1 * B.C2 + (B.C2 * B.C2 + B.C2 * B.C3)) + B.C1 * B.C3 - B.C1 * B.C3 := by
            rw [add_assoc (B.C1 * B.C2) (B.C1 * B.C3) _, add_comm (B.C1 * B.C3) _]
            rw [← add_assoc (B.C1 * B.C2) _ (B.C1 * B.C3)]
      _ = B.C1 * B.C2 + (B.C2 * B.C2 + B.C2 * B.C3) := by rw [add_sub_cancel]
      _ = B.C2 * ((B.C1 + B.C2) + B.C3) := by
            rw [mul_add B.C2 (B.C1 + B.C2) B.C3, mul_add B.C2 B.C1 B.C2]
            rw [mul_comm B.C2 B.C1, add_assoc]
  have hKapLtOne : kappa123 B < 1 := by
    apply lt_of_sub_pos
    rw [hOneSub]
    exact div_pos (m136_pos_mul_pos hC2 hTotPos) hDenPos
  exact ⟨hStep23, hStep12, hKapPos, hKapLtOne, hOneSub⟩

private theorem m136_sched_merged_and_charge {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s : Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    ∀ (k : Nat),
      cap3TotalQ B (schedA B k s) = cap3TotalQ B s ∧
      cap3TotalQ B (schedB B k s) = cap3TotalQ B s ∧
      (match isEvenStep k with
       | true => (schedA B k s).v1 = (schedA B k s).v2 ∧ (schedB B k s).v2 = (schedB B k s).v3
       | false => (schedA B k s).v2 = (schedA B k s).v3 ∧ (schedB B k s).v1 = (schedB B k s).v2)
  | 0 => by
      dsimp only [schedA, schedB, isEvenStep]
      have hBase := m136_emergent_pairwise_global_charge_and_joule_heat B s hC1 hC2 hC3
      exact ⟨hBase.1, hBase.2.1, ⟨rfl, rfl⟩⟩
  | Nat.succ k => by
      have ih := m136_sched_merged_and_charge B s hC1 hC2 hC3 k
      dsimp only [schedA, schedB, isEvenStep]
      cases isEvenStep k with
      | true =>
          dsimp only
          have hCA := (m136_emergent_pairwise_global_charge_and_joule_heat B (schedA B k s) hC1 hC2 hC3).2.1
          have hCB := (m136_emergent_pairwise_global_charge_and_joule_heat B (schedB B k s) hC1 hC2 hC3).1
          rw [ih.1] at hCA
          rw [ih.2.1] at hCB
          exact ⟨hCA, hCB, ⟨rfl, rfl⟩⟩
      | false =>
          dsimp only
          have hCA := (m136_emergent_pairwise_global_charge_and_joule_heat B (schedA B k s) hC1 hC2 hC3).1
          have hCB := (m136_emergent_pairwise_global_charge_and_joule_heat B (schedB B k s) hC1 hC2 hC3).2.1
          rw [ih.1] at hCA
          rw [ih.2.1] at hCB
          exact ⟨hCA, hCB, ⟨rfl, rfl⟩⟩

private theorem m136_sched_free_energy_step {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s : Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3)
    (k : Nat) :
    cap3TwoFreeE B (schedA B (Nat.succ k) s) = kappa123 B * cap3TwoFreeE B (schedA B k s) ∧
    cap3TwoFreeE B (schedB B (Nat.succ k) s) = kappa123 B * cap3TwoFreeE B (schedB B k s) := by
  have hShape := (m136_sched_merged_and_charge B s hC1 hC2 hC3 k).2.2
  dsimp only [schedA, schedB]
  cases hk : isEvenStep k with
  | true =>
      rw [hk] at hShape
      dsimp only at hShape ⊢
      have hAeq : schedA B k s = { v1 := (schedA B k s).v1, v2 := (schedA B k s).v1, v3 := (schedA B k s).v3 } := by
        cases hA : schedA B k s with
        | mk a1 a2 a3 =>
            rw [hA] at hShape
            dsimp only at hShape ⊢
            rw [hShape.1]
      have hBeq : schedB B k s = { v1 := (schedB B k s).v1, v2 := (schedB B k s).v2, v3 := (schedB B k s).v2 } := by
        cases hB : schedB B k s with
        | mk b1 b2 b3 =>
            rw [hB] at hShape
            dsimp only at hShape ⊢
            rw [hShape.2]
      have hCol := m136_one_step_spectral_collapse_contraction B
        (schedA B k s).v1 (schedA B k s).v3 (schedB B k s).v1 (schedB B k s).v2 hC1 hC2 hC3
      have h1 := hCol.1
      have h2 := hCol.2.1
      rw [← hAeq] at h1
      rw [← hBeq] at h2
      exact ⟨h1, h2⟩
  | false =>
      rw [hk] at hShape
      dsimp only at hShape ⊢
      have hAeq : schedA B k s = { v1 := (schedA B k s).v1, v2 := (schedA B k s).v2, v3 := (schedA B k s).v2 } := by
        cases hA : schedA B k s with
        | mk a1 a2 a3 =>
            rw [hA] at hShape
            dsimp only at hShape ⊢
            rw [hShape.1]
      have hBeq : schedB B k s = { v1 := (schedB B k s).v1, v2 := (schedB B k s).v1, v3 := (schedB B k s).v3 } := by
        cases hB : schedB B k s with
        | mk b1 b2 b3 =>
            rw [hB] at hShape
            dsimp only at hShape ⊢
            rw [hShape.2]
      have hCol := m136_one_step_spectral_collapse_contraction B
        (schedB B k s).v1 (schedB B k s).v3 (schedA B k s).v1 (schedA B k s).v2 hC1 hC2 hC3
      have h1 := hCol.2.1
      have h2 := hCol.1
      rw [← hAeq] at h1
      rw [← hBeq] at h2
      exact ⟨h1, h2⟩

-- ============================================================================
-- THEOREM 5: ALL-HORIZON NON-COMMUTATIVE GREEDY ENERGY COMMUTATOR
-- ============================================================================
theorem m136_all_horizon_noncommutative_energy_commutator {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s : Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    ∀ (k : Nat),
      cap3TwoE B (schedA B k s) - cap3TwoE B (schedB B k s) =
        -(powF (kappa123 B) k * (twoHeat12 B s - twoHeat23 B s)) := by
  have hDiffFree : ∀ (k : Nat),
      cap3TwoE B (schedA B k s) - cap3TwoE B (schedB B k s) =
        cap3TwoFreeE B (schedA B k s) - cap3TwoFreeE B (schedB B k s) := by
    intro k
    have hQ := m136_sched_merged_and_charge B s hC1 hC2 hC3 k
    dsimp only [cap3TwoFreeE]
    rw [hQ.1, hQ.2.1]
    have hSubCommon : ∀ (X Y Z : F), (X - Z) - (Y - Z) = X - Y := by
      intro X Y Z
      rw [sub_eq_add_neg (X - Z) (Y - Z), sub_eq_add_neg X Z, sub_eq_add_neg Y Z]
      rw [neg_add, neg_neg, add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg]
    rw [hSubCommon]
  have hFreeComm : ∀ (k : Nat),
      cap3TwoFreeE B (schedA B k s) - cap3TwoFreeE B (schedB B k s) =
        -(powF (kappa123 B) k * (twoHeat12 B s - twoHeat23 B s)) := by
    intro k
    induction k with
    | zero =>
        rw [← hDiffFree 0]
        dsimp only [schedA, schedB, powF]
        rw [one_mul]
        have hJ := m136_emergent_pairwise_global_charge_and_joule_heat B s hC1 hC2 hC3
        have hEA : cap3TwoE B (share12 B s) = cap3TwoE B s - twoHeat12 B s := by
          calc
            cap3TwoE B (share12 B s)
              = cap3TwoE B s - (cap3TwoE B s - cap3TwoE B (share12 B s)) := by
                  rw [sub_eq_add_neg (cap3TwoE B s) (cap3TwoE B s - _)]
                  rw [sub_eq_add_neg (cap3TwoE B s) (cap3TwoE B (share12 B s)), neg_add, neg_neg]
                  rw [← add_assoc, add_neg_cancel, zero_add]
            _ = cap3TwoE B s - twoHeat12 B s := by rw [hJ.2.2.1]
        have hEB : cap3TwoE B (share23 B s) = cap3TwoE B s - twoHeat23 B s := by
          calc
            cap3TwoE B (share23 B s)
              = cap3TwoE B s - (cap3TwoE B s - cap3TwoE B (share23 B s)) := by
                  rw [sub_eq_add_neg (cap3TwoE B s) (cap3TwoE B s - _)]
                  rw [sub_eq_add_neg (cap3TwoE B s) (cap3TwoE B (share23 B s)), neg_add, neg_neg]
                  rw [← add_assoc, add_neg_cancel, zero_add]
            _ = cap3TwoE B s - twoHeat23 B s := by rw [hJ.2.2.2.1]
        rw [hEA, hEB]
        rw [sub_eq_add_neg (cap3TwoE B s - twoHeat12 B s) (cap3TwoE B s - twoHeat23 B s)]
        rw [sub_eq_add_neg (cap3TwoE B s) (twoHeat12 B s), sub_eq_add_neg (cap3TwoE B s) (twoHeat23 B s)]
        rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add]
        rw [add_comm, ← sub_eq_add_neg, ← neg_sub (twoHeat12 B s) (twoHeat23 B s)]
    | succ k ih =>
        have hStep := m136_sched_free_energy_step B s hC1 hC2 hC3 k
        rw [hStep.1, hStep.2, ← mul_sub, ih]
        dsimp only [powF]
        rw [mul_neg, mul_assoc]
  intro k
  rw [hDiffFree k, hFreeComm k]

-- ============================================================================
-- THEOREM 6: ZERO HORIZON CROSSOVER — GREEDY FIRST STEP STRICTLY WINS GLOBALLY
-- ============================================================================
theorem m136_greedy_first_strictly_dominates_all_horizons {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s : Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3)
    (hGreedy : twoHeat12 B s < twoHeat23 B s)
    (k : Nat) :
    cap3TwoE B (schedB B k s) < cap3TwoE B (schedA B k s) ∧
    (cap3TwoE B s - cap3TwoE B (schedA B k s)) < (cap3TwoE B s - cap3TwoE B (schedB B k s)) := by
  have hComm := m136_all_horizon_noncommutative_energy_commutator B s hC1 hC2 hC3 k
  have hKapPos := (m136_one_step_spectral_collapse_contraction B 0 0 0 0 hC1 hC2 hC3).2.2.1
  have hPowPos : (0 : F) < powF (kappa123 B) k := m136_powF_pos hKapPos k
  have hHeatDiffPos : (0 : F) < twoHeat23 B s - twoHeat12 B s := sub_pos_of_lt hGreedy
  have hRhs : -(powF (kappa123 B) k * (twoHeat12 B s - twoHeat23 B s)) =
      powF (kappa123 B) k * (twoHeat23 B s - twoHeat12 B s) := by
    rw [← mul_neg, neg_sub]
  have hEDiffPos : (0 : F) < cap3TwoE B (schedA B k s) - cap3TwoE B (schedB B k s) := by
    rw [hComm, hRhs]
    exact m136_pos_mul_pos hPowPos hHeatDiffPos
  have hELt : cap3TwoE B (schedB B k s) < cap3TwoE B (schedA B k s) := lt_of_sub_pos hEDiffPos
  have hLossDiff : (cap3TwoE B s - cap3TwoE B (schedB B k s)) -
      (cap3TwoE B s - cap3TwoE B (schedA B k s)) =
      cap3TwoE B (schedA B k s) - cap3TwoE B (schedB B k s) := by
    rw [sub_eq_add_neg (cap3TwoE B s - cap3TwoE B (schedB B k s)) _]
    rw [sub_eq_add_neg (cap3TwoE B s) (cap3TwoE B (schedB B k s))]
    rw [sub_eq_add_neg (cap3TwoE B s) (cap3TwoE B (schedA B k s))]
    rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add]
    rw [add_comm, ← sub_eq_add_neg]
  have hLossLt : (cap3TwoE B s - cap3TwoE B (schedA B k s)) <
      (cap3TwoE B s - cap3TwoE B (schedB B k s)) := by
    apply lt_of_sub_pos
    rw [hLossDiff]
    exact hEDiffPos
  exact ⟨hELt, hLossLt⟩

private theorem m136_merged_pair_two_step_contraction {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (uA zA xB wB : F)
    (h12ne : B.C1 + B.C2 ≠ 0) (h23ne : B.C2 + B.C3 ≠ 0)
    (hQ : cap3TotalQ B { v1 := uA, v2 := uA, v3 := zA } =
          cap3TotalQ B { v1 := xB, v2 := wB, v3 := wB }) :
    let A2 := share12 B (share23 B { v1 := uA, v2 := uA, v3 := zA })
    let B2 := share23 B (share12 B { v1 := xB, v2 := wB, v3 := wB })
    A2.v1 - B2.v1 = kappa123 B * (uA - xB) ∧
    A2.v2 - B2.v2 = kappa123 B * (uA - wB) ∧
    A2.v3 - B2.v3 = kappa123 B * (zA - wB) := by
  dsimp only [cap3TotalQ] at hQ
  have hDenNe : (B.C1 + B.C2) * (B.C2 + B.C3) ≠ 0 := mul_ne_zero h12ne h23ne
  have hKapClear : ∀ (diff : F),
      (kappa123 B * diff) * ((B.C1 + B.C2) * (B.C2 + B.C3)) = (B.C1 * B.C3) * diff := by
    intro diff
    dsimp only [kappa123]
    rw [mul_comm _ diff, mul_assoc diff _ _, div_mul_cancel _ hDenNe, mul_comm]

  have hSub23A : B.C2 * uA + B.C3 * zA = ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C1 * uA := by
    calc
      B.C2 * uA + B.C3 * zA
        = ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C1 * uA := by
            rw [add_comm (B.C1 * uA) (B.C2 * uA), add_assoc (B.C2 * uA) (B.C1 * uA) (B.C3 * zA)]
            rw [add_comm (B.C1 * uA) (B.C3 * zA), ← add_assoc, add_sub_cancel]
      _ = ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C1 * uA := by rw [hQ]
  let wA := (B.C2 * uA + B.C3 * zA) / (B.C2 + B.C3)
  let uB := (B.C1 * xB + B.C2 * wB) / (B.C1 + B.C2)
  have hwA_mul : (B.C2 + B.C3) * wA = ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C1 * uA := by
    dsimp only [wA]
    rw [mul_div_cancel_left _ h23ne, hSub23A]
  have huB_mul : (B.C1 + B.C2) * uB = B.C1 * xB + B.C2 * wB := by
    dsimp only [uB]
    rw [mul_div_cancel_left _ h12ne]

  have hComp1 : (B.C1 * uA + B.C2 * wA) / (B.C1 + B.C2) - uB = kappa123 B * (uA - xB) := by
    apply eq_of_mul_right_cancel hDenNe
    rw [hKapClear (uA - xB), sub_mul]
    have hL1 : ((B.C1 * uA + B.C2 * wA) / (B.C1 + B.C2)) * ((B.C1 + B.C2) * (B.C2 + B.C3)) =
        (B.C2 + B.C3) * (B.C1 * uA) + B.C2 * ((B.C2 + B.C3) * wA) := by
      rw [← mul_assoc _ (B.C1 + B.C2) (B.C2 + B.C3), div_mul_cancel _ h12ne]
      rw [mul_comm _ (B.C2 + B.C3), mul_add]
      rw [mul_comm (B.C2 + B.C3) (B.C2 * wA), mul_assoc B.C2 wA (B.C2 + B.C3)]
      rw [mul_comm wA (B.C2 + B.C3)]
    have hL2 : uB * ((B.C1 + B.C2) * (B.C2 + B.C3)) = (B.C2 + B.C3) * (B.C1 * xB + B.C2 * wB) := by
      rw [← mul_assoc uB (B.C1 + B.C2) (B.C2 + B.C3), mul_comm uB (B.C1 + B.C2), huB_mul, mul_comm]
    rw [hL1, hL2, hwA_mul]
    calc
      ((B.C2 + B.C3) * (B.C1 * uA) + B.C2 * (((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C1 * uA)) -
        (B.C2 + B.C3) * (B.C1 * xB + B.C2 * wB)
        = ((B.C2 * (B.C1 * uA) + B.C3 * (B.C1 * uA)) +
            (B.C2 * ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C2 * (B.C1 * uA))) -
          (B.C2 * (B.C1 * xB + B.C2 * wB) + B.C3 * (B.C1 * xB + B.C2 * wB)) := by
            rw [add_mul B.C2 B.C3 (B.C1 * uA), mul_sub B.C2 _ (B.C1 * uA)]
            rw [add_mul B.C2 B.C3 (B.C1 * xB + B.C2 * wB)]
      _ = (B.C3 * (B.C1 * uA) + B.C2 * ((B.C1 * xB + B.C2 * wB) + B.C3 * wB)) -
          (B.C2 * (B.C1 * xB + B.C2 * wB) + B.C3 * (B.C1 * xB + B.C2 * wB)) := by
            have hMid : (B.C2 * (B.C1 * uA) + B.C3 * (B.C1 * uA)) +
                (B.C2 * ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C2 * (B.C1 * uA)) =
                B.C3 * (B.C1 * uA) + B.C2 * ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) := by
              rw [add_comm (B.C2 * (B.C1 * uA)) (B.C3 * (B.C1 * uA))]
              rw [add_assoc (B.C3 * (B.C1 * uA)) (B.C2 * (B.C1 * uA)) _]
              rw [add_comm (B.C2 * (B.C1 * uA)) _, sub_add_cancel]
            rw [hMid]
      _ = (B.C3 * (B.C1 * uA) + (B.C2 * (B.C1 * xB + B.C2 * wB) + B.C2 * (B.C3 * wB))) -
          (B.C2 * (B.C1 * xB + B.C2 * wB) + (B.C3 * (B.C1 * xB) + B.C3 * (B.C2 * wB))) := by
            rw [mul_add B.C2 (B.C1 * xB + B.C2 * wB) (B.C3 * wB)]
            rw [mul_add B.C3 (B.C1 * xB) (B.C2 * wB)]
      _ = B.C3 * (B.C1 * uA) - B.C3 * (B.C1 * xB) := by
            have hSwap : B.C2 * (B.C3 * wB) = B.C3 * (B.C2 * wB) := by
              rw [← mul_assoc, ← mul_assoc, mul_comm B.C2 B.C3]
            rw [hSwap]
            rw [add_comm (B.C3 * (B.C1 * xB)) (B.C3 * (B.C2 * wB))]
            rw [← add_assoc (B.C2 * (B.C1 * xB + B.C2 * wB)) (B.C3 * (B.C2 * wB)) (B.C3 * (B.C1 * xB))]
            rw [add_comm (B.C2 * (B.C1 * xB + B.C2 * wB) + B.C3 * (B.C2 * wB)) (B.C3 * (B.C1 * xB))]
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (B.C1 * B.C3) * (uA - xB) := by
            rw [← mul_sub B.C3 (B.C1 * uA) (B.C1 * xB), ← mul_sub B.C1 uA xB, ← mul_assoc B.C3 B.C1 (uA - xB), mul_comm B.C3 B.C1]

  have hComp2 : (B.C1 * uA + B.C2 * wA) / (B.C1 + B.C2) -
      (B.C2 * uB + B.C3 * wB) / (B.C2 + B.C3) = kappa123 B * (uA - wB) := by
    apply eq_of_mul_right_cancel hDenNe
    rw [hKapClear (uA - wB), sub_mul]
    have hL1 : ((B.C1 * uA + B.C2 * wA) / (B.C1 + B.C2)) * ((B.C1 + B.C2) * (B.C2 + B.C3)) =
        (B.C2 + B.C3) * (B.C1 * uA) + B.C2 * ((B.C2 + B.C3) * wA) := by
      rw [← mul_assoc _ (B.C1 + B.C2) (B.C2 + B.C3), div_mul_cancel _ h12ne]
      rw [mul_comm _ (B.C2 + B.C3), mul_add]
      rw [mul_comm (B.C2 + B.C3) (B.C2 * wA), mul_assoc B.C2 wA (B.C2 + B.C3)]
      rw [mul_comm wA (B.C2 + B.C3)]
    have hL2 : ((B.C2 * uB + B.C3 * wB) / (B.C2 + B.C3)) * ((B.C1 + B.C2) * (B.C2 + B.C3)) =
        B.C2 * ((B.C1 + B.C2) * uB) + (B.C1 + B.C2) * (B.C3 * wB) := by
      rw [mul_comm (B.C1 + B.C2) (B.C2 + B.C3)]
      rw [← mul_assoc _ (B.C2 + B.C3) (B.C1 + B.C2), div_mul_cancel _ h23ne]
      rw [mul_comm _ (B.C1 + B.C2), mul_add]
      rw [mul_comm (B.C1 + B.C2) (B.C2 * uB), mul_assoc B.C2 uB (B.C1 + B.C2)]
      rw [mul_comm uB (B.C1 + B.C2)]
    rw [hL1, hL2, hwA_mul, huB_mul]
    calc
      ((B.C2 + B.C3) * (B.C1 * uA) + B.C2 * (((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C1 * uA)) -
        (B.C2 * (B.C1 * xB + B.C2 * wB) + (B.C1 + B.C2) * (B.C3 * wB))
        = (B.C3 * (B.C1 * uA) + (B.C2 * (B.C1 * xB + B.C2 * wB) + B.C2 * (B.C3 * wB))) -
          ((B.C2 * (B.C1 * xB + B.C2 * wB) + B.C2 * (B.C3 * wB)) + B.C1 * (B.C3 * wB)) := by
            rw [add_mul B.C2 B.C3 (B.C1 * uA), mul_sub B.C2 _ (B.C1 * uA)]
            have hMid : (B.C2 * (B.C1 * uA) + B.C3 * (B.C1 * uA)) +
                (B.C2 * ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C2 * (B.C1 * uA)) =
                B.C3 * (B.C1 * uA) + B.C2 * ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) := by
              rw [add_comm (B.C2 * (B.C1 * uA)) (B.C3 * (B.C1 * uA))]
              rw [add_assoc (B.C3 * (B.C1 * uA)) (B.C2 * (B.C1 * uA)) _]
              rw [add_comm (B.C2 * (B.C1 * uA)) _, sub_add_cancel]
            rw [hMid, mul_add B.C2 (B.C1 * xB + B.C2 * wB) (B.C3 * wB)]
            rw [add_mul B.C1 B.C2 (B.C3 * wB), add_comm (B.C1 * (B.C3 * wB)) (B.C2 * (B.C3 * wB))]
            rw [← add_assoc (B.C2 * (B.C1 * xB + B.C2 * wB)) (B.C2 * (B.C3 * wB)) (B.C1 * (B.C3 * wB))]
      _ = B.C3 * (B.C1 * uA) - B.C1 * (B.C3 * wB) := by
            rw [add_comm (B.C2 * (B.C1 * xB + B.C2 * wB) + B.C2 * (B.C3 * wB)) (B.C1 * (B.C3 * wB))]
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (B.C1 * B.C3) * (uA - wB) := by
            have h1 : B.C3 * (B.C1 * uA) = (B.C1 * B.C3) * uA := by
              rw [← mul_assoc, mul_comm B.C3 B.C1]
            have h2 : B.C1 * (B.C3 * wB) = (B.C1 * B.C3) * wB := by rw [← mul_assoc]
            rw [h1, h2, ← mul_sub]

  have hSub12B : B.C1 * xB + B.C2 * wB = ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C3 * wB := by
    calc
      B.C1 * xB + B.C2 * wB
        = ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C3 * wB := by rw [add_sub_cancel]
      _ = ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C3 * wB := by rw [← hQ]
  have hwA_direct : (B.C2 + B.C3) * wA = B.C2 * uA + B.C3 * zA := by
    dsimp only [wA]
    rw [mul_div_cancel_left _ h23ne]
  have huB_alt : (B.C1 + B.C2) * uB = ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C3 * wB := by
    rw [huB_mul, hSub12B]
  have hComp3 : wA - (B.C2 * uB + B.C3 * wB) / (B.C2 + B.C3) = kappa123 B * (zA - wB) := by
    apply eq_of_mul_right_cancel hDenNe
    rw [hKapClear (zA - wB), sub_mul]
    have hL1 : wA * ((B.C1 + B.C2) * (B.C2 + B.C3)) = (B.C1 + B.C2) * (B.C2 * uA + B.C3 * zA) := by
      rw [mul_comm (B.C1 + B.C2) (B.C2 + B.C3), ← mul_assoc wA (B.C2 + B.C3) (B.C1 + B.C2)]
      rw [mul_comm wA (B.C2 + B.C3), hwA_direct, mul_comm]
    have hL2 : ((B.C2 * uB + B.C3 * wB) / (B.C2 + B.C3)) * ((B.C1 + B.C2) * (B.C2 + B.C3)) =
        B.C2 * ((B.C1 + B.C2) * uB) + (B.C1 + B.C2) * (B.C3 * wB) := by
      rw [mul_comm (B.C1 + B.C2) (B.C2 + B.C3)]
      rw [← mul_assoc _ (B.C2 + B.C3) (B.C1 + B.C2), div_mul_cancel _ h23ne]
      rw [mul_comm _ (B.C1 + B.C2), mul_add]
      rw [mul_comm (B.C1 + B.C2) (B.C2 * uB), mul_assoc B.C2 uB (B.C1 + B.C2)]
      rw [mul_comm uB (B.C1 + B.C2)]
    rw [hL1, hL2, huB_alt]
    calc
      (B.C1 + B.C2) * (B.C2 * uA + B.C3 * zA) -
        (B.C2 * (((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C3 * wB) + (B.C1 + B.C2) * (B.C3 * wB))
        = (B.C1 * (B.C2 * uA + B.C3 * zA) + B.C2 * (B.C2 * uA + B.C3 * zA)) -
          ((B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C2 * (B.C3 * wB)) +
            (B.C1 * (B.C3 * wB) + B.C2 * (B.C3 * wB))) := by
            rw [add_mul B.C1 B.C2 (B.C2 * uA + B.C3 * zA)]
            rw [mul_sub B.C2 _ (B.C3 * wB), add_mul B.C1 B.C2 (B.C3 * wB)]
      _ = ((B.C1 * (B.C2 * uA) + B.C1 * (B.C3 * zA)) + (B.C2 * (B.C2 * uA) + B.C2 * (B.C3 * zA))) -
          (B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) + B.C1 * (B.C3 * wB)) := by
            rw [mul_add B.C1 (B.C2 * uA) (B.C3 * zA), mul_add B.C2 (B.C2 * uA) (B.C3 * zA)]
            have hSubAdd : (B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C2 * (B.C3 * wB)) +
                (B.C1 * (B.C3 * wB) + B.C2 * (B.C3 * wB)) =
                B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) + B.C1 * (B.C3 * wB) := by
              rw [add_comm (B.C1 * (B.C3 * wB)) (B.C2 * (B.C3 * wB))]
              rw [← add_assoc _ (B.C2 * (B.C3 * wB)) (B.C1 * (B.C3 * wB)), sub_add_cancel]
            rw [hSubAdd]
      _ = (B.C1 * (B.C3 * zA) + B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA)) -
          (B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) + B.C1 * (B.C3 * wB)) := by
            have hRearr : (B.C1 * (B.C2 * uA) + B.C1 * (B.C3 * zA)) +
                (B.C2 * (B.C2 * uA) + B.C2 * (B.C3 * zA)) =
                B.C1 * (B.C3 * zA) + B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) := by
              have hC1C2 : B.C1 * (B.C2 * uA) = B.C2 * (B.C1 * uA) := by
                rw [← mul_assoc, ← mul_assoc, mul_comm B.C1 B.C2]
              rw [hC1C2, mul_add B.C2 (B.C1 * uA + B.C2 * uA) (B.C3 * zA), mul_add B.C2 (B.C1 * uA) (B.C2 * uA)]
              rw [add_comm (B.C2 * (B.C1 * uA)) (B.C1 * (B.C3 * zA))]
              rw [add_assoc (B.C1 * (B.C3 * zA)) (B.C2 * (B.C1 * uA)) _]
              rw [← add_assoc (B.C2 * (B.C1 * uA)) (B.C2 * (B.C2 * uA)) (B.C2 * (B.C3 * zA))]
            rw [hRearr]
      _ = B.C1 * (B.C3 * zA) - B.C1 * (B.C3 * wB) := by
            rw [add_comm (B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA)) (B.C1 * (B.C3 * wB))]
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (B.C1 * B.C3) * (zA - wB) := by
            rw [← mul_assoc, ← mul_assoc, ← mul_sub]
  dsimp only [share12, share23]
  exact ⟨hComp1, hComp2, hComp3⟩

-- ============================================================================
-- THEOREM 7: DISSIPATIVE ARTIN BRAID TWO-STEP VOLTAGE ANOMALY RECURRENCE
-- ============================================================================
theorem m136_dissipative_artin_braid_two_step_voltage_recurrence {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s : Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3)
    (k : Nat) :
    (schedA B (Nat.succ (Nat.succ k)) s).v1 - (schedB B (Nat.succ (Nat.succ k)) s).v1 =
      kappa123 B * ((schedA B k s).v1 - (schedB B k s).v1) ∧
    (schedA B (Nat.succ (Nat.succ k)) s).v2 - (schedB B (Nat.succ (Nat.succ k)) s).v2 =
      kappa123 B * ((schedA B k s).v2 - (schedB B k s).v2) ∧
    (schedA B (Nat.succ (Nat.succ k)) s).v3 - (schedB B (Nat.succ (Nat.succ k)) s).v3 =
      kappa123 B * ((schedA B k s).v3 - (schedB B k s).v3) := by
  have h12ne : B.C1 + B.C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt (add_pos hC2 hC3)
  have hInv := m136_sched_merged_and_charge B s hC1 hC2 hC3 k
  have hQeq : cap3TotalQ B (schedA B k s) = cap3TotalQ B (schedB B k s) := by
    rw [hInv.1, hInv.2.1]
  have hShape := hInv.2.2
  dsimp only [schedA, schedB, isEvenStep]
  cases hk : isEvenStep k with
  | true =>
      rw [hk] at hShape
      dsimp only at hShape ⊢
      have hAeq : schedA B k s = { v1 := (schedA B k s).v1, v2 := (schedA B k s).v1, v3 := (schedA B k s).v3 } := by
        cases hA : schedA B k s with
        | mk a1 a2 a3 =>
            rw [hA] at hShape
            dsimp only at hShape ⊢
            rw [hShape.1]
      have hBeq : schedB B k s = { v1 := (schedB B k s).v1, v2 := (schedB B k s).v2, v3 := (schedB B k s).v2 } := by
        cases hB : schedB B k s with
        | mk b1 b2 b3 =>
            rw [hB] at hShape
            dsimp only at hShape ⊢
            rw [hShape.2]
      have hQsub : cap3TotalQ B { v1 := (schedA B k s).v1, v2 := (schedA B k s).v1, v3 := (schedA B k s).v3 } =
          cap3TotalQ B { v1 := (schedB B k s).v1, v2 := (schedB B k s).v2, v3 := (schedB B k s).v2 } := by
        rw [← hAeq, ← hBeq, hQeq]
      have hRes := m136_merged_pair_two_step_contraction B
        (schedA B k s).v1 (schedA B k s).v3 (schedB B k s).v1 (schedB B k s).v2 h12ne h23ne hQsub
      rw [← hAeq, ← hBeq] at hRes
      have hR1 := hRes.1
      have hR2 := hRes.2.1
      have hR3 := hRes.2.2
      rw [hShape.1] at hR2
      rw [hShape.2] at hR3
      exact ⟨hR1, hR2, hR3⟩
  | false =>
      rw [hk] at hShape
      dsimp only at hShape ⊢
      have hAeq : schedA B k s = { v1 := (schedA B k s).v1, v2 := (schedA B k s).v2, v3 := (schedA B k s).v2 } := by
        cases hA : schedA B k s with
        | mk a1 a2 a3 =>
            rw [hA] at hShape
            dsimp only at hShape ⊢
            rw [hShape.1]
      have hBeq : schedB B k s = { v1 := (schedB B k s).v1, v2 := (schedB B k s).v1, v3 := (schedB B k s).v3 } := by
        cases hB : schedB B k s with
        | mk b1 b2 b3 =>
            rw [hB] at hShape
            dsimp only at hShape ⊢
            rw [hShape.2]
      have hQsub : cap3TotalQ B { v1 := (schedB B k s).v1, v2 := (schedB B k s).v1, v3 := (schedB B k s).v3 } =
          cap3TotalQ B { v1 := (schedA B k s).v1, v2 := (schedA B k s).v2, v3 := (schedA B k s).v2 } := by
        rw [← hBeq, ← hAeq, hQeq]
      have hRes := m136_merged_pair_two_step_contraction B
        (schedB B k s).v1 (schedB B k s).v3 (schedA B k s).v1 (schedA B k s).v2 h12ne h23ne hQsub
      rw [← hBeq, ← hAeq] at hRes
      have hNegFlip : ∀ (X Y K U V : F), Y - X = K * (V - U) → X - Y = K * (U - V) := by
        intro X Y K U V h
        calc
          X - Y = -(Y - X) := by rw [neg_sub]
          _ = -(K * (V - U)) := by rw [h]
          _ = K * (-(V - U)) := by rw [← mul_neg]
          _ = K * (U - V) := by rw [neg_sub]
      have hR1 := hNegFlip _ _ _ _ _ hRes.1
      have hR2 := hNegFlip _ _ _ _ _ hRes.2.1
      have hR3 := hNegFlip _ _ _ _ _ hRes.2.2
      rw [hShape.2] at hR2
      rw [hShape.1] at hR3
      exact ⟨hR1, hR2, hR3⟩

-- ============================================================================
-- THEOREM 8: ARTIN BRAID ISO-DISSIPATIVE CONE CHARACTERIZATION (IFF)
-- ============================================================================
theorem m136_artin_braid_iso_dissipative_cone_iff {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s : Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    cap3TwoE B (share12 B (share23 B (share12 B s))) =
      cap3TwoE B (share23 B (share12 B (share23 B s))) ↔
    twoHeat12 B s = twoHeat23 B s := by
  have hComm := m136_all_horizon_noncommutative_energy_commutator B s hC1 hC2 hC3 2
  dsimp only [schedA, schedB, isEvenStep] at hComm
  have hKapPos := (m136_one_step_spectral_collapse_contraction B 0 0 0 0 hC1 hC2 hC3).2.2.1
  have hPowNe : powF (kappa123 B) 2 ≠ 0 := ne_of_gt (m136_powF_pos hKapPos 2)
  constructor
  · intro hEq
    have hZero : cap3TwoE B (share12 B (share23 B (share12 B s))) -
        cap3TwoE B (share23 B (share12 B (share23 B s))) = 0 :=
      sub_eq_zero_iff.mpr hEq
    rw [hComm] at hZero
    have hProdZero : powF (kappa123 B) 2 * (twoHeat12 B s - twoHeat23 B s) = 0 :=
      eq_zero_of_neg_eq_zero hZero
    have hDiffZero : twoHeat12 B s - twoHeat23 B s = 0 := by
      apply eq_of_mul_right_cancel hPowNe
      rw [mul_comm, hProdZero, zero_mul]
    exact sub_eq_zero_iff.mp hDiffZero
  · intro hHeatEq
    apply sub_eq_zero_iff.mp
    rw [hComm, sub_eq_zero_iff.mpr hHeatEq, mul_zero, neg_zero]

-- Clean 4-sample structural equalities keeping `bridgeU1..bridgeU4` opaque
private theorem m136_bridge_sample_relations {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s : Cap3State F) :
    bridgeU2 B s = (B.C2 * bridgeU1 B s + B.C3 * s.v3) / (B.C2 + B.C3) ∧
    bridgeU3 B s = (B.C1 * bridgeU1 B s + B.C2 * bridgeU2 B s) / (B.C1 + B.C2) ∧
    bridgeU4 B s = (B.C2 * bridgeU3 B s + B.C3 * bridgeU2 B s) / (B.C2 + B.C3) := by
  exact ⟨rfl, rfl, rfl⟩

private theorem m136_bridge_diff_identities {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s : Cap3State F)
    (h12ne : B.C1 + B.C2 ≠ 0) (h23ne : B.C2 + B.C3 ≠ 0) :
    bridgeU3 B s - bridgeU2 B s = (B.C1 * (bridgeU1 B s - bridgeU2 B s)) / (B.C1 + B.C2) ∧
    bridgeU1 B s - bridgeU3 B s = (B.C2 * (bridgeU1 B s - bridgeU2 B s)) / (B.C1 + B.C2) ∧
    bridgeU3 B s - bridgeU4 B s = (B.C3 * (bridgeU3 B s - bridgeU2 B s)) / (B.C2 + B.C3) ∧
    bridgeU4 B s - bridgeU2 B s = (B.C2 * (bridgeU3 B s - bridgeU2 B s)) / (B.C2 + B.C3) := by
  have hRel := m136_bridge_sample_relations B s
  have h32 : bridgeU3 B s - bridgeU2 B s = (B.C1 * (bridgeU1 B s - bridgeU2 B s)) / (B.C1 + B.C2) := by
    rw [hRel.2.1]
    apply (eq_div_iff_mul_eq h12ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h12ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have h13 : bridgeU1 B s - bridgeU3 B s = (B.C2 * (bridgeU1 B s - bridgeU2 B s)) / (B.C1 + B.C2) := by
    rw [hRel.2.1]
    apply (eq_div_iff_mul_eq h12ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h12ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have h34 : bridgeU3 B s - bridgeU4 B s = (B.C3 * (bridgeU3 B s - bridgeU2 B s)) / (B.C2 + B.C3) := by
    rw [hRel.2.2]
    apply (eq_div_iff_mul_eq h23ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h23ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have h42 : bridgeU4 B s - bridgeU2 B s = (B.C2 * (bridgeU3 B s - bridgeU2 B s)) / (B.C2 + B.C3) := by
    rw [hRel.2.2]
    apply (eq_div_iff_mul_eq h23ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h23ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
  exact ⟨h32, h13, h34, h42⟩

-- ============================================================================
-- THEOREMS 9, 10 & 11: SINGLE-PIN 4-SAMPLE BLIND METROLOGY & HANKEL PREDICTOR
-- ============================================================================
theorem m136_single_pin_four_sample_blind_capacitance_reconstruction {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s : Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3)
    (hu12 : bridgeU1 B s ≠ bridgeU2 B s) :
    bridgeU1 B s - bridgeU3 B s ≠ 0 ∧
    bridgeU4 B s - bridgeU2 B s ≠ 0 ∧
    B.C2 * ((bridgeU3 B s - bridgeU2 B s) / (bridgeU1 B s - bridgeU3 B s)) = B.C1 ∧
    B.C2 * ((bridgeU3 B s - bridgeU4 B s) / (bridgeU4 B s - bridgeU2 B s)) = B.C3 := by
  have h12ne : B.C1 + B.C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt (add_pos hC2 hC3)
  have hC1ne : B.C1 ≠ 0 := ne_of_gt hC1
  have hC2ne : B.C2 ≠ 0 := ne_of_gt hC2
  have hd12 : bridgeU1 B s - bridgeU2 B s ≠ 0 := fun h => hu12 (sub_eq_zero_iff.mp h)
  have hD := m136_bridge_diff_identities B s h12ne h23ne

  have hNe13 : bridgeU1 B s - bridgeU3 B s ≠ 0 := by
    intro h0
    have hMul0 : B.C2 * (bridgeU1 B s - bridgeU2 B s) = 0 := by
      calc
        B.C2 * (bridgeU1 B s - bridgeU2 B s)
          = (B.C1 + B.C2) * ((B.C2 * (bridgeU1 B s - bridgeU2 B s)) / (B.C1 + B.C2)) := by
              rw [mul_div_cancel_left _ h12ne]
        _ = (B.C1 + B.C2) * (bridgeU1 B s - bridgeU3 B s) := by rw [← hD.2.1]
        _ = (B.C1 + B.C2) * 0 := by rw [h0]
        _ = 0 := by rw [mul_zero]
    have hd0 : bridgeU1 B s - bridgeU2 B s = 0 := by
      apply eq_of_mul_right_cancel hC2ne
      rw [mul_comm, hMul0, zero_mul]
    exact hd12 hd0

  have hd32 : bridgeU3 B s - bridgeU2 B s ≠ 0 := by
    intro h0
    have hMul0 : B.C1 * (bridgeU1 B s - bridgeU2 B s) = 0 := by
      calc
        B.C1 * (bridgeU1 B s - bridgeU2 B s)
          = (B.C1 + B.C2) * ((B.C1 * (bridgeU1 B s - bridgeU2 B s)) / (B.C1 + B.C2)) := by
              rw [mul_div_cancel_left _ h12ne]
        _ = (B.C1 + B.C2) * (bridgeU3 B s - bridgeU2 B s) := by rw [← hD.1]
        _ = (B.C1 + B.C2) * 0 := by rw [h0]
        _ = 0 := by rw [mul_zero]
    have hd0 : bridgeU1 B s - bridgeU2 B s = 0 := by
      apply eq_of_mul_right_cancel hC1ne
      rw [mul_comm, hMul0, zero_mul]
    exact hd12 hd0

  have hNe42 : bridgeU4 B s - bridgeU2 B s ≠ 0 := by
    intro h0
    have hMul0 : B.C2 * (bridgeU3 B s - bridgeU2 B s) = 0 := by
      calc
        B.C2 * (bridgeU3 B s - bridgeU2 B s)
          = (B.C2 + B.C3) * ((B.C2 * (bridgeU3 B s - bridgeU2 B s)) / (B.C2 + B.C3)) := by
              rw [mul_div_cancel_left _ h23ne]
        _ = (B.C2 + B.C3) * (bridgeU4 B s - bridgeU2 B s) := by rw [← hD.2.2.2]
        _ = (B.C2 + B.C3) * 0 := by rw [h0]
        _ = 0 := by rw [mul_zero]
    have hd0 : bridgeU3 B s - bridgeU2 B s = 0 := by
      apply eq_of_mul_right_cancel hC2ne
      rw [mul_comm, hMul0, zero_mul]
    exact hd32 hd0

  have hEstC1 : B.C2 * ((bridgeU3 B s - bridgeU2 B s) / (bridgeU1 B s - bridgeU3 B s)) = B.C1 := by
    rw [m136_mul_div_assoc]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hNe13).mpr
    apply eq_of_mul_right_cancel h12ne
    calc
      ((bridgeU1 B s - bridgeU3 B s) * B.C1) * (B.C1 + B.C2)
        = B.C1 * ((B.C1 + B.C2) * (bridgeU1 B s - bridgeU3 B s)) := by
            rw [mul_comm (bridgeU1 B s - bridgeU3 B s) B.C1]
            rw [mul_assoc B.C1 (bridgeU1 B s - bridgeU3 B s) (B.C1 + B.C2)]
            rw [mul_comm (bridgeU1 B s - bridgeU3 B s) (B.C1 + B.C2)]
      _ = B.C1 * (B.C2 * (bridgeU1 B s - bridgeU2 B s)) := by
            rw [hD.2.1, mul_div_cancel_left _ h12ne]
      _ = B.C2 * (B.C1 * (bridgeU1 B s - bridgeU2 B s)) := by
            rw [← mul_assoc, ← mul_assoc, mul_comm B.C1 B.C2]
      _ = B.C2 * ((B.C1 + B.C2) * (bridgeU3 B s - bridgeU2 B s)) := by
            rw [hD.1, mul_div_cancel_left _ h12ne]
      _ = (B.C2 * (bridgeU3 B s - bridgeU2 B s)) * (B.C1 + B.C2) := by
            rw [mul_comm (B.C1 + B.C2) (bridgeU3 B s - bridgeU2 B s), ← mul_assoc]

  have hEstC3 : B.C2 * ((bridgeU3 B s - bridgeU4 B s) / (bridgeU4 B s - bridgeU2 B s)) = B.C3 := by
    rw [m136_mul_div_assoc]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hNe42).mpr
    apply eq_of_mul_right_cancel h23ne
    calc
      ((bridgeU4 B s - bridgeU2 B s) * B.C3) * (B.C2 + B.C3)
        = B.C3 * ((B.C2 + B.C3) * (bridgeU4 B s - bridgeU2 B s)) := by
            rw [mul_comm (bridgeU4 B s - bridgeU2 B s) B.C3]
            rw [mul_assoc B.C3 (bridgeU4 B s - bridgeU2 B s) (B.C2 + B.C3)]
            rw [mul_comm (bridgeU4 B s - bridgeU2 B s) (B.C2 + B.C3)]
      _ = B.C3 * (B.C2 * (bridgeU3 B s - bridgeU2 B s)) := by
            rw [hD.2.2.2, mul_div_cancel_left _ h23ne]
      _ = B.C2 * (B.C3 * (bridgeU3 B s - bridgeU2 B s)) := by
            rw [← mul_assoc, ← mul_assoc, mul_comm B.C3 B.C2]
      _ = B.C2 * ((B.C2 + B.C3) * (bridgeU3 B s - bridgeU4 B s)) := by
            rw [hD.2.2.1, mul_div_cancel_left _ h23ne]
      _ = (B.C2 * (bridgeU3 B s - bridgeU4 B s)) * (B.C2 + B.C3) := by
            rw [mul_comm (B.C2 + B.C3) (bridgeU3 B s - bridgeU4 B s), ← mul_assoc]

  exact ⟨hNe13, hNe42, hEstC1, hEstC3⟩

theorem m136_single_pin_capacitance_free_contraction_and_hidden_v3 {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s : Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3)
    (hu12 : bridgeU1 B s ≠ bridgeU2 B s) :
    bridgeU3 B s - bridgeU4 B s ≠ 0 ∧
    (bridgeU3 B s - bridgeU4 B s) / (bridgeU1 B s - bridgeU2 B s) = kappa123 B ∧
    ((bridgeU1 B s * bridgeU2 B s - bridgeU1 B s * bridgeU4 B s) -
      sq (bridgeU2 B s) + bridgeU2 B s * bridgeU3 B s) /
      (bridgeU3 B s - bridgeU4 B s) = s.v3 := by
  have hRec := m136_single_pin_four_sample_blind_capacitance_reconstruction B s hC1 hC2 hC3 hu12
  have hRel := m136_bridge_sample_relations B s
  have h12ne : B.C1 + B.C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt (add_pos hC2 hC3)
  have hDenNe : (B.C1 + B.C2) * (B.C2 + B.C3) ≠ 0 := mul_ne_zero h12ne h23ne
  have hd12 : bridgeU1 B s - bridgeU2 B s ≠ 0 := fun h => hu12 (sub_eq_zero_iff.mp h)
  have hD := m136_bridge_diff_identities B s h12ne h23ne

  have h34_kap : bridgeU3 B s - bridgeU4 B s = kappa123 B * (bridgeU1 B s - bridgeU2 B s) := by
    rw [hD.2.2.1, hD.1]
    dsimp only [kappa123]
    apply Eq.symm
    apply (eq_div_iff_mul_eq h23ne).mpr
    apply eq_of_mul_right_cancel h12ne
    calc
      ((B.C2 + B.C3) * (((B.C1 * B.C3) / ((B.C1 + B.C2) * (B.C2 + B.C3))) *
        (bridgeU1 B s - bridgeU2 B s))) * (B.C1 + B.C2)
        = (((B.C1 + B.C2) * (B.C2 + B.C3)) * ((B.C1 * B.C3) / ((B.C1 + B.C2) * (B.C2 + B.C3)))) *
          (bridgeU1 B s - bridgeU2 B s) := by
            rw [mul_comm _ (B.C1 + B.C2)]
            rw [← mul_assoc (B.C1 + B.C2) (B.C2 + B.C3) _]
            rw [← mul_assoc ((B.C1 + B.C2) * (B.C2 + B.C3)) _ (bridgeU1 B s - bridgeU2 B s)]
      _ = (B.C1 * B.C3) * (bridgeU1 B s - bridgeU2 B s) := by rw [mul_div_cancel_left _ hDenNe]
      _ = (B.C3 * ((B.C1 * (bridgeU1 B s - bridgeU2 B s)) / (B.C1 + B.C2))) * (B.C1 + B.C2) := by
            rw [mul_assoc B.C3 _ (B.C1 + B.C2), div_mul_cancel _ h12ne]
            rw [← mul_assoc B.C3 B.C1 (bridgeU1 B s - bridgeU2 B s), mul_comm B.C3 B.C1]

  have hKapPos := (m136_one_step_spectral_collapse_contraction B 0 0 0 0 hC1 hC2 hC3).2.2.1
  have hNe34 : bridgeU3 B s - bridgeU4 B s ≠ 0 := by
    rw [h34_kap]
    exact mul_ne_zero (ne_of_gt hKapPos) hd12

  have hEstKap : (bridgeU3 B s - bridgeU4 B s) / (bridgeU1 B s - bridgeU2 B s) = kappa123 B := by
    rw [h34_kap, mul_div_cancel_right _ hd12]

  have hNumFact : ∀ (u1 u2 u3 u4 : F),
      (u1 * u2 - u1 * u4) - sq u2 + u2 * u3 = u2 * (u3 - u4) + (u4 - u2) * (u2 - u1) := by
    intro u1 u2 u3 u4
    dsimp only [sq]
    apply Eq.symm
    calc
      u2 * (u3 - u4) + (u4 - u2) * (u2 - u1)
        = (u2 * u3 - u2 * u4) + ((u4 * u2 - u4 * u1) - (u2 * u2 - u2 * u1)) := by
            rw [mul_sub u2 u3 u4, sub_mul u4 u2 (u2 - u1), mul_sub u4 u2 u1, mul_sub u2 u2 u1]
      _ = (u2 * u3 - u2 * u4) + ((u2 * u4 - u1 * u4) + (u1 * u2 - u2 * u2)) := by
            rw [mul_comm u4 u2, mul_comm u4 u1, mul_comm u2 u1]
            have hNegSub : ∀ (P Q R : F), P - (Q - R) = P + (R - Q) := by
              intro P Q R
              rw [sub_eq_add_neg P (Q - R), sub_eq_add_neg Q R, neg_add, neg_neg]
              rw [add_comm (-Q) R, ← sub_eq_add_neg R Q]
            rw [hNegSub (u2 * u4 - u1 * u4) (u2 * u2) (u1 * u2)]
      _ = ((u2 * u3 - u2 * u4) + (u2 * u4 - u1 * u4)) + (u1 * u2 - u2 * u2) := by
            rw [← add_assoc]
      _ = (u2 * u3 - u1 * u4) + (u1 * u2 - u2 * u2) := by
            have hTel : (u2 * u3 - u2 * u4) + (u2 * u4 - u1 * u4) = u2 * u3 - u1 * u4 := by
              rw [sub_add_sub_cancel]
            rw [hTel]
      _ = (u1 * u2 - u1 * u4) - u2 * u2 + u2 * u3 := by
            rw [add_comm (u2 * u3 - u1 * u4) (u1 * u2 - u2 * u2)]
            rw [sub_eq_add_neg (u1 * u2) (u2 * u2), sub_eq_add_neg (u2 * u3) (u1 * u4)]
            rw [add_add_add_comm (u1 * u2) (-(u2 * u2)) (u2 * u3) (-(u1 * u4))]
            rw [add_comm (u1 * u2) (u2 * u3)]
            rw [add_assoc (u2 * u3) (u1 * u2) (-(u2 * u2) + -(u1 * u4))]
            rw [add_comm (-(u2 * u2)) (-(u1 * u4))]
            rw [← add_assoc (u1 * u2) (-(u1 * u4)) (-(u2 * u2))]
            rw [add_comm (u2 * u3) ((u1 * u2 + -(u1 * u4)) + -(u2 * u2))]
            rw [← sub_eq_add_neg (u1 * u2) (u1 * u4), ← sub_eq_add_neg _ (u2 * u2)]

  have hC3Rel : B.C3 * (s.v3 - bridgeU2 B s) = B.C2 * (bridgeU2 B s - bridgeU1 B s) := by
    have hu2_eq : (B.C2 + B.C3) * bridgeU2 B s = B.C2 * bridgeU1 B s + B.C3 * s.v3 := by
      rw [hRel.1, mul_div_cancel_left _ h23ne]
    apply Eq.symm
    calc
      B.C2 * (bridgeU2 B s - bridgeU1 B s)
        = (B.C2 * bridgeU2 B s + B.C3 * bridgeU2 B s) - (B.C2 * bridgeU1 B s + B.C3 * bridgeU2 B s) := by
            apply Eq.symm
            rw [sub_eq_add_neg (_ + _) (_ + _), neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg, ← mul_sub]
      _ = (B.C2 + B.C3) * bridgeU2 B s - (B.C2 * bridgeU1 B s + B.C3 * bridgeU2 B s) := by rw [← add_mul]
      _ = (B.C2 * bridgeU1 B s + B.C3 * s.v3) - (B.C2 * bridgeU1 B s + B.C3 * bridgeU2 B s) := by rw [hu2_eq]
      _ = B.C3 * (s.v3 - bridgeU2 B s) := by
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg, ← mul_sub]

  have hC23Ratio : B.C2 * (bridgeU3 B s - bridgeU4 B s) = B.C3 * (bridgeU4 B s - bridgeU2 B s) := by
    have hE3 := hRec.2.2.2
    rw [m136_mul_div_assoc] at hE3
    have hSym := (eq_div_iff_mul_eq hRec.2.1).mp (Eq.symm hE3)
    rw [mul_comm (bridgeU4 B s - bridgeU2 B s) B.C3] at hSym
    exact Eq.symm hSym

  have hEstV3 : ((bridgeU1 B s * bridgeU2 B s - bridgeU1 B s * bridgeU4 B s) -
      sq (bridgeU2 B s) + bridgeU2 B s * bridgeU3 B s) /
      (bridgeU3 B s - bridgeU4 B s) = s.v3 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hNe34).mpr
    rw [hNumFact]
    apply eq_of_mul_right_cancel (ne_of_gt hC3)
    calc
      ((bridgeU3 B s - bridgeU4 B s) * s.v3) * B.C3
        = (bridgeU3 B s - bridgeU4 B s) * (B.C3 * (bridgeU2 B s + (s.v3 - bridgeU2 B s))) := by
            rw [add_comm (bridgeU2 B s) (s.v3 - bridgeU2 B s), sub_add_cancel]
            rw [mul_assoc (bridgeU3 B s - bridgeU4 B s) s.v3 B.C3, mul_comm s.v3 B.C3]
      _ = (bridgeU3 B s - bridgeU4 B s) * (B.C3 * bridgeU2 B s + B.C2 * (bridgeU2 B s - bridgeU1 B s)) := by
            rw [mul_add B.C3 (bridgeU2 B s) (s.v3 - bridgeU2 B s), hC3Rel]
      _ = (bridgeU2 B s * (bridgeU3 B s - bridgeU4 B s)) * B.C3 +
          ((bridgeU3 B s - bridgeU4 B s) * B.C2) * (bridgeU2 B s - bridgeU1 B s) := by
            rw [mul_add (bridgeU3 B s - bridgeU4 B s) (B.C3 * bridgeU2 B s) _]
            have hT1 : (bridgeU3 B s - bridgeU4 B s) * (B.C3 * bridgeU2 B s) =
                (bridgeU2 B s * (bridgeU3 B s - bridgeU4 B s)) * B.C3 := by
              rw [mul_comm B.C3 (bridgeU2 B s), ← mul_assoc, mul_comm (bridgeU3 B s - bridgeU4 B s) (bridgeU2 B s)]
            have hT2 : (bridgeU3 B s - bridgeU4 B s) * (B.C2 * (bridgeU2 B s - bridgeU1 B s)) =
                ((bridgeU3 B s - bridgeU4 B s) * B.C2) * (bridgeU2 B s - bridgeU1 B s) := by
              rw [← mul_assoc]
            rw [hT1, hT2]
      _ = (bridgeU2 B s * (bridgeU3 B s - bridgeU4 B s) +
          (bridgeU4 B s - bridgeU2 B s) * (bridgeU2 B s - bridgeU1 B s)) * B.C3 := by
            rw [mul_comm (bridgeU3 B s - bridgeU4 B s) B.C2, hC23Ratio]
            rw [mul_assoc B.C3 (bridgeU4 B s - bridgeU2 B s) (bridgeU2 B s - bridgeU1 B s)]
            rw [mul_comm B.C3 ((bridgeU4 B s - bridgeU2 B s) * (bridgeU2 B s - bridgeU1 B s))]
            rw [← add_mul]

  exact ⟨hNe34, hEstKap, hEstV3⟩

-- ============================================================================
-- THEOREM 11: CAPACITANCE-FREE 2x2 HANKEL DETERMINANT EQUILIBRIUM PREDICTOR
-- ============================================================================
theorem m136_single_pin_hankel_determinant_equilibrium_predictor {F : Type u} [OrderedField F]
    (B : Cap3Bank F) (s : Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3)
    (hu12 : bridgeU1 B s ≠ bridgeU2 B s) :
    (bridgeU1 B s - bridgeU2 B s) - bridgeU3 B s + bridgeU4 B s ≠ 0 ∧
    (bridgeU1 B s * bridgeU4 B s - bridgeU2 B s * bridgeU3 B s) /
      ((bridgeU1 B s - bridgeU2 B s) - bridgeU3 B s + bridgeU4 B s) = cap3EquilV B s := by
  have hQstep1 := (m136_sched_merged_and_charge B s hC1 hC2 hC3 1).1
  have h12pos : (0 : F) < B.C1 + B.C2 := add_pos hC1 hC2
  have h23pos : (0 : F) < B.C2 + B.C3 := add_pos hC2 hC3
  have hTotPos : (0 : F) < cap3TotalC B := add_pos h12pos hC3
  have h12ne : B.C1 + B.C2 ≠ 0 := ne_of_gt h12pos
  have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt h23pos
  have hTotNe : cap3TotalC B ≠ 0 := ne_of_gt hTotPos
  have hDenNe : (B.C1 + B.C2) * (B.C2 + B.C3) ≠ 0 := mul_ne_zero h12ne h23ne
  have hd12 : bridgeU1 B s - bridgeU2 B s ≠ 0 := fun h => hu12 (sub_eq_zero_iff.mp h)
  have hD := m136_bridge_diff_identities B s h12ne h23ne

  have hDenSplit : ∀ (u1 u2 u3 u4 : F), (u1 - u2) - u3 + u4 = (u4 - u2) + (u1 - u3) := by
    intro u1 u2 u3 u4
    rw [sub_eq_add_neg u1 u2, sub_eq_add_neg (u1 + -u2) u3, sub_eq_add_neg u4 u2, sub_eq_add_neg u1 u3]
    rw [add_comm (u4 + -u2) (u1 + -u3)]
    rw [add_add_add_comm u1 (-u3) u4 (-u2)]
    rw [add_comm (-u3) (-u2)]
    rw [← add_assoc (u1 + u4) (-u2) (-u3)]
    rw [add_assoc u1 u4 (-u2), add_comm u4 (-u2), ← add_assoc u1 (-u2) u4]
    rw [add_assoc (u1 + -u2) u4 (-u3), add_comm u4 (-u3), ← add_assoc (u1 + -u2) (-u3) u4]

  have hNumSplit : ∀ (u1 u2 u3 u4 : F), u1 * u4 - u2 * u3 = u1 * (u4 - u2) + u2 * (u1 - u3) := by
    intro u1 u2 u3 u4
    rw [mul_sub, mul_sub, mul_comm u2 u1]
    rw [sub_eq_add_neg (u1 * u4) (u1 * u2), sub_eq_add_neg (u1 * u2) (u2 * u3)]
    rw [add_assoc (u1 * u4) (-(u1 * u2)) (u1 * u2 + -(u2 * u3))]
    rw [← add_assoc (-(u1 * u2)) (u1 * u2) (-(u2 * u3)), neg_add_cancel, zero_add]
    rw [← sub_eq_add_neg]

  have hwB_formula : bridgeU1 B s - bridgeU3 B s =
      ((B.C2 * (B.C2 + B.C3)) * (bridgeU1 B s - bridgeU2 B s)) / ((B.C1 + B.C2) * (B.C2 + B.C3)) := by
    rw [hD.2.1]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    rw [mul_comm (B.C1 + B.C2) (B.C2 + B.C3), mul_assoc (B.C2 + B.C3) (B.C1 + B.C2) _]
    rw [mul_div_cancel_left _ h12ne]
    rw [← mul_assoc (B.C2 + B.C3) B.C2 _, mul_comm (B.C2 + B.C3) B.C2]

  have hwA_formula : bridgeU4 B s - bridgeU2 B s =
      ((B.C2 * B.C1) * (bridgeU1 B s - bridgeU2 B s)) / ((B.C1 + B.C2) * (B.C2 + B.C3)) := by
    rw [hD.2.2.2, hD.1]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    calc
      ((B.C1 + B.C2) * (B.C2 + B.C3)) *
        ((B.C2 * ((B.C1 * (bridgeU1 B s - bridgeU2 B s)) / (B.C1 + B.C2))) / (B.C2 + B.C3))
        = (B.C1 + B.C2) * ((B.C2 + B.C3) *
            ((B.C2 * ((B.C1 * (bridgeU1 B s - bridgeU2 B s)) / (B.C1 + B.C2))) / (B.C2 + B.C3))) := by
            rw [mul_assoc]
      _ = (B.C1 + B.C2) * (B.C2 * ((B.C1 * (bridgeU1 B s - bridgeU2 B s)) / (B.C1 + B.C2))) := by
            rw [mul_div_cancel_left _ h23ne]
      _ = B.C2 * ((B.C1 + B.C2) * ((B.C1 * (bridgeU1 B s - bridgeU2 B s)) / (B.C1 + B.C2))) := by
            rw [← mul_assoc (B.C1 + B.C2) B.C2 _, mul_comm (B.C1 + B.C2) B.C2, mul_assoc]
      _ = (B.C2 * B.C1) * (bridgeU1 B s - bridgeU2 B s) := by
            rw [mul_div_cancel_left _ h12ne, ← mul_assoc]

  have hDenExact : (bridgeU1 B s - bridgeU2 B s) - bridgeU3 B s + bridgeU4 B s =
      ((B.C2 * cap3TotalC B) * (bridgeU1 B s - bridgeU2 B s)) / ((B.C1 + B.C2) * (B.C2 + B.C3)) := by
    rw [hDenSplit, hwA_formula, hwB_formula]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
    rw [← add_mul (B.C2 * B.C1) (B.C2 * (B.C2 + B.C3)) (bridgeU1 B s - bridgeU2 B s)]
    rw [← mul_add B.C2 B.C1 (B.C2 + B.C3)]
    have hTotAssoc : B.C1 + (B.C2 + B.C3) = cap3TotalC B := by
      dsimp only [cap3TotalC]
      rw [add_assoc]
    rw [hTotAssoc]

  have hDenHankelNe : (bridgeU1 B s - bridgeU2 B s) - bridgeU3 B s + bridgeU4 B s ≠ 0 := by
    rw [hDenExact]
    intro h0
    have hNum0 : (B.C2 * cap3TotalC B) * (bridgeU1 B s - bridgeU2 B s) = 0 := by
      calc
        (B.C2 * cap3TotalC B) * (bridgeU1 B s - bridgeU2 B s)
          = ((B.C1 + B.C2) * (B.C2 + B.C3)) *
              (((B.C2 * cap3TotalC B) * (bridgeU1 B s - bridgeU2 B s)) / ((B.C1 + B.C2) * (B.C2 + B.C3))) := by
                rw [mul_div_cancel_left _ hDenNe]
        _ = ((B.C1 + B.C2) * (B.C2 + B.C3)) * 0 := by rw [h0]
        _ = 0 := by rw [mul_zero]
    have hCoeffNe : B.C2 * cap3TotalC B ≠ 0 := mul_ne_zero (ne_of_gt hC2) hTotNe
    have hd0 : bridgeU1 B s - bridgeU2 B s = 0 := by
      apply eq_of_mul_right_cancel hCoeffNe
      rw [mul_comm, hNum0, zero_mul]
    exact hd12 hd0

  have hQ2 : cap3TotalQ B s = B.C1 * bridgeU1 B s + (B.C2 + B.C3) * bridgeU2 B s := by
    rw [← hQstep1]
    have hS1 : schedA B 1 s = { v1 := bridgeU1 B s, v2 := bridgeU2 B s, v3 := bridgeU2 B s } := rfl
    rw [hS1]
    dsimp only [cap3TotalQ]
    rw [add_assoc, ← add_mul B.C2 B.C3 (bridgeU2 B s)]

  have hNumExact : bridgeU1 B s * bridgeU4 B s - bridgeU2 B s * bridgeU3 B s =
      ((B.C2 * cap3TotalQ B s) * (bridgeU1 B s - bridgeU2 B s)) / ((B.C1 + B.C2) * (B.C2 + B.C3)) := by
    rw [hNumSplit, hwA_formula, hwB_formula, m136_mul_div_assoc, m136_mul_div_assoc]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
    have hInner : bridgeU1 B s * ((B.C2 * B.C1) * (bridgeU1 B s - bridgeU2 B s)) +
        bridgeU2 B s * ((B.C2 * (B.C2 + B.C3)) * (bridgeU1 B s - bridgeU2 B s)) =
        (B.C2 * cap3TotalQ B s) * (bridgeU1 B s - bridgeU2 B s) := by
      rw [← mul_assoc (bridgeU1 B s) (B.C2 * B.C1) _]
      rw [← mul_assoc (bridgeU2 B s) (B.C2 * (B.C2 + B.C3)) _]
      rw [← add_mul]
      rw [mul_comm (bridgeU1 B s) (B.C2 * B.C1), mul_assoc B.C2 B.C1 (bridgeU1 B s)]
      rw [mul_comm (bridgeU2 B s) (B.C2 * (B.C2 + B.C3)), mul_assoc B.C2 (B.C2 + B.C3) (bridgeU2 B s)]
      rw [← mul_add B.C2 (B.C1 * bridgeU1 B s) ((B.C2 + B.C3) * bridgeU2 B s), ← hQ2]
    rw [hInner]

  have hPred : (bridgeU1 B s * bridgeU4 B s - bridgeU2 B s * bridgeU3 B s) /
      ((bridgeU1 B s - bridgeU2 B s) - bridgeU3 B s + bridgeU4 B s) = cap3EquilV B s := by
    dsimp only [cap3EquilV]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hDenHankelNe).mpr
    rw [hDenExact, hNumExact]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    apply eq_of_mul_right_cancel hTotNe
    calc
      (((B.C1 + B.C2) * (B.C2 + B.C3)) *
        ((((B.C2 * cap3TotalC B) * (bridgeU1 B s - bridgeU2 B s)) / ((B.C1 + B.C2) * (B.C2 + B.C3))) *
          (cap3TotalQ B s / cap3TotalC B))) * cap3TotalC B
        = (((B.C1 + B.C2) * (B.C2 + B.C3)) *
            (((B.C2 * cap3TotalC B) * (bridgeU1 B s - bridgeU2 B s)) / ((B.C1 + B.C2) * (B.C2 + B.C3)))) *
          ((cap3TotalQ B s / cap3TotalC B) * cap3TotalC B) := by
            rw [← mul_assoc ((B.C1 + B.C2) * (B.C2 + B.C3)) _ (cap3TotalQ B s / cap3TotalC B)]
            rw [mul_assoc]
      _ = ((B.C2 * cap3TotalC B) * (bridgeU1 B s - bridgeU2 B s)) * cap3TotalQ B s := by
            rw [mul_div_cancel_left _ hDenNe, div_mul_cancel _ hTotNe]
      _ = ((B.C2 * cap3TotalQ B s) * (bridgeU1 B s - bridgeU2 B s)) * cap3TotalC B := by
            rw [mul_assoc (B.C2 * cap3TotalC B) (bridgeU1 B s - bridgeU2 B s) (cap3TotalQ B s)]
            rw [mul_comm (bridgeU1 B s - bridgeU2 B s) (cap3TotalQ B s)]
            rw [← mul_assoc (B.C2 * cap3TotalC B) (cap3TotalQ B s) (bridgeU1 B s - bridgeU2 B s)]
            rw [mul_assoc B.C2 (cap3TotalC B) (cap3TotalQ B s)]
            rw [mul_comm (cap3TotalC B) (cap3TotalQ B s)]
            rw [← mul_assoc B.C2 (cap3TotalQ B s) (cap3TotalC B)]
            rw [mul_assoc (B.C2 * cap3TotalQ B s) (cap3TotalC B) (bridgeU1 B s - bridgeU2 B s)]
            rw [mul_comm (cap3TotalC B) (bridgeU1 B s - bridgeU2 B s)]
            rw [← mul_assoc (B.C2 * cap3TotalQ B s) (bridgeU1 B s - bridgeU2 B s) (cap3TotalC B)]

  exact ⟨hDenHankelNe, hPred⟩

-- ============================================================================
-- THEOREM 12: EV BMS HARDWARE RATIONAL MASTER WITNESS (MATCHING NGSPICE-39)
-- ============================================================================
theorem m136_ev_bms_rational_master_witness {F : Type u} [OrderedField F] :
    let B : Cap3Bank F := { C1 := natF 4, C2 := natF 2, C3 := natF 6 }
    let s : Cap3State F :=
      { v1 := natF 42 / natF 10, v2 := natF 35 / natF 10, v3 := natF 26 / natF 10 }
    kappa123 B = natF 1 / natF 2 ∧
    (∀ k : Nat, cap3TwoE B (schedB B k s) < cap3TwoE B (schedA B k s)) ∧
    B.C2 * ((bridgeU3 B s - bridgeU2 B s) / (bridgeU1 B s - bridgeU3 B s)) = natF 4 ∧
    B.C2 * ((bridgeU3 B s - bridgeU4 B s) / (bridgeU4 B s - bridgeU2 B s)) = natF 6 ∧
    (bridgeU1 B s * bridgeU4 B s - bridgeU2 B s * bridgeU3 B s) /
      ((bridgeU1 B s - bridgeU2 B s) - bridgeU3 B s + bridgeU4 B s) = cap3EquilV B s := by
  let B : Cap3Bank F := { C1 := natF 4, C2 := natF 2, C3 := natF 6 }
  let s : Cap3State F :=
    { v1 := natF 42 / natF 10, v2 := natF 35 / natF 10, v3 := natF 26 / natF 10 }
  have hC1 : (0 : F) < natF 4 := m136_natF_succ_pos 3
  have hC2 : (0 : F) < natF 2 := m136_natF_succ_pos 1
  have hC3 : (0 : F) < natF 6 := m136_natF_succ_pos 5
  have h6 : (0 : F) < natF 6 := hC3
  have h7 : (0 : F) < natF 7 := m136_natF_succ_pos 6
  have h8 : (0 : F) < natF 8 := m136_natF_succ_pos 7
  have h9 : (0 : F) < natF 9 := m136_natF_succ_pos 8
  have h10 : (0 : F) < natF 10 := m136_natF_succ_pos 9
  have h48 : (0 : F) < natF 48 := m136_natF_succ_pos 47

  have h4p2 : (natF 4 : F) + natF 2 = natF 6 := Eq.symm (m136_natF_add 4 2)
  have h2p6 : (natF 2 : F) + natF 6 = natF 8 := Eq.symm (m136_natF_add 2 6)

  have hKapHalf : kappa123 B = natF 1 / natF 2 := by
    dsimp only [B, kappa123]
    rw [h4p2, h2p6, ← m136_natF_mul 4 6, ← m136_natF_mul 6 8]
    have h24 : (natF (4 * 6) : F) = natF 24 := rfl
    have h48eq : (natF (6 * 8) : F) = natF 48 := rfl
    rw [h24, h48eq]
    apply (eq_div_iff_mul_eq (ne_of_gt hC2)).mpr
    apply eq_of_mul_right_cancel (ne_of_gt h48)
    calc
      (natF 2 * (natF 24 / natF 48)) * natF 48
        = natF 2 * ((natF 24 / natF 48) * natF 48) := by rw [mul_assoc]
      _ = natF 2 * natF 24 := by rw [div_mul_cancel _ (ne_of_gt h48)]
      _ = natF 1 * natF 48 := by rw [← m136_natF_mul 2 24, ← m136_natF_mul 1 48]

  have hDiff12 : (natF 42 : F) / natF 10 - natF 35 / natF 10 = natF 7 / natF 10 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]
    have hAdd : (natF 42 : F) = natF 35 + natF 7 := m136_natF_add 35 7
    rw [hAdd, add_comm (natF 35) (natF 7), add_sub_cancel]

  have hDiff23 : (natF 35 : F) / natF 10 - natF 26 / natF 10 = natF 9 / natF 10 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]
    have hAdd : (natF 35 : F) = natF 26 + natF 9 := m136_natF_add 26 9
    rw [hAdd, add_comm (natF 26) (natF 9), add_sub_cancel]

  have hHeatLt : twoHeat12 B s < twoHeat23 B s := by
    dsimp only [B, s, twoHeat12, twoHeat23]
    rw [h4p2, h2p6, hDiff12, hDiff23]
    -- Factor into ((natF 4 * natF 2) / natF 6) * sq (natF 7 / natF 10)
    --         < ((natF 2 * natF 6) / natF 8) * sq (natF 9 / natF 10)  (max natF = 72!)
    have h7lt9 : (natF 7 : F) < natF 9 := by
      have hSplit : (natF 9 : F) = natF 7 + natF 2 := m136_natF_add 7 2
      rw [hSplit]
      apply lt_of_sub_pos
      rw [add_comm (natF 7) (natF 2), add_sub_cancel]
      exact hC2
    have h7divPos : (0 : F) < natF 7 / natF 10 := div_pos h7 h10
    have h7lt9div : (natF 7 : F) / natF 10 < natF 9 / natF 10 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right h7lt9 (inv_pos h10)
    have h9divPos : (0 : F) < natF 9 / natF 10 := OrderedField.lt_trans h7divPos h7lt9div
    have hSqLt : sq ((natF 7 : F) / natF 10) < sq (natF 9 / natF 10) := by
      dsimp only [sq]
      exact OrderedField.lt_trans
        (mul_lt_mul_of_pos_right h7lt9div h7divPos)
        (mul_lt_mul_of_pos_left h7lt9div h9divPos)
    have hCapLt : ((natF 4 : F) * natF 2) / natF 6 < (natF 2 * natF 6) / natF 8 := by
      rw [← m136_natF_mul 4 2, ← m136_natF_mul 2 6]
      have r8 : (natF (4 * 2) : F) = natF 8 := rfl
      have r12 : (natF (2 * 6) : F) = natF 12 := rfl
      rw [r8, r12]
      have hCross : (natF 8 : F) * natF 8 < natF 12 * natF 6 := by
        rw [← m136_natF_mul 8 8, ← m136_natF_mul 12 6]
        have r64 : (natF (8 * 8) : F) = natF 64 := rfl
        have r72 : (natF (12 * 6) : F) = natF 72 := rfl
        rw [r64, r72]
        have hSplit : (natF 72 : F) = natF 64 + natF 8 := m136_natF_add 64 8
        rw [hSplit]
        apply lt_of_sub_pos
        rw [add_comm (natF 64) (natF 8), add_sub_cancel]
        exact h8
      have hStep1 := mul_lt_mul_of_pos_right hCross (inv_pos (m136_pos_mul_pos h6 h8))
      have hL1 : ((natF 8 : F) * natF 8) * inv (natF 6 * natF 8) = natF 8 / natF 6 := by
        rw [← div_eq_mul_inv]
        apply (eq_div_iff_mul_eq (ne_of_gt h6)).mpr
        apply eq_of_mul_right_cancel (ne_of_gt h8)
        calc
          (natF 6 * ((natF 8 * natF 8) / (natF 6 * natF 8))) * natF 8
            = (natF 6 * natF 8) * ((natF 8 * natF 8) / (natF 6 * natF 8)) := by
                rw [mul_comm _ (natF 8), ← mul_assoc (natF 8) (natF 6) _, mul_comm (natF 8) (natF 6)]
          _ = natF 8 * natF 8 := by rw [mul_div_cancel_left _ (mul_ne_zero (ne_of_gt h6) (ne_of_gt h8))]
      have hR1 : ((natF 12 : F) * natF 6) * inv (natF 6 * natF 8) = natF 12 / natF 8 := by
        rw [← div_eq_mul_inv]
        apply (eq_div_iff_mul_eq (ne_of_gt h8)).mpr
        apply eq_of_mul_right_cancel (ne_of_gt h6)
        calc
          (natF 8 * ((natF 12 * natF 6) / (natF 6 * natF 8))) * natF 6
            = (natF 6 * natF 8) * ((natF 12 * natF 6) / (natF 6 * natF 8)) := by
                rw [mul_comm _ (natF 6), ← mul_assoc (natF 6) (natF 8) _]
          _ = natF 12 * natF 6 := by rw [mul_div_cancel_left _ (mul_ne_zero (ne_of_gt h6) (ne_of_gt h8))]
      rw [hL1, hR1] at hStep1
      exact hStep1
    have hShift : ∀ (A Q D : F), (A * Q) / D = (A / D) * Q := by
      intro A Q D
      rw [div_eq_mul_inv (A * Q) D, div_eq_mul_inv A D, mul_assoc A Q (inv D)]
      rw [mul_comm Q (inv D), ← mul_assoc]
    rw [hShift (natF 4 * natF 2) _ (natF 6), hShift (natF 2 * natF 6) _ (natF 8)]
    exact OrderedField.lt_trans
      (mul_lt_mul_of_pos_right hCapLt (m136_pos_mul_pos h7divPos h7divPos))
      (mul_lt_mul_of_pos_left hSqLt (div_pos (m136_pos_mul_pos hC2 h6) h8))

  have hAllHor : ∀ k : Nat, cap3TwoE B (schedB B k s) < cap3TwoE B (schedA B k s) :=
    fun k => (m136_greedy_first_strictly_dominates_all_horizons B s hC1 hC2 hC3 hHeatLt k).1

  have hv2_gt_v3 : s.v3 < s.v2 := by
    dsimp only [s]
    apply lt_of_sub_pos
    rw [hDiff23]
    exact div_pos h9 h10
  have hv1_gt_v3 : s.v3 < s.v1 := by
    have hv1_gt_v2 : s.v2 < s.v1 := by
      dsimp only [s]
      apply lt_of_sub_pos
      rw [hDiff12]
      exact div_pos h7 h10
    exact OrderedField.lt_trans hv2_gt_v3 hv1_gt_v2

  have hu1_gt_v3 : s.v3 < bridgeU1 B s := by
    dsimp only [bridgeU1, schedA, share12]
    have h12Pos : (0 : F) < B.C1 + B.C2 := add_pos hC1 hC2
    have hSum : (B.C1 + B.C2) * s.v3 < B.C1 * s.v1 + B.C2 * s.v2 := by
      rw [add_mul]
      have hL := mul_lt_mul_of_pos_left hv1_gt_v3 hC1
      have hR := mul_lt_mul_of_pos_left hv2_gt_v3 hC2
      have hA : B.C1 * s.v3 + B.C2 * s.v3 < B.C1 * s.v1 + B.C2 * s.v3 := by
        apply lt_of_sub_pos
        have hSub : (B.C1 * s.v1 + B.C2 * s.v3) - (B.C1 * s.v3 + B.C2 * s.v3) = B.C1 * s.v1 - B.C1 * s.v3 := by
          rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
        rw [hSub]
        exact sub_pos_of_lt hL
      have hB : B.C1 * s.v1 + B.C2 * s.v3 < B.C1 * s.v1 + B.C2 * s.v2 := by
        apply lt_of_sub_pos
        have hSub : (B.C1 * s.v1 + B.C2 * s.v2) - (B.C1 * s.v1 + B.C2 * s.v3) = B.C2 * s.v2 - B.C2 * s.v3 := by
          rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
        rw [hSub]
        exact sub_pos_of_lt hR
      exact OrderedField.lt_trans hA hB
    have hDiv := mul_lt_mul_of_pos_right hSum (inv_pos h12Pos)
    rw [mul_comm (B.C1 + B.C2) s.v3, ← div_eq_mul_inv (s.v3 * (B.C1 + B.C2)) (B.C1 + B.C2)] at hDiv
    rw [mul_div_cancel_right s.v3 (ne_of_gt h12Pos), ← div_eq_mul_inv] at hDiv
    exact hDiv

  have hu1_ne_u2 : bridgeU1 B s ≠ bridgeU2 B s := by
    apply ne_of_gt
    have hRel := (m136_bridge_sample_relations B s).1
    have hGap : bridgeU1 B s - bridgeU2 B s = (B.C3 * (bridgeU1 B s - s.v3)) / (B.C2 + B.C3) := by
      rw [hRel]
      have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt (add_pos hC2 hC3)
      apply (eq_div_iff_mul_eq h23ne).mpr
      rw [mul_sub, mul_div_cancel_left _ h23ne, add_mul, mul_sub]
      rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
    apply lt_of_sub_pos
    rw [hGap]
    exact div_pos (m136_pos_mul_pos hC3 (sub_pos_of_lt hu1_gt_v3)) (add_pos hC2 hC3)

  have hRec := m136_single_pin_four_sample_blind_capacitance_reconstruction B s hC1 hC2 hC3 hu1_ne_u2
  have hHank := m136_single_pin_hankel_determinant_equilibrium_predictor B s hC1 hC2 hC3 hu1_ne_u2
  exact ⟨hKapHalf, hAllHor, hRec.2.2.1, hRec.2.2.2, hHank.2⟩

end ChargeSharingBraidHankelDiagnosticsModule
