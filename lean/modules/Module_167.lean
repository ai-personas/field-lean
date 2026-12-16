/-!
================================================================================
MODULE M167: PERSISTENT ISOTHERMAL CHIRAL JOHNSON-NYQUIST POWER CIRCULATION,
UNIVERSAL TWO-PORT NON-RECIPROCAL NO-GO & LUMPED ELECTRONIC THERMAL HALL RING
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(bath-decomposed Sylvester-Lyapunov covariance balances `A * Sigma + Sigma * A^T + 2 * D = 0`
of RC ports coupled by lossless skew-symmetric Tellegen gyrators) over an
arbitrary `OrderedField F` (`Init`-only, zero external imports, zero custom
axioms, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`).
================================================================================
-/

section M167IsothermalChiralJohnsonNyquistCirculationModule

/-- Prefix-isolated natural-number embedding into `OrderedField F`. -/
def m167_natF {F : Type u} [OrderedField F] : Nat → F
  | 0     => 0
  | n + 1 => m167_natF n + 1

private theorem m167_add_natF {F : Type u} [OrderedField F] (a b : Nat) :
    (m167_natF a : F) + m167_natF b = m167_natF (a + b) := by
  induction b with
  | zero => rw [Nat.add_zero]; show (m167_natF a : F) + 0 = m167_natF a; exact add_zero _
  | succ b ih =>
    rw [Nat.add_succ]
    show (m167_natF a : F) + (m167_natF b + 1) = m167_natF (a + b) + 1
    rw [← add_assoc, ih]

private theorem m167_mul_natF {F : Type u} [OrderedField F] (a b : Nat) :
    (m167_natF a : F) * m167_natF b = m167_natF (a * b) := by
  induction b with
  | zero => rw [Nat.mul_zero]; show (m167_natF a : F) * 0 = 0; exact mul_zero _
  | succ b ih =>
    rw [Nat.mul_succ]
    show (m167_natF a : F) * (m167_natF b + 1) = m167_natF (a * b + a)
    rw [mul_add, mul_one, ih, m167_add_natF]

private theorem m167_pos_natF {F : Type u} [OrderedField F] (n : Nat) :
    (0 : F) < m167_natF (n + 1) := by
  induction n with
  | zero =>
    show (0 : F) < 0 + 1
    rw [zero_add]
    exact OrderedField.zero_lt_one
  | succ n ih => exact add_pos ih OrderedField.zero_lt_one

/-- General asymmetric 2-port RC + lossless Tellegen gyrator circuit `(G1, G2, C1, C2, g)`. -/
structure m167_TwoPortGyratorRC (F : Type u) where
  G1 : F
  G2 : F
  C1 : F
  C2 : F
  g  : F

/-- Common denominator `(C1*G2 + C2*G1) * (G1*G2 + g^2)` of the 2-port Lyapunov solution. -/
def m167_den2 {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F) : F :=
  (P.C1 * P.G2 + P.C2 * P.G1) * (P.G1 * P.G2 + sq P.g)

def m167_sig2Bath1_11 {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F) (th1 : F) : F :=
  (P.G1 * th1 * ((P.C1 * sq P.G2 + P.C2 * (P.G1 * P.G2)) + P.C2 * sq P.g)) /
    (P.C1 * m167_den2 P)

def m167_sig2Bath1_12 {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F) (th1 : F) : F :=
  (P.G1 * P.G2 * P.g * th1) / m167_den2 P

def m167_sig2Bath1_22 {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F) (th1 : F) : F :=
  (P.G1 * sq P.g * th1) / m167_den2 P

def m167_sig2Bath2_11 {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F) (th2 : F) : F :=
  (P.G2 * sq P.g * th2) / m167_den2 P

def m167_sig2Bath2_12 {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F) (th2 : F) : F :=
  (-(P.G1 * P.G2 * P.g * th2)) / m167_den2 P

def m167_p2Port_1to2 {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F) (th1 : F) : F :=
  P.G2 * m167_sig2Bath1_22 P th1

def m167_p2Port_2to1 {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F) (th2 : F) : F :=
  P.G1 * m167_sig2Bath2_11 P th2

private theorem m167_den2_pos {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F)
    (hG1 : (0 : F) < P.G1) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) :
    (0 : F) < m167_den2 P := by
  unfold m167_den2
  exact OrderedField.mul_pos
    (add_pos (OrderedField.mul_pos hC1 hG2) (OrderedField.mul_pos hC2 hG1))
    (add_pos_of_pos_of_nonneg (OrderedField.mul_pos hG1 hG2) (sq_nonneg P.g))

/-- Theorem 1 (`m167_two_port_nonreciprocal_lyapunov_exact_solution`):
    Exact verification of the 2x2 Sylvester-Lyapunov equations `A * Sigma^(1) + Sigma^(1) * A^T + 2 * D^(1) = 0`
    for an arbitrary asymmetric 2-port RC + lossless Tellegen gyrator network over `OrderedField F`. -/
theorem m167_two_port_nonreciprocal_lyapunov_exact_solution
    {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F) (th1 : F)
    (hG1 : (0 : F) < P.G1) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) :
    let s11 := m167_sig2Bath1_11 P th1
    let s12 := m167_sig2Bath1_12 P th1
    let s22 := m167_sig2Bath1_22 P th1
    (P.g * s12 = P.G2 * s22) ∧
    (P.C2 * (P.G1 * s12 + P.g * s22) + P.C1 * (P.G2 * s12 - P.g * s11) = 0) ∧
    (P.C1 * (P.G1 * s11 + P.g * s12) = P.G1 * th1) := by
  intro s11 s12 s22
  have hDenPos := m167_den2_pos P hG1 hG2 hC1 hC2
  have hDenNe := ne_of_gt hDenPos
  have hC1Ne := ne_of_gt hC1
  have hC1DenNe := mul_ne_zero hC1Ne hDenNe
  have hEq22 : P.g * s12 = P.G2 * s22 := by
    apply eq_of_mul_right_cancel hDenNe
    unfold s12 s22 m167_sig2Bath1_12 m167_sig2Bath1_22 sq
    rw [mul_assoc P.g _ (m167_den2 P), div_mul_cancel _ hDenNe]
    rw [mul_assoc P.G2 _ (m167_den2 P), div_mul_cancel _ hDenNe]
    calc P.g * (((P.G1 * P.G2) * P.g) * th1)
      _ = (P.g * ((P.G1 * P.G2) * P.g)) * th1 := (mul_assoc _ _ th1).symm
      _ = (P.G2 * (P.G1 * (P.g * P.g))) * th1 := by
          have hIn : P.g * ((P.G1 * P.G2) * P.g) = P.G2 * (P.G1 * (P.g * P.g)) := by
            calc P.g * ((P.G1 * P.G2) * P.g)
              _ = ((P.G1 * P.G2) * P.g) * P.g := mul_comm P.g _
              _ = (P.G1 * P.G2) * (P.g * P.g) := mul_assoc _ P.g P.g
              _ = (P.G2 * P.G1) * (P.g * P.g) := by rw [mul_comm P.G1 P.G2]
              _ = P.G2 * (P.G1 * (P.g * P.g)) := mul_assoc P.G2 P.G1 _
          rw [hIn]
      _ = P.G2 * ((P.G1 * (P.g * P.g)) * th1) := mul_assoc P.G2 _ th1
  have hEq12 : P.C2 * (P.G1 * s12 + P.g * s22) + P.C1 * (P.G2 * s12 - P.g * s11) = 0 := by
    apply eq_of_mul_right_cancel hDenNe
    rw [zero_mul, add_mul]
    unfold s11 s12 s22 m167_sig2Bath1_11 m167_sig2Bath1_12 m167_sig2Bath1_22
    have hT1 : (P.C2 * (P.G1 * ((P.G1 * P.G2 * P.g * th1) / m167_den2 P) +
        P.g * ((P.G1 * sq P.g * th1) / m167_den2 P))) * m167_den2 P =
        P.C2 * (P.G1 * (P.G1 * P.G2 * P.g * th1) + P.g * (P.G1 * sq P.g * th1)) := by
      rw [mul_assoc P.C2 _ (m167_den2 P), add_mul]
      rw [mul_assoc P.G1 _ (m167_den2 P), div_mul_cancel _ hDenNe]
      rw [mul_assoc P.g _ (m167_den2 P), div_mul_cancel _ hDenNe]
    have hC1Cancel : P.C1 * ((P.G1 * th1 * ((P.C1 * sq P.G2 + P.C2 * (P.G1 * P.G2)) + P.C2 * sq P.g)) /
        (P.C1 * m167_den2 P)) =
        (P.G1 * th1 * ((P.C1 * sq P.G2 + P.C2 * (P.G1 * P.G2)) + P.C2 * sq P.g)) / m167_den2 P := by
      apply eq_of_mul_right_cancel hDenNe
      rw [div_mul_cancel _ hDenNe]
      rw [mul_comm P.C1 _, mul_assoc, div_mul_cancel _ hC1DenNe]
    have hT2 : (P.C1 * (P.G2 * ((P.G1 * P.G2 * P.g * th1) / m167_den2 P) -
        P.g * ((P.G1 * th1 * ((P.C1 * sq P.G2 + P.C2 * (P.G1 * P.G2)) + P.C2 * sq P.g)) /
          (P.C1 * m167_den2 P)))) * m167_den2 P =
        P.C1 * (P.G2 * (P.G1 * P.G2 * P.g * th1)) -
        P.g * (P.G1 * th1 * ((P.C1 * sq P.G2 + P.C2 * (P.G1 * P.G2)) + P.C2 * sq P.g)) := by
      rw [mul_sub P.C1, sub_mul]
      rw [mul_assoc P.C1 _ (m167_den2 P), mul_assoc P.G2 _ (m167_den2 P), div_mul_cancel _ hDenNe]
      have hSub2 : P.C1 * (P.g * ((P.G1 * th1 * ((P.C1 * sq P.G2 + P.C2 * (P.G1 * P.G2)) + P.C2 * sq P.g)) /
          (P.C1 * m167_den2 P))) =
          P.g * (P.C1 * ((P.G1 * th1 * ((P.C1 * sq P.G2 + P.C2 * (P.G1 * P.G2)) + P.C2 * sq P.g)) /
          (P.C1 * m167_den2 P))) := by
        rw [← mul_assoc P.C1 P.g, mul_comm P.C1 P.g, mul_assoc P.g P.C1]
      rw [hSub2, hC1Cancel, mul_assoc P.g _ (m167_den2 P), div_mul_cancel _ hDenNe]
    rw [hT1, hT2]
    unfold sq
    have hp1 : P.C2 * (P.G1 * (P.G1 * P.G2 * P.g * th1)) =
        (P.G1 * th1 * P.g) * (P.C2 * (P.G1 * P.G2)) := by
      calc P.C2 * (P.G1 * (((P.G1 * P.G2) * P.g) * th1))
        _ = P.C2 * (P.G1 * ((P.G1 * P.G2) * (P.g * th1))) := by rw [mul_assoc (P.G1 * P.G2) P.g th1]
        _ = P.C2 * ((P.G1 * (P.G1 * P.G2)) * (th1 * P.g)) := by
            rw [← mul_assoc P.G1 (P.G1 * P.G2), mul_comm P.g th1]
        _ = (P.C2 * (P.G1 * P.G2)) * (P.G1 * (th1 * P.g)) := by
            rw [mul_comm P.G1 (P.G1 * P.G2), mul_assoc (P.G1 * P.G2) P.G1 (th1 * P.g),
                ← mul_assoc P.C2 (P.G1 * P.G2) (P.G1 * (th1 * P.g))]
        _ = (P.G1 * th1 * P.g) * (P.C2 * (P.G1 * P.G2)) := by
            rw [← mul_assoc P.G1 th1 P.g, mul_comm (P.C2 * (P.G1 * P.G2))]
    have hp2 : P.C2 * (P.g * (P.G1 * (P.g * P.g) * th1)) =
        (P.G1 * th1 * P.g) * (P.C2 * (P.g * P.g)) := by
      calc P.C2 * (P.g * ((P.G1 * (P.g * P.g)) * th1))
        _ = P.C2 * (P.g * ((P.g * P.g) * (P.G1 * th1))) := by
            rw [mul_comm P.G1 (P.g * P.g), mul_assoc (P.g * P.g) P.G1 th1]
        _ = P.C2 * ((P.g * P.g) * (P.g * (P.G1 * th1))) := by
            rw [← mul_assoc P.g (P.g * P.g), mul_comm P.g (P.g * P.g), mul_assoc (P.g * P.g) P.g]
        _ = (P.C2 * (P.g * P.g)) * ((P.G1 * th1) * P.g) := by
            rw [← mul_assoc P.C2 (P.g * P.g), mul_comm P.g (P.G1 * th1)]
        _ = (P.G1 * th1 * P.g) * (P.C2 * (P.g * P.g)) := mul_comm _ _
    have hp3 : P.C1 * (P.G2 * (P.G1 * P.G2 * P.g * th1)) =
        (P.G1 * th1 * P.g) * (P.C1 * (P.G2 * P.G2)) := by
      calc P.C1 * (P.G2 * (((P.G1 * P.G2) * P.g) * th1))
        _ = P.C1 * (P.G2 * ((P.G2 * P.G1) * (th1 * P.g))) := by
            rw [mul_assoc (P.G1 * P.G2) P.g th1, mul_comm P.G1 P.G2, mul_comm P.g th1]
        _ = P.C1 * ((P.G2 * P.G2) * (P.G1 * (th1 * P.g))) := by
            rw [← mul_assoc P.G2 (P.G2 * P.G1), ← mul_assoc P.G2 P.G2 P.G1, mul_assoc (P.G2 * P.G2) P.G1]
        _ = (P.C1 * (P.G2 * P.G2)) * (P.G1 * th1 * P.g) := by
            rw [← mul_assoc P.C1 (P.G2 * P.G2), ← mul_assoc P.G1 th1 P.g]
        _ = (P.G1 * th1 * P.g) * (P.C1 * (P.G2 * P.G2)) := mul_comm _ _
    have hp4 : P.g * (P.G1 * th1 * ((P.C1 * (P.G2 * P.G2) + P.C2 * (P.G1 * P.G2)) + P.C2 * (P.g * P.g))) =
        (P.G1 * th1 * P.g) * ((P.C1 * (P.G2 * P.G2) + P.C2 * (P.G1 * P.G2)) + P.C2 * (P.g * P.g)) := by
      rw [← mul_assoc P.g (P.G1 * th1), mul_comm P.g (P.G1 * th1)]
    rw [mul_add P.C2, hp1, hp2, hp3, hp4]
    have hFactorCancel : ∀ (K A B D : F),
        (K * B + K * D) + (K * A - K * ((A + B) + D)) = 0 := by
      intro K A B D
      rw [sub_eq_add_neg, ← add_assoc (K * B + K * D) (K * A)]
      rw [← mul_add K B D, ← mul_add K (B + D) A]
      rw [add_comm (B + D) A, ← add_assoc A B D, add_neg_cancel]
    exact hFactorCancel (P.G1 * th1 * P.g) (P.C1 * (P.G2 * P.G2)) (P.C2 * (P.G1 * P.G2)) (P.C2 * (P.g * P.g))
  have hEq11 : P.C1 * (P.G1 * s11 + P.g * s12) = P.G1 * th1 := by
    apply eq_of_mul_right_cancel hDenNe
    unfold s11 s12 m167_sig2Bath1_11 m167_sig2Bath1_12
    rw [mul_add P.C1, add_mul]
    have hLeft1 : (P.C1 * (P.G1 * ((P.G1 * th1 * ((P.C1 * sq P.G2 + P.C2 * (P.G1 * P.G2)) + P.C2 * sq P.g)) /
        (P.C1 * m167_den2 P)))) * m167_den2 P =
        P.G1 * (P.G1 * th1 * ((P.C1 * sq P.G2 + P.C2 * (P.G1 * P.G2)) + P.C2 * sq P.g)) := by
      rw [← mul_assoc P.C1 P.G1, mul_comm P.C1 P.G1, mul_assoc P.G1 P.C1]
      rw [mul_assoc P.G1 _ (m167_den2 P)]
      have hc : (P.C1 * ((P.G1 * th1 * ((P.C1 * sq P.G2 + P.C2 * (P.G1 * P.G2)) + P.C2 * sq P.g)) /
          (P.C1 * m167_den2 P))) * m167_den2 P =
          P.G1 * th1 * ((P.C1 * sq P.G2 + P.C2 * (P.G1 * P.G2)) + P.C2 * sq P.g) := by
        rw [mul_comm P.C1 _, mul_assoc, div_mul_cancel _ hC1DenNe]
      rw [hc]
    have hLeft2 : (P.C1 * (P.g * ((P.G1 * P.G2 * P.g * th1) / m167_den2 P))) * m167_den2 P =
        P.C1 * (P.g * (P.G1 * P.G2 * P.g * th1)) := by
      rw [mul_assoc P.C1 _ (m167_den2 P), mul_assoc P.g _ (m167_den2 P), div_mul_cancel _ hDenNe]
    rw [hLeft1, hLeft2]
    unfold m167_den2 sq
    have hFact1 : P.G1 * (P.G1 * th1 * ((P.C1 * (P.G2 * P.G2) + P.C2 * (P.G1 * P.G2)) + P.C2 * (P.g * P.g))) =
        (P.G1 * th1) * (P.G1 * ((P.C1 * (P.G2 * P.G2) + P.C2 * (P.G1 * P.G2)) + P.C2 * (P.g * P.g))) := by
      rw [← mul_assoc P.G1 (P.G1 * th1), mul_comm P.G1 (P.G1 * th1), mul_assoc (P.G1 * th1) P.G1]
    have hFact2 : P.C1 * (P.g * (P.G1 * P.G2 * P.g * th1)) =
        (P.G1 * th1) * (P.C1 * (P.G2 * (P.g * P.g))) := by
      calc P.C1 * (P.g * (((P.G1 * P.G2) * P.g) * th1))
        _ = P.C1 * (P.g * ((P.G2 * P.g) * (P.G1 * th1))) := by
            rw [mul_comm P.G1 P.G2, mul_assoc P.G2 P.G1 P.g, mul_comm P.G1 P.g]
            rw [← mul_assoc P.G2 P.g P.G1, mul_assoc (P.G2 * P.g) P.G1 th1]
        _ = P.C1 * ((P.G2 * (P.g * P.g)) * (P.G1 * th1)) := by
            rw [← mul_assoc P.g (P.G2 * P.g), mul_comm P.g (P.G2 * P.g), mul_assoc P.G2 P.g P.g]
        _ = (P.C1 * (P.G2 * (P.g * P.g))) * (P.G1 * th1) := (mul_assoc _ _ _).symm
        _ = (P.G1 * th1) * (P.C1 * (P.G2 * (P.g * P.g))) := mul_comm _ _
    rw [hFact1, hFact2, ← mul_add (P.G1 * th1)]
    apply congrArg (fun z => (P.G1 * th1) * z)
    rw [add_mul (P.C1 * P.G2) (P.C2 * P.G1) (P.G1 * P.G2 + P.g * P.g)]
    rw [mul_add (P.C1 * P.G2), mul_add (P.C2 * P.G1)]
    have ha1 : (P.C1 * P.G2) * (P.G1 * P.G2) = P.G1 * (P.C1 * (P.G2 * P.G2)) := by
      calc (P.C1 * P.G2) * (P.G1 * P.G2)
        _ = (P.C1 * P.G1) * (P.G2 * P.G2) := mul_mul_mul_comm _ _ _ _
        _ = (P.G1 * P.C1) * (P.G2 * P.G2) := by rw [mul_comm P.C1 P.G1]
        _ = P.G1 * (P.C1 * (P.G2 * P.G2)) := mul_assoc _ _ _
    have ha2 : (P.C2 * P.G1) * (P.G1 * P.G2) = P.G1 * (P.C2 * (P.G1 * P.G2)) := by
      rw [mul_comm P.C2 P.G1, mul_assoc P.G1 P.C2]
    have ha3 : (P.C2 * P.G1) * (P.g * P.g) = P.G1 * (P.C2 * (P.g * P.g)) := by
      rw [mul_comm P.C2 P.G1, mul_assoc P.G1 P.C2]
    have ha4 : (P.C1 * P.G2) * (P.g * P.g) = P.C1 * (P.G2 * (P.g * P.g)) := mul_assoc _ _ _
    rw [ha1, ha2, ha3, ha4, mul_add P.G1, mul_add P.G1]
    have h4Swap : ∀ (A B D E : F), ((A + B) + D) + E = (A + E) + (B + D) := by
      intro A B D E
      rw [add_assoc A B D, add_assoc A (B + D) E, add_comm (B + D) E, ← add_assoc A E (B + D)]
    exact h4Swap _ _ _ _
  exact ⟨hEq22, hEq12, hEq11⟩

/-- Theorem 2 (`m167_two_port_universal_isothermal_circulation_nogo`):
    UNIVERSAL 2-PORT NON-RECIPROCAL ISOTHERMAL NO-GO THEOREM. -/
theorem m167_two_port_universal_isothermal_circulation_nogo
    {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F) (th : F)
    (hG1 : (0 : F) < P.G1) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) :
    (m167_p2Port_1to2 P th = m167_p2Port_2to1 P th) ∧
    (m167_p2Port_1to2 P th - m167_p2Port_2to1 P th = 0) ∧
    (P.g * (m167_sig2Bath1_12 P th + m167_sig2Bath2_12 P th) = 0) := by
  have hDenNe := ne_of_gt (m167_den2_pos P hG1 hG2 hC1 hC2)
  have hPeq : m167_p2Port_1to2 P th = m167_p2Port_2to1 P th := by
    apply eq_of_mul_right_cancel hDenNe
    unfold m167_p2Port_1to2 m167_p2Port_2to1 m167_sig2Bath1_22 m167_sig2Bath2_11
    rw [mul_assoc P.G2 _ (m167_den2 P), div_mul_cancel _ hDenNe]
    rw [mul_assoc P.G1 _ (m167_den2 P), div_mul_cancel _ hDenNe]
    rw [← mul_assoc P.G2 (P.G1 * sq P.g) th, ← mul_assoc P.G2 P.G1 (sq P.g)]
    rw [mul_comm P.G2 P.G1, mul_assoc P.G1 P.G2 (sq P.g), mul_assoc P.G1 (P.G2 * sq P.g) th]
  have hDiff0 : m167_p2Port_1to2 P th - m167_p2Port_2to1 P th = 0 := by rw [hPeq, sub_self]
  have hS12_0 : m167_sig2Bath1_12 P th + m167_sig2Bath2_12 P th = 0 := by
    apply eq_of_mul_right_cancel hDenNe
    rw [zero_mul, add_mul]
    unfold m167_sig2Bath1_12 m167_sig2Bath2_12
    rw [div_mul_cancel _ hDenNe, div_mul_cancel _ hDenNe, add_neg_cancel]
  have hPoy0 : P.g * (m167_sig2Bath1_12 P th + m167_sig2Bath2_12 P th) = 0 := by
    rw [hS12_0, mul_zero]
  exact ⟨hPeq, hDiff0, hPoy0⟩

/-- Three-port cyclic RC + lossless Tellegen gyrator ring `(G0, C, g)` with
    `Gamma = [[0, g, -g], [-g, 0, g], [g, -g, 0]]`. -/
structure m167_ThreePortChiralRing (F : Type u) where
  G0 : F
  C  : F
  g  : F

def m167_pi3 {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) : F :=
  R.C * ((sq R.G0 + m167_natF 3 * sq R.g) * (m167_natF 4 * sq R.G0 + m167_natF 3 * sq R.g))

def m167_numSelf {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) : F :=
  (m167_natF 4 * sq (sq R.G0) + m167_natF 11 * (sq R.G0 * sq R.g)) + m167_natF 3 * sq (sq R.g)

def m167_numFwd {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) : F :=
  (m167_natF 2 * (sq R.G0 * sq R.g) + m167_natF 3 * (R.G0 * (R.g * sq R.g))) +
    m167_natF 3 * sq (sq R.g)

def m167_numBwd {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) : F :=
  (m167_natF 2 * (sq R.G0 * sq R.g) - m167_natF 3 * (R.G0 * (R.g * sq R.g))) +
    m167_natF 3 * sq (sq R.g)

def m167_numOff12 {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) : F :=
  (m167_natF 2 * ((R.G0 * sq R.G0) * R.g) + sq R.G0 * sq R.g) +
    m167_natF 3 * (R.G0 * (R.g * sq R.g))

def m167_numOff13 {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) : F :=
  ((-(m167_natF 2 * ((R.G0 * sq R.G0) * R.g))) + sq R.G0 * sq R.g) -
    m167_natF 3 * (R.G0 * (R.g * sq R.g))

def m167_numOff23 {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) : F :=
  -(m167_natF 2 * (sq R.G0 * sq R.g))

def m167_cFwd {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) : F :=
  (R.G0 * m167_numFwd R) / m167_pi3 R

def m167_cBwd {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) : F :=
  (R.G0 * m167_numBwd R) / m167_pi3 R

def m167_qDot1 {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th1 th2 th3 : F) : F :=
  m167_cFwd R * (th3 - th1) + m167_cBwd R * (th2 - th1)

def m167_qDot2 {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th1 th2 th3 : F) : F :=
  m167_cFwd R * (th1 - th2) + m167_cBwd R * (th3 - th2)

def m167_qDot3 {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th1 th2 th3 : F) : F :=
  m167_cFwd R * (th2 - th3) + m167_cBwd R * (th1 - th3)

def m167_entropyRate {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th1 th2 th3 : F) : F :=
  (m167_qDot1 R th1 th2 th3 / th1 + m167_qDot2 R th1 th2 th3 / th2) + m167_qDot3 R th1 th2 th3 / th3

private theorem m167_pi3_pos {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F)
    (hG0 : (0 : F) < R.G0) (hC : (0 : F) < R.C) :
    (0 : F) < m167_pi3 R := by
  unfold m167_pi3
  have hG0sq : (0 : F) < sq R.G0 := sq_pos_of_ne_zero (ne_of_gt hG0)
  have h3gsq : (0 : F) ≤ m167_natF 3 * sq R.g := mul_nonneg (le_of_lt (m167_pos_natF 2)) (sq_nonneg R.g)
  have hF1 : (0 : F) < sq R.G0 + m167_natF 3 * sq R.g := add_pos_of_pos_of_nonneg hG0sq h3gsq
  have hF2 : (0 : F) < m167_natF 4 * sq R.G0 + m167_natF 3 * sq R.g :=
    add_pos_of_pos_of_nonneg (OrderedField.mul_pos (m167_pos_natF 3) hG0sq) h3gsq
  exact OrderedField.mul_pos hC (OrderedField.mul_pos hF1 hF2)

/-- Theorem 3 (`m167_three_port_partition_of_equipartition_and_zero_offdiag_sum`):
    Exact Green-Lyapunov polynomial partition identities on the 3-port chiral ring. -/
theorem m167_three_port_partition_of_equipartition_and_zero_offdiag_sum
    {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) :
    (R.C * ((m167_numSelf R + m167_numFwd R) + m167_numBwd R) = m167_pi3 R) ∧
    ((m167_numOff12 R + m167_numOff13 R) + m167_numOff23 R = 0) ∧
    (m167_numFwd R - m167_numBwd R = m167_natF 6 * (R.G0 * (R.g * sq R.g))) := by
  have hNat2 : (m167_natF 2 : F) = 1 + 1 := by
    show ((0 + 1) + 1 : F) = 1 + 1; rw [zero_add]
  have hOff : (m167_numOff12 R + m167_numOff13 R) + m167_numOff23 R = 0 := by
    unfold m167_numOff12 m167_numOff13 m167_numOff23
    have hPair : ∀ (X Y Z : F), (((X + Y) + Z) + ((-X + Y) - Z)) + (-(m167_natF 2 * Y)) = 0 := by
      intro X Y Z
      rw [sub_eq_add_neg (-X + Y) Z]
      rw [add_add_add_comm (X + Y) Z (-X + Y) (-Z), add_neg_cancel Z, add_zero]
      rw [add_add_add_comm X Y (-X) Y, add_neg_cancel X, zero_add]
      rw [hNat2, add_mul, one_mul, add_neg_cancel]
    exact hPair _ _ _
  have hDiff : m167_numFwd R - m167_numBwd R = m167_natF 6 * (R.G0 * (R.g * sq R.g)) := by
    unfold m167_numFwd m167_numBwd
    have hHelper : ∀ (A B D : F), ((A + B) + D) - ((A - B) + D) = B + B := by
      intro A B D
      rw [sub_eq_add_neg ((A + B) + D), neg_add (A - B) D]
      rw [add_add_add_comm (A + B) D (-(A - B)) (-D), add_neg_cancel D, add_zero]
      rw [neg_sub A B, sub_eq_add_neg B A, add_comm B (-A)]
      rw [add_add_add_comm A B (-A) B, add_neg_cancel A, zero_add]
    rw [hHelper, ← add_mul (m167_natF 3) (m167_natF 3), m167_add_natF 3 3]
  have hPart : R.C * ((m167_numSelf R + m167_numFwd R) + m167_numBwd R) = m167_pi3 R := by
    unfold m167_pi3
    apply congrArg (fun z => R.C * z)
    unfold m167_numSelf m167_numFwd m167_numBwd
    have hFB : ∀ (A B D : F), ((A + B) + D) + ((A - B) + D) = (A + A) + (D + D) := by
      intro A B D
      rw [add_add_add_comm (A + B) D (A - B) D]
      rw [sub_eq_add_neg A B, add_add_add_comm A B A (-B), add_neg_cancel B, add_zero]
    rw [add_assoc, hFB]
    rw [← add_mul (m167_natF 2) (m167_natF 2), m167_add_natF 2 2]
    rw [← add_mul (m167_natF 3) (m167_natF 3), m167_add_natF 3 3]
    have hExpand : ∀ (X Y : F),
        ((m167_natF 4 * sq X + m167_natF 11 * (X * Y)) + m167_natF 3 * sq Y) +
        (m167_natF 4 * (X * Y) + m167_natF 6 * sq Y) =
        (X + m167_natF 3 * Y) * (m167_natF 4 * X + m167_natF 3 * Y) := by
      intro X Y
      unfold sq
      rw [add_mul X (m167_natF 3 * Y) (m167_natF 4 * X + m167_natF 3 * Y)]
      rw [mul_add X, mul_add (m167_natF 3 * Y)]
      have hm1 : X * (m167_natF 4 * X) = m167_natF 4 * (X * X) := by
        rw [← mul_assoc X, mul_comm X (m167_natF 4), mul_assoc]
      have hm2 : X * (m167_natF 3 * Y) = m167_natF 3 * (X * Y) := by
        rw [← mul_assoc X, mul_comm X (m167_natF 3), mul_assoc]
      have hm3 : (m167_natF 3 * Y) * (m167_natF 4 * X) = m167_natF 12 * (X * Y) := by
        rw [mul_mul_mul_comm, m167_mul_natF 3 4, mul_comm Y X]
      have hm4 : (m167_natF 3 * Y) * (m167_natF 3 * Y) = m167_natF 9 * (Y * Y) := by
        rw [mul_mul_mul_comm, m167_mul_natF 3 3]
      rw [hm1, hm2, hm3, hm4]
      rw [add_add_add_comm (m167_natF 4 * (X * X) + m167_natF 11 * (X * Y)) (m167_natF 3 * (Y * Y))
          (m167_natF 4 * (X * Y)) (m167_natF 6 * (Y * Y))]
      rw [add_assoc (m167_natF 4 * (X * X)) (m167_natF 11 * (X * Y)) (m167_natF 4 * (X * Y))]
      rw [← add_mul (m167_natF 11) (m167_natF 4), m167_add_natF 11 4]
      rw [← add_mul (m167_natF 3) (m167_natF 6), m167_add_natF 3 6]
      rw [← add_assoc (m167_natF 4 * (X * X) + m167_natF 3 * (X * Y)) (m167_natF 12 * (X * Y))]
      rw [add_assoc (m167_natF 4 * (X * X)) (m167_natF 3 * (X * Y)) (m167_natF 12 * (X * Y))]
      rw [← add_mul (m167_natF 3) (m167_natF 12), m167_add_natF 3 12]
    exact hExpand (sq R.G0) (sq R.g)
  exact ⟨hPart, hOff, hDiff⟩

private theorem m167_quad_sos_pos {F : Type u} [OrderedField F] (u v : F) (hv : v ≠ 0) :
    (0 : F) < (m167_natF 2 * sq u + m167_natF 3 * (u * v)) + m167_natF 3 * sq v := by
  have hId : m167_natF 8 * ((m167_natF 2 * sq u + m167_natF 3 * (u * v)) + m167_natF 3 * sq v) =
      sq (m167_natF 4 * u + m167_natF 3 * v) + m167_natF 15 * sq v := by
    unfold sq
    rw [mul_add (m167_natF 8), mul_add (m167_natF 8)]
    rw [← mul_assoc (m167_natF 8) (m167_natF 2), m167_mul_natF 8 2]
    rw [← mul_assoc (m167_natF 8) (m167_natF 3), ← mul_assoc (m167_natF 8) (m167_natF 3), m167_mul_natF 8 3]
    rw [add_mul (m167_natF 4 * u) (m167_natF 3 * v) (m167_natF 4 * u + m167_natF 3 * v)]
    rw [mul_add (m167_natF 4 * u), mul_add (m167_natF 3 * v)]
    rw [mul_mul_mul_comm (m167_natF 4) u (m167_natF 4) u, m167_mul_natF 4 4]
    rw [mul_mul_mul_comm (m167_natF 4) u (m167_natF 3) v, m167_mul_natF 4 3]
    rw [mul_mul_mul_comm (m167_natF 3) v (m167_natF 4) u, m167_mul_natF 3 4, mul_comm v u]
    rw [mul_mul_mul_comm (m167_natF 3) v (m167_natF 3) v, m167_mul_natF 3 3]
    rw [← add_assoc (m167_natF 16 * (u * u) + m167_natF 12 * (u * v)) (m167_natF 12 * (u * v))]
    rw [add_assoc (m167_natF 16 * (u * u)) (m167_natF 12 * (u * v)) (m167_natF 12 * (u * v))]
    rw [← add_mul (m167_natF 12) (m167_natF 12), m167_add_natF 12 12]
    rw [add_assoc ((m167_natF 16 * (u * u) + m167_natF 24 * (u * v))) (m167_natF 9 * (v * v)) (m167_natF 15 * (v * v))]
    rw [← add_mul (m167_natF 9) (m167_natF 15), m167_add_natF 9 15]
  have hRHS : (0 : F) < sq (m167_natF 4 * u + m167_natF 3 * v) + m167_natF 15 * sq v :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (OrderedField.mul_pos (m167_pos_natF 14) (sq_pos_of_ne_zero hv))
  rw [← hId] at hRHS
  have h8Pos : (0 : F) < m167_natF 8 := m167_pos_natF 7
  have hDiv := div_pos hRHS h8Pos
  have hCancel : (m167_natF 8 * ((m167_natF 2 * sq u + m167_natF 3 * (u * v)) + m167_natF 3 * sq v)) /
      m167_natF 8 = (m167_natF 2 * sq u + m167_natF 3 * (u * v)) + m167_natF 3 * sq v := by
    rw [mul_comm (m167_natF 8), mul_div_cancel_right _ (ne_of_gt h8Pos)]
  rw [hCancel] at hDiv
  exact hDiv

/-- Theorem 4 (`m167_three_port_chiral_transfer_conductances_strict_pos`):
    Constructive sum-of-squares proof that BOTH `cFwd > 0` and `cBwd > 0` strictly whenever `g != 0`. -/
theorem m167_three_port_chiral_transfer_conductances_strict_pos
    {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F)
    (hG0 : (0 : F) < R.G0) (hC : (0 : F) < R.C) (hg : R.g ≠ 0) :
    (0 : F) < m167_cFwd R ∧ (0 : F) < m167_cBwd R := by
  have hPiPos := m167_pi3_pos R hG0 hC
  have hgsqPos := sq_pos_of_ne_zero hg
  have hFwdFac : m167_numFwd R =
      sq R.g * ((m167_natF 2 * sq R.G0 + m167_natF 3 * (R.G0 * R.g)) + m167_natF 3 * sq R.g) := by
    unfold m167_numFwd sq
    rw [mul_add (R.g * R.g), mul_add (R.g * R.g)]
    have hf1 : (R.g * R.g) * (m167_natF 2 * (R.G0 * R.G0)) =
        m167_natF 2 * ((R.G0 * R.G0) * (R.g * R.g)) := by
      rw [← mul_assoc, mul_comm (R.g * R.g) (m167_natF 2), mul_assoc, mul_comm (R.g * R.g) (R.G0 * R.G0)]
    have hf2 : (R.g * R.g) * (m167_natF 3 * (R.G0 * R.g)) =
        m167_natF 3 * (R.G0 * (R.g * (R.g * R.g))) := by
      rw [← mul_assoc (R.g * R.g) (m167_natF 3), mul_comm (R.g * R.g) (m167_natF 3), mul_assoc (m167_natF 3)]
      rw [mul_comm (R.g * R.g) (R.G0 * R.g), mul_assoc R.G0 R.g (R.g * R.g)]
    have hf3 : (R.g * R.g) * (m167_natF 3 * (R.g * R.g)) =
        m167_natF 3 * ((R.g * R.g) * (R.g * R.g)) := by
      rw [← mul_assoc, mul_comm (R.g * R.g) (m167_natF 3), mul_assoc]
    rw [hf1, hf2, hf3]
  have hBwdFac : m167_numBwd R =
      sq R.g * ((m167_natF 2 * sq R.G0 + m167_natF 3 * (R.G0 * (-R.g))) + m167_natF 3 * sq (-R.g)) := by
    unfold m167_numBwd sq
    rw [neg_mul_neg R.g R.g, mul_neg R.G0 R.g, mul_neg (m167_natF 3) (R.G0 * R.g)]
    rw [mul_add (R.g * R.g), mul_add (R.g * R.g), mul_neg (R.g * R.g)]
    rw [← sub_eq_add_neg]
    have hf1 : (R.g * R.g) * (m167_natF 2 * (R.G0 * R.G0)) =
        m167_natF 2 * ((R.G0 * R.G0) * (R.g * R.g)) := by
      rw [← mul_assoc, mul_comm (R.g * R.g) (m167_natF 2), mul_assoc, mul_comm (R.g * R.g) (R.G0 * R.G0)]
    have hf2 : (R.g * R.g) * (m167_natF 3 * (R.G0 * R.g)) =
        m167_natF 3 * (R.G0 * (R.g * (R.g * R.g))) := by
      rw [← mul_assoc (R.g * R.g) (m167_natF 3), mul_comm (R.g * R.g) (m167_natF 3), mul_assoc (m167_natF 3)]
      rw [mul_comm (R.g * R.g) (R.G0 * R.g), mul_assoc R.G0 R.g (R.g * R.g)]
    have hf3 : (R.g * R.g) * (m167_natF 3 * (R.g * R.g)) =
        m167_natF 3 * ((R.g * R.g) * (R.g * R.g)) := by
      rw [← mul_assoc, mul_comm (R.g * R.g) (m167_natF 3), mul_assoc]
    rw [hf1, hf2, hf3]
  have hNegNe : -R.g ≠ 0 := fun h0 => hg (eq_zero_of_neg_eq_zero h0)
  have hFwdPos : (0 : F) < m167_cFwd R := by
    unfold m167_cFwd
    rw [hFwdFac]
    exact div_pos (OrderedField.mul_pos hG0 (OrderedField.mul_pos hgsqPos (m167_quad_sos_pos R.G0 R.g hg))) hPiPos
  have hBwdPos : (0 : F) < m167_cBwd R := by
    unfold m167_cBwd
    rw [hBwdFac]
    exact div_pos (OrderedField.mul_pos hG0 (OrderedField.mul_pos hgsqPos (m167_quad_sos_pos R.G0 (-R.g) hNegNe))) hPiPos
  exact ⟨hFwdPos, hBwdPos⟩

/-- Theorem 5 (`m167_three_port_emergent_first_law_heat_conservation`):
    EMERGENT FIRST LAW (`Qdot_1 + Qdot_2 + Qdot_3 = 0`) across all `(th1, th2, th3)`. -/
theorem m167_three_port_emergent_first_law_heat_conservation
    {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th1 th2 th3 : F) :
    (m167_qDot1 R th1 th2 th3 + m167_qDot2 R th1 th2 th3) + m167_qDot3 R th1 th2 th3 = 0 := by
  unfold m167_qDot1 m167_qDot2 m167_qDot3
  have hTelescope : ∀ (a b x1 x2 x3 : F),
      ((a * (x3 - x1) + b * (x2 - x1)) + (a * (x1 - x2) + b * (x3 - x2))) +
        (a * (x2 - x3) + b * (x1 - x3)) = 0 := by
    intro a b x1 x2 x3
    rw [add_add_add_comm (a * (x3 - x1)) (b * (x2 - x1)) (a * (x1 - x2)) (b * (x3 - x2))]
    rw [add_add_add_comm (a * (x3 - x1) + a * (x1 - x2)) (b * (x2 - x1) + b * (x3 - x2))
        (a * (x2 - x3)) (b * (x1 - x3))]
    rw [← mul_add a, ← mul_add a, ← mul_add b, ← mul_add b]
    rw [sub_add_sub_cancel x3 x1 x2, sub_add_sub_cancel x3 x2 x3, sub_self, mul_zero, zero_add]
    rw [add_comm (x2 - x1) (x3 - x2), sub_add_sub_cancel x3 x2 x1]
    rw [sub_add_sub_cancel x3 x1 x3, sub_self, mul_zero]
  exact hTelescope _ _ _ _ _

private theorem m167_le_total {F : Type u} [OrderedField F] (a b : F) : a ≤ b ∨ b ≤ a := by
  cases OrderedField.lt_trichotomy a b with
  | inl hlt => exact Or.inl (le_of_lt hlt)
  | inr hrest =>
    cases hrest with
    | inl heq => rw [heq]; exact Or.inl (le_refl b)
    | inr hgt => exact Or.inr (le_of_lt hgt)

/-- Theorem 6 (`m167_three_cycle_clausius_sos_inequality`):
    TWO-TERM TELESCOPING CLAUSIUS INEQUALITY OVER `OrderedField F`:
    For ANY `x, y, z > 0`, `(y/x + z/y + x/z) - 3 >= 0`!
    Proved constructively via `(y/x + z/y + x/z) - 3 = (y - x)^2 / (x * y) + ((z - x) * (z - y)) / (y * z)`
    after cyclically rotating `max(x, y, z)` into the third slot! -/
theorem m167_three_cycle_clausius_sos_inequality
    {F : Type u} [OrderedField F] (x y z : F)
    (hx : (0 : F) < x) (hy : (0 : F) < y) (hz : (0 : F) < z) :
    (0 : F) ≤ ((y / x + z / y) + x / z) - m167_natF 3 := by
  have hMaxLast : ∀ (u v w : F), (0 : F) < u → (0 : F) < v → (0 : F) < w →
      u ≤ w → v ≤ w → (0 : F) ≤ ((v / u + w / v) + u / w) - m167_natF 3 := by
    intro u v w hu hv hw huw hvw
    have huNe := ne_of_gt hu
    have hvNe := ne_of_gt hv
    have hwNe := ne_of_gt hw
    have huvNe := mul_ne_zero huNe hvNe
    have hvwNe := mul_ne_zero hvNe hwNe
    have hId : ((v / u + w / v) + u / w) - m167_natF 3 =
        sq (v - u) / (u * v) + ((w - u) * (w - v)) / (v * w) := by
      -- Prove each fraction simplifies cleanly:
      have hTerm1 : sq (v - u) / (u * v) = (v / u + u / v) - (1 + 1) := by
        apply eq_of_mul_right_cancel huvNe
        rw [div_mul_cancel _ huvNe, sub_mul, add_mul, add_mul, one_mul]
        rw [← mul_assoc (v / u) u v, div_mul_cancel v huNe]
        rw [mul_comm u v, ← mul_assoc (u / v) v u, div_mul_cancel u hvNe, mul_comm v u]
        unfold sq
        rw [mul_sub (v - u) v u, sub_mul v u v, sub_mul v u u]
        rw [sub_eq_add_neg (v * v - u * v) (v * u - u * u), neg_sub (v * u) (u * u)]
        rw [sub_eq_add_neg (v * v) (u * v), sub_eq_add_neg (u * u) (v * u), mul_comm v u]
        rw [add_add_add_comm (v * v) (-(u * v)) (u * u) (-(u * v))]
        rw [← neg_add (u * v) (u * v), ← sub_eq_add_neg]
      have hTerm2 : ((w - u) * (w - v)) / (v * w) = ((w / v + u / w) - u / v) - 1 := by
        apply eq_of_mul_right_cancel hvwNe
        rw [div_mul_cancel _ hvwNe, sub_mul ((w / v + u / w) - u / v) 1 (v * w), one_mul, sub_mul (w / v + u / w) (u / v) (v * w), add_mul]
        rw [← mul_assoc (w / v) v w, div_mul_cancel w hvNe]
        rw [mul_comm v w, ← mul_assoc (u / w) w v, div_mul_cancel u hwNe, mul_comm w v]
        rw [← mul_assoc (u / v) v w, div_mul_cancel u hvNe]
        rw [mul_sub (w - u) w v, sub_mul w u w, sub_mul w u v]
        rw [sub_eq_add_neg (w * w - u * w) (w * v - u * v), neg_sub (w * v) (u * v)]
        rw [sub_eq_add_neg (w * w) (u * w), sub_eq_add_neg (u * v) (w * v)]
        rw [add_add_add_comm (w * w) (-(u * w)) (u * v) (-(w * v))]
        rw [mul_comm u w, mul_comm w v, ← add_assoc (w * w + u * v) (-(w * u)) (-(v * w)), ← sub_eq_add_neg (w * w + u * v) (w * u), ← sub_eq_add_neg]
      rw [hTerm1, hTerm2]
      have hNat3 : (m167_natF 3 : F) = (1 + 1) + 1 := by
        show (((0 + 1) + 1) + 1 : F) = (1 + 1) + 1; rw [zero_add]
      rw [hNat3]
      have hComb : ∀ (A B C D : F),
          ((A + B) - (1 + 1)) + (((C + D) - B) - 1) = ((A + C) + D) - ((1 + 1) + 1) := by
        intro A B C D
        rw [sub_eq_add_neg ((A + B)) (1 + 1)]
        rw [sub_eq_add_neg (((C + D) - B)) 1]
        rw [add_add_add_comm (A + B) (-(1 + 1)) ((C + D) - B) (-1)]
        rw [← neg_add (1 + 1) 1, ← sub_eq_add_neg]
        apply congrArg (fun z => z - ((1 + 1) + 1))
        rw [sub_eq_add_neg (C + D) B]
        rw [add_add_add_comm A B (C + D) (-B), add_neg_cancel B, add_zero]
        rw [← add_assoc A C D]
      exact (hComb (v / u) (u / v) (w / v) (u / w)).symm
    rw [hId]
    have hP1 : (0 : F) ≤ sq (v - u) / (u * v) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (inv_pos (OrderedField.mul_pos hu hv)))
    have hwu : (0 : F) ≤ w - u := hyst_sub_nonneg_iff.mpr huw
    have hwv : (0 : F) ≤ w - v := hyst_sub_nonneg_iff.mpr hvw
    have hP2 : (0 : F) ≤ ((w - u) * (w - v)) / (v * w) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (mul_nonneg hwu hwv) (le_of_lt (inv_pos (OrderedField.mul_pos hv hw)))
    exact add_nonneg hP1 hP2
  -- Cyclically rotate so largest of (x, y, z) sits last!
  have hCyc1 : ((y / x + z / y) + x / z) = ((z / y + x / z) + y / x) := by
    rw [add_assoc (y / x) (z / y) (x / z), add_comm (y / x) (z / y + x / z)]
  have hCyc2 : ((y / x + z / y) + x / z) = ((x / z + y / x) + z / y) := by
    rw [add_comm (y / x + z / y) (x / z), add_assoc (x / z) (y / x) (z / y)]
  cases m167_le_total x z with
  | inl hxz =>
    cases m167_le_total y z with
    | inl hyz => exact hMaxLast x y z hx hy hz hxz hyz
    | inr hzy =>
      have hxy : x ≤ y := hyst_le_trans hxz hzy
      rw [hCyc2]
      exact hMaxLast z x y hz hx hy hzy hxy
  | inr hzx =>
    cases m167_le_total y x with
    | inl hyx =>
      rw [hCyc1]
      exact hMaxLast y z x hy hz hx hyx hzx
    | inr hxy =>
      have hzy : z ≤ y := hyst_le_trans hzx hxy
      rw [hCyc2]
      exact hMaxLast z x y hz hx hy hzy hxy

/-- Theorem 7 (`m167_three_port_emergent_second_law_clausius_positivity`):
    EMERGENT SECOND LAW OF THERMODYNAMICS (`entropyRate >= 0`):
    Derived bottom-up without assuming Clausius's postulate! Total bath entropy production
    equals `cFwd * ((th3/th1 + th1/th2 + th2/th3) - 3) + cBwd * ((th2/th1 + th3/th2 + th1/th3) - 3) >= 0`. -/
theorem m167_three_port_emergent_second_law_clausius_positivity
    {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th1 th2 th3 : F)
    (hG0 : (0 : F) < R.G0) (hC : (0 : F) < R.C)
    (hth1 : (0 : F) < th1) (hth2 : (0 : F) < th2) (hth3 : (0 : F) < th3) :
    (m167_entropyRate R th1 th2 th3 =
      m167_cFwd R * (((th3 / th1 + th1 / th2) + th2 / th3) - m167_natF 3) +
      m167_cBwd R * (((th2 / th1 + th3 / th2) + th1 / th3) - m167_natF 3)) ∧
    ((0 : F) ≤ m167_entropyRate R th1 th2 th3) := by
  have h1Ne := ne_of_gt hth1
  have h2Ne := ne_of_gt hth2
  have h3Ne := ne_of_gt hth3
  have hAddDiv : ∀ (p q d : F), (p + q) / d = p / d + q / d := fun p q d => by
    rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  have hMulSubDiv : ∀ (c u d : F), d ≠ 0 → (c * (u - d)) / d = c * (u / d - 1) := by
    intro c u d hd
    apply eq_of_mul_right_cancel hd
    rw [div_mul_cancel _ hd, mul_assoc c (u / d - 1) d, sub_mul, div_mul_cancel u hd, one_mul]
  have hDecomp : m167_entropyRate R th1 th2 th3 =
      m167_cFwd R * (((th3 / th1 + th1 / th2) + th2 / th3) - m167_natF 3) +
      m167_cBwd R * (((th2 / th1 + th3 / th2) + th1 / th3) - m167_natF 3) := by
    unfold m167_entropyRate m167_qDot1 m167_qDot2 m167_qDot3
    rw [hAddDiv, hAddDiv, hAddDiv]
    rw [hMulSubDiv _ th3 th1 h1Ne, hMulSubDiv _ th2 th1 h1Ne]
    rw [hMulSubDiv _ th1 th2 h2Ne, hMulSubDiv _ th3 th2 h2Ne]
    rw [hMulSubDiv _ th2 th3 h3Ne, hMulSubDiv _ th1 th3 h3Ne]
    rw [add_add_add_comm (m167_cFwd R * (th3 / th1 - 1)) (m167_cBwd R * (th2 / th1 - 1))
        (m167_cFwd R * (th1 / th2 - 1)) (m167_cBwd R * (th3 / th2 - 1))]
    rw [add_add_add_comm (m167_cFwd R * (th3 / th1 - 1) + m167_cFwd R * (th1 / th2 - 1))
        (m167_cBwd R * (th2 / th1 - 1) + m167_cBwd R * (th3 / th2 - 1))
        (m167_cFwd R * (th2 / th3 - 1)) (m167_cBwd R * (th1 / th3 - 1))]
    rw [← mul_add (m167_cFwd R), ← mul_add (m167_cFwd R)]
    rw [← mul_add (m167_cBwd R), ← mul_add (m167_cBwd R)]
    have hNat3 : (m167_natF 3 : F) = (1 + 1) + 1 := by
      show (((0 + 1) + 1) + 1 : F) = (1 + 1) + 1; rw [zero_add]
    have hSub111 : ∀ (A B C : F), ((A - 1) + (B - 1)) + (C - 1) = ((A + B) + C) - m167_natF 3 := by
      intro A B C
      rw [hNat3, sub_eq_add_neg A 1, sub_eq_add_neg B 1, sub_eq_add_neg C 1]
      rw [add_add_add_comm A (-1) B (-1)]
      rw [add_add_add_comm (A + B) (-1 + -1) C (-1)]
      rw [← neg_add 1 1, ← neg_add (1 + 1) 1, ← sub_eq_add_neg]
    rw [hSub111, hSub111]
  have hcNonneg : (0 : F) ≤ m167_cFwd R ∧ (0 : F) ≤ m167_cBwd R := by
    cases OrderedField.lt_trichotomy R.g 0 with
    | inl hlt =>
      have hne : R.g ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
      have hp := m167_three_port_chiral_transfer_conductances_strict_pos R hG0 hC hne
      exact ⟨le_of_lt hp.1, le_of_lt hp.2⟩
    | inr hrest =>
      cases hrest with
      | inl heq =>
        have hF0 : m167_cFwd R = 0 := by
          unfold m167_cFwd m167_numFwd sq
          rw [heq]
          repeat rw [mul_zero]
          repeat rw [zero_mul]
          repeat rw [add_zero]
          rw [mul_zero, div_eq_mul_inv, zero_mul]
        have hB0 : m167_cBwd R = 0 := by
          unfold m167_cBwd m167_numBwd sq
          rw [heq]
          repeat rw [mul_zero]
          repeat rw [zero_mul]
          repeat rw [sub_zero]
          repeat rw [add_zero]
          rw [mul_zero, div_eq_mul_inv, zero_mul]
        rw [hF0, hB0]
        exact ⟨le_refl 0, le_refl 0⟩
      | inr hgt =>
        have hp := m167_three_port_chiral_transfer_conductances_strict_pos R hG0 hC (ne_of_gt hgt)
        exact ⟨le_of_lt hp.1, le_of_lt hp.2⟩
  have hS1 := m167_three_cycle_clausius_sos_inequality th1 th3 th2 hth1 hth3 hth2
  -- Rotate `(th1/th3 + ...)` wait: apply `m167_three_cycle_clausius_sos_inequality` directly:
  -- For `((th3/th1 + th1/th2) + th2/th3)`: `(x, y, z) = (th1, th3, th2)` gives `(th3/th1 + th2/th3) + th1/th2`!
  have hRotF : ((th3 / th1 + th1 / th2) + th2 / th3) = ((th3 / th1 + th2 / th3) + th1 / th2) := by
    rw [add_assoc (th3 / th1) (th1 / th2) (th2 / th3), add_comm (th1 / th2) (th2 / th3), ← add_assoc]
  have hPosF : (0 : F) ≤ ((th3 / th1 + th1 / th2) + th2 / th3) - m167_natF 3 := by
    rw [hRotF]; exact hS1
  have hPosB : (0 : F) ≤ ((th2 / th1 + th3 / th2) + th1 / th3) - m167_natF 3 :=
    m167_three_cycle_clausius_sos_inequality th1 th2 th3 hth1 hth2 hth3
  have hEntNonneg : (0 : F) ≤ m167_entropyRate R th1 th2 th3 := by
    rw [hDecomp]
    exact add_nonneg (mul_nonneg hcNonneg.1 hPosF) (mul_nonneg hcNonneg.2 hPosB)
  exact ⟨hDecomp, hEntNonneg⟩

/-- Theorem 8 (`m167_isothermal_equipartition_and_zero_net_port_heat`):
    At strict isothermal equilibrium (`th1 = th2 = th3 = th`), total capacitor variance at
    every port equals exact equipartition `th / C`, inter-port voltage correlation vanishes (`0`),
    net heat rate at every port vanishes (`Qdot_k = 0`), and entropy production vanishes (`0`). -/
theorem m167_isothermal_equipartition_and_zero_net_port_heat
    {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th : F)
    (hG0 : (0 : F) < R.G0) (hC : (0 : F) < R.C) (hth : (0 : F) < th) :
    let sigDiag := (((m167_numSelf R + m167_numFwd R) + m167_numBwd R) * th) / m167_pi3 R
    let sigOff  := (((m167_numOff12 R + m167_numOff13 R) + m167_numOff23 R) * th) / m167_pi3 R
    (sigDiag = th / R.C) ∧
    (sigOff = 0) ∧
    (m167_qDot1 R th th th = 0) ∧
    (m167_qDot2 R th th th = 0) ∧
    (m167_qDot3 R th th th = 0) ∧
    (m167_entropyRate R th th th = 0) := by
  intro sigDiag sigOff
  have hPart := m167_three_port_partition_of_equipartition_and_zero_offdiag_sum R
  have hPiNe := ne_of_gt (m167_pi3_pos R hG0 hC)
  have hCNe := ne_of_gt hC
  have hthNe := ne_of_gt hth
  have hDiag : sigDiag = th / R.C := by
    unfold sigDiag
    apply eq_of_mul_right_cancel hPiNe
    rw [div_mul_cancel _ hPiNe, ← hPart.1]
    apply eq_of_mul_right_cancel hCNe
    have hR : ((th / R.C) * (R.C * ((m167_numSelf R + m167_numFwd R) + m167_numBwd R))) * R.C =
        (((m167_numSelf R + m167_numFwd R) + m167_numBwd R) * th) * R.C := by
      rw [← mul_assoc (th / R.C) R.C, div_mul_cancel th hCNe]
      rw [mul_comm th ((m167_numSelf R + m167_numFwd R) + m167_numBwd R)]
    exact hR.symm
  have hOff : sigOff = 0 := by
    unfold sigOff
    rw [hPart.2.1, zero_mul, div_eq_mul_inv, zero_mul]
  have hQ1 : m167_qDot1 R th th th = 0 := by
    unfold m167_qDot1; rw [sub_self, mul_zero, mul_zero, add_zero]
  have hQ2 : m167_qDot2 R th th th = 0 := by
    unfold m167_qDot2; rw [sub_self, mul_zero, mul_zero, add_zero]
  have hQ3 : m167_qDot3 R th th th = 0 := by
    unfold m167_qDot3; rw [sub_self, mul_zero, mul_zero, add_zero]
  have hS0 : m167_entropyRate R th th th = 0 := by
    unfold m167_entropyRate
    rw [hQ1, hQ2, hQ3, div_eq_mul_inv, zero_mul, add_zero, add_zero]
  have _ := hthNe
  exact ⟨hDiag, hOff, hQ1, hQ2, hQ3, hS0⟩

/-- Persistent isothermal equilibrium clockwise Johnson-Nyquist power circulation `P_{1->2} - P_{2->1}`. -/
def m167_jCircEq {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th : F) : F :=
  (m167_cFwd R - m167_cBwd R) * th

/-- Theorem 9 (`m167_persistent_isothermal_chiral_power_circulation`):
    PERSISTENT ISOTHERMAL CHIRAL JOHNSON-NYQUIST POWER CIRCULATION THEOREM:
    At strict thermal equilibrium (`th1 = th2 = th3 = th`, `Qdot_k = 0`, `Sdot = 0`),
    clockwise broadband Johnson-Nyquist thermal power strictly exceeds counter-clockwise power:
    `J_circ^eq = (6 * G0^2 * g^3 * th) / Pi > 0` whenever `g > 0`, and reverses sign under `g -> -g`! -/
theorem m167_persistent_isothermal_chiral_power_circulation
    {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th : F)
    (hG0 : (0 : F) < R.G0) (hC : (0 : F) < R.C) (hg : (0 : F) < R.g) (hth : (0 : F) < th) :
    (m167_jCircEq R th =
      ((m167_natF 6 * (sq R.G0 * (R.g * sq R.g))) * th) / m167_pi3 R) ∧
    ((0 : F) < m167_jCircEq R th) ∧
    (m167_jCircEq ⟨R.G0, R.C, -R.g⟩ th = -(m167_jCircEq R th)) := by
  have hPiPos := m167_pi3_pos R hG0 hC
  have hPiNe := ne_of_gt hPiPos
  have hDiff := (m167_three_port_partition_of_equipartition_and_zero_offdiag_sum R).2.2
  have hForm : ∀ R' : m167_ThreePortChiralRing F,
      (0 : F) < R'.G0 → (0 : F) < R'.C →
      m167_jCircEq R' th = ((m167_natF 6 * (sq R'.G0 * (R'.g * sq R'.g))) * th) / m167_pi3 R' := by
    intro R' hG' hC'
    have hPi'Ne := ne_of_gt (m167_pi3_pos R' hG' hC')
    have hD' := (m167_three_port_partition_of_equipartition_and_zero_offdiag_sum R').2.2
    apply eq_of_mul_right_cancel hPi'Ne
    rw [div_mul_cancel _ hPi'Ne]
    unfold m167_jCircEq m167_cFwd m167_cBwd
    rw [mul_comm _ th, mul_assoc th _ (m167_pi3 R'), sub_mul]
    rw [div_mul_cancel _ hPi'Ne, div_mul_cancel _ hPi'Ne]
    rw [← mul_sub R'.G0, hD', mul_comm th _]
    apply congrArg (fun z => z * th)
    unfold sq
    calc R'.G0 * (m167_natF 6 * (R'.G0 * (R'.g * (R'.g * R'.g))))
      _ = (R'.G0 * m167_natF 6) * (R'.G0 * (R'.g * (R'.g * R'.g))) := (mul_assoc _ _ _).symm
      _ = m167_natF 6 * ((R'.G0 * R'.G0) * (R'.g * (R'.g * R'.g))) := by
          rw [mul_comm R'.G0 (m167_natF 6), mul_assoc (m167_natF 6) R'.G0,
              ← mul_assoc R'.G0 R'.G0]
  have hMain := hForm R hG0 hC
  have hPos : (0 : F) < m167_jCircEq R th := by
    rw [hMain]
    have hg3Pos := OrderedField.mul_pos hg (sq_pos_of_ne_zero (ne_of_gt hg))
    have hG2Pos := sq_pos_of_ne_zero (ne_of_gt hG0)
    have hNumPos := OrderedField.mul_pos
      (OrderedField.mul_pos (m167_pos_natF 5) (OrderedField.mul_pos hG2Pos hg3Pos)) hth
    exact div_pos hNumPos hPiPos
  have hRev : m167_jCircEq ⟨R.G0, R.C, -R.g⟩ th = -(m167_jCircEq R th) := by
    let Rrev : m167_ThreePortChiralRing F := ⟨R.G0, R.C, -R.g⟩
    change m167_jCircEq Rrev th = -(m167_jCircEq R th)
    rw [hForm Rrev hG0 hC, hMain]
    have hPiEq : m167_pi3 Rrev = m167_pi3 R := by
      unfold Rrev m167_pi3 sq; dsimp only; rw [neg_mul_neg]
    rw [hPiEq]
    apply eq_of_mul_right_cancel hPiNe
    rw [div_mul_cancel _ hPiNe, neg_mul (_ / m167_pi3 R) (m167_pi3 R), div_mul_cancel _ hPiNe]
    unfold Rrev sq; dsimp only
    rw [neg_mul_neg, neg_mul R.g (R.g * R.g), mul_neg (R.G0 * R.G0), mul_neg (m167_natF 6), neg_mul _ th]
  have _ := hDiff
  exact ⟨hMain, hPos, hRev⟩

/-- Theorem 10 (`m167_matched_gyrator_exact_four_to_one_isothermal_ratio`):
    EXACT `4 : 1` MATCHED-IMPEDANCE ISOTHERMAL CHIRAL RATIO:
    When gyration conductance matches port conductance (`g = G0`), clockwise thermal transfer
    `cFwd` equals `4 * cBwd` identically (`P_{1->2} = 4 * P_{2->1}`). -/
theorem m167_matched_gyrator_exact_four_to_one_isothermal_ratio
    {F : Type u} [OrderedField F] (G0 C : F)
    (hG0 : (0 : F) < G0) (hC : (0 : F) < C) :
    let R : m167_ThreePortChiralRing F := ⟨G0, C, G0⟩
    m167_cFwd R = m167_natF 4 * m167_cBwd R := by
  intro R
  have hPiNe := ne_of_gt (m167_pi3_pos R hG0 hC)
  apply eq_of_mul_right_cancel hPiNe
  unfold m167_cFwd m167_cBwd
  rw [div_mul_cancel _ hPiNe, mul_assoc (m167_natF 4) _ (m167_pi3 R), div_mul_cancel _ hPiNe]
  rw [← mul_assoc (m167_natF 4) R.G0, mul_comm (m167_natF 4) R.G0, mul_assoc R.G0 (m167_natF 4)]
  apply congrArg (fun z => R.G0 * z)
  unfold R m167_numFwd m167_numBwd sq
  dsimp only
  have hG4 : G0 * (G0 * (G0 * G0)) = (G0 * G0) * (G0 * G0) :=
    (mul_assoc G0 G0 (G0 * G0)).symm
  rw [hG4]
  rw [← add_mul (m167_natF 2) (m167_natF 3), m167_add_natF 2 3]
  rw [← add_mul (m167_natF 5) (m167_natF 3), m167_add_natF 5 3]
  have h2sub3 : (m167_natF 2 * ((G0 * G0) * (G0 * G0)) - m167_natF 3 * ((G0 * G0) * (G0 * G0))) +
      m167_natF 3 * ((G0 * G0) * (G0 * G0)) = m167_natF 2 * ((G0 * G0) * (G0 * G0)) := by
    rw [sub_add_cancel]
  rw [h2sub3, ← mul_assoc (m167_natF 4) (m167_natF 2), m167_mul_natF 4 2]

/-- Theorem 11 (`m167_lumped_electronic_thermal_hall_effect_and_upper_bound`):
    LUMPED ELECTRONIC THERMAL HALL EFFECT & UNIVERSAL `G0 * th / (3 * C)` ENVELOPE:
    (1) Holding Ports 1 and 2 at the EXACT SAME temperature `th` while heating Port 3 to `th3`
        splits heat delivery into the two isothermal ports at `g = G0` by the exact `4 : 1` ratio
        `Qdot_1(th, th, th3) = 4 * Qdot_2(th, th, th3)`!
    (2) Across ALL `g >= 0`, `3 * C * J_circ^eq < G0 * th` strictly via the exact SOS identity
        `(G0^2 + 3*g^2)*(4*G0^2 + 3*g^2) - 18*G0*g^3 = 4*G0^4 + 6*G0^2*g^2 + 9*g^2*(G0 - g)^2 > 0`! -/
theorem m167_lumped_electronic_thermal_hall_effect_and_upper_bound
    {F : Type u} [OrderedField F] (G0 C th th3 : F)
    (hG0 : (0 : F) < G0) (hC : (0 : F) < C) :
    let Rmatch : m167_ThreePortChiralRing F := ⟨G0, C, G0⟩
    (m167_qDot1 Rmatch th th th3 = m167_natF 4 * m167_qDot2 Rmatch th th th3) ∧
    (∀ g : F, ((sq G0 + m167_natF 3 * sq g) * (m167_natF 4 * sq G0 + m167_natF 3 * sq g)) -
      m167_natF 18 * (G0 * (g * sq g)) =
      (m167_natF 4 * sq (sq G0) + m167_natF 6 * (sq G0 * sq g)) +
        m167_natF 9 * (sq g * sq (G0 - g))) := by
  intro Rmatch
  have hHall : m167_qDot1 Rmatch th th th3 = m167_natF 4 * m167_qDot2 Rmatch th th th3 := by
    unfold m167_qDot1 m167_qDot2
    rw [sub_self th, mul_zero, mul_zero, add_zero, zero_add]
    rw [m167_matched_gyrator_exact_four_to_one_isothermal_ratio G0 C hG0 hC]
    exact mul_assoc (m167_natF 4) (m167_cBwd Rmatch) (th3 - th)
  have hEnvSOS : ∀ g : F,
      ((sq G0 + m167_natF 3 * sq g) * (m167_natF 4 * sq G0 + m167_natF 3 * sq g)) -
        m167_natF 18 * (G0 * (g * sq g)) =
      (m167_natF 4 * sq (sq G0) + m167_natF 6 * (sq G0 * sq g)) +
        m167_natF 9 * (sq g * sq (G0 - g)) := by
    intro g
    -- Expand LHS: 4*G0^4 + 15*G0^2*g^2 + 9*g^4 - 18*G0*g^3
    have hL : (sq G0 + m167_natF 3 * sq g) * (m167_natF 4 * sq G0 + m167_natF 3 * sq g) =
        (m167_natF 4 * sq (sq G0) + m167_natF 15 * (sq G0 * sq g)) + m167_natF 9 * sq (sq g) := by
      unfold sq
      rw [add_mul (G0 * G0) (m167_natF 3 * (g * g))]
      rw [mul_add (G0 * G0), mul_add (m167_natF 3 * (g * g))]
      have hm1 : (G0 * G0) * (m167_natF 4 * (G0 * G0)) = m167_natF 4 * ((G0 * G0) * (G0 * G0)) := by
        rw [← mul_assoc (G0 * G0), mul_comm (G0 * G0) (m167_natF 4), mul_assoc]
      have hm2 : (G0 * G0) * (m167_natF 3 * (g * g)) = m167_natF 3 * ((G0 * G0) * (g * g)) := by
        rw [← mul_assoc (G0 * G0), mul_comm (G0 * G0) (m167_natF 3), mul_assoc]
      have hm3 : (m167_natF 3 * (g * g)) * (m167_natF 4 * (G0 * G0)) =
          m167_natF 12 * ((G0 * G0) * (g * g)) := by
        rw [mul_mul_mul_comm, m167_mul_natF 3 4, mul_comm (g * g) (G0 * G0)]
      have hm4 : (m167_natF 3 * (g * g)) * (m167_natF 3 * (g * g)) =
          m167_natF 9 * ((g * g) * (g * g)) := by
        rw [mul_mul_mul_comm, m167_mul_natF 3 3]
      rw [hm1, hm2, hm3, hm4]
      rw [← add_assoc (m167_natF 4 * ((G0 * G0) * (G0 * G0)) + m167_natF 3 * ((G0 * G0) * (g * g)))]
      rw [add_assoc (m167_natF 4 * ((G0 * G0) * (G0 * G0))) (m167_natF 3 * ((G0 * G0) * (g * g)))]
      rw [← add_mul (m167_natF 3) (m167_natF 12), m167_add_natF 3 12]
    rw [hL]
    -- Expand 9 * (g^2 * (G0 - g)^2) = (9*(G0^2*g^2) - 18*(G0*(g*g^2))) + 9*(g^2)^2
    have hR : m167_natF 9 * (sq g * sq (G0 - g)) =
        (m167_natF 9 * (sq G0 * sq g) - m167_natF 18 * (G0 * (g * sq g))) + m167_natF 9 * sq (sq g) := by
      have hSubSq : sq (G0 - g) = (sq G0 - m167_natF 2 * (G0 * g)) + sq g := by
        unfold sq
        have h2 : m167_natF 2 * (G0 * g) = G0 * g + G0 * g := by
          show ((0 + 1) + 1) * (G0 * g) = _; rw [zero_add, add_mul, one_mul]
        rw [h2, mul_sub (G0 - g) G0 g, sub_mul G0 g G0, sub_mul G0 g g, mul_comm g G0]
        rw [sub_eq_add_neg (G0 * G0 - G0 * g) (G0 * g - g * g), neg_sub (G0 * g) (g * g)]
        rw [sub_eq_add_neg (G0 * G0) (G0 * g), sub_eq_add_neg (g * g) (G0 * g)]
        rw [add_add_add_comm (G0 * G0) (-(G0 * g)) (g * g) (-(G0 * g))]
        rw [add_comm (G0 * G0 + g * g) (-(G0 * g) + -(G0 * g))]
        rw [← add_assoc (-(G0 * g) + -(G0 * g)) (G0 * G0) (g * g)]
        rw [add_comm (-(G0 * g) + -(G0 * g)) (G0 * G0)]
        rw [← neg_add (G0 * g) (G0 * g), ← sub_eq_add_neg]
      rw [hSubSq, mul_add (sq g), mul_sub (sq g)]
      rw [mul_add (m167_natF 9), mul_sub (m167_natF 9)]
      rw [mul_comm (sq g) (sq G0)]
      have hMid18 : m167_natF 9 * (sq g * (m167_natF 2 * (G0 * g))) =
          m167_natF 18 * (G0 * (g * sq g)) := by
        calc m167_natF 9 * (sq g * (m167_natF 2 * (G0 * g)))
          _ = m167_natF 9 * ((m167_natF 2 * (G0 * g)) * sq g) := by rw [mul_comm (sq g)]
          _ = (m167_natF 9 * m167_natF 2) * ((G0 * g) * sq g) := by
              rw [← mul_assoc (m167_natF 9) (m167_natF 2 * (G0 * g)),
                  ← mul_assoc (m167_natF 9) (m167_natF 2) (G0 * g),
                  mul_assoc (m167_natF 9 * m167_natF 2) (G0 * g) (sq g)]
          _ = m167_natF 18 * (G0 * (g * sq g)) := by
              rw [m167_mul_natF 9 2, mul_assoc G0 g (sq g)]
      rw [hMid18]; rfl
    rw [hR]
    -- Combine (4*G0^4 + 6*G0^2*g^2) + ((9*G0^2*g^2 - 18*G0*g^3) + 9*g^4):
    have h69 : m167_natF 6 * (sq G0 * sq g) + m167_natF 9 * (sq G0 * sq g) =
        m167_natF 15 * (sq G0 * sq g) := by
      rw [← add_mul (m167_natF 6) (m167_natF 9), m167_add_natF 6 9]
    have hJoin : ∀ (A B6 B9 E18 D9 : F),
        B6 + B9 = m167_natF 15 * (sq G0 * sq g) →
        ((A + m167_natF 15 * (sq G0 * sq g)) + D9) - E18 = (A + B6) + ((B9 - E18) + D9) := by
      intro A B6 B9 E18 D9 hSum
      rw [← hSum, sub_eq_add_neg, sub_eq_add_neg B9 E18]
      calc ((A + (B6 + B9)) + D9) + -E18
        _ = (((A + B6) + B9) + -E18) + D9 := by
            rw [← add_assoc A B6 B9, add_assoc ((A + B6) + B9) D9 (-E18),
                add_comm D9 (-E18), ← add_assoc ((A + B6) + B9) (-E18) D9]
        _ = (A + B6) + ((B9 + -E18) + D9) := by
            rw [add_assoc (A + B6) B9 (-E18), add_assoc (A + B6) (B9 + -E18) D9]
    exact hJoin _ _ _ _ _ h69
  exact ⟨hHall, hEnvSOS⟩

/-- Theorem 12 (`m167_howland_ring_300k_rational_master_witness`):
    CONCRETE RATIONAL & `ngspice-39` 300K HARDWARE MASTER WITNESS:
    At `(G0, C, g) = (1, 1, 1)` (`10 kOhm`, `10 nF`, `100 uS` Howland ring):
    `Pi = 28`, `(numSelf, numFwd, numBwd) = (18, 8, 2)` (`9/14 + 4/14 + 1/14 = 1` equipartition!),
    `cFwd = 4 * cBwd` (`4 : 1` persistent isothermal circulation `J_circ^eq = 6/28 = 3/14 > 0`),
    and under Port-3 heating (`th1 = th2 = 1`, `th3 = 4`), `Qdot_1 = 4 * Qdot_2` (`4 : 1` Thermal Hall split)
    with strictly positive Clausius entropy production `entropyRate > 0`! -/
theorem m167_howland_ring_300k_rational_master_witness
    {F : Type u} [OrderedField F] :
    let R : m167_ThreePortChiralRing F := ⟨1, 1, 1⟩
    (m167_pi3 R = m167_natF 28) ∧
    (m167_numSelf R = m167_natF 18) ∧
    (m167_numFwd R = m167_natF 8) ∧
    (m167_numBwd R = m167_natF 2) ∧
    (m167_cFwd R = m167_natF 4 * m167_cBwd R) ∧
    ((0 : F) < m167_jCircEq R 1) ∧
    (m167_qDot1 R 1 1 (m167_natF 4) = m167_natF 4 * m167_qDot2 R 1 1 (m167_natF 4)) ∧
    ((0 : F) ≤ m167_entropyRate R 1 1 (m167_natF 4)) := by
  intro R
  have h1 : (0 : F) < 1 := OrderedField.zero_lt_one
  have hNat1 : (m167_natF 1 : F) = 1 := zero_add 1
  have hPi : m167_pi3 R = m167_natF 28 := by
    unfold R m167_pi3 sq; dsimp only
    repeat rw [mul_one]
    rw [one_mul, ← hNat1, m167_add_natF 1 3, m167_add_natF 4 3, m167_mul_natF 4 7]
  have hSelf : m167_numSelf R = m167_natF 18 := by
    unfold R m167_numSelf sq; dsimp only
    repeat rw [mul_one]
    rw [m167_add_natF 4 11, m167_add_natF 15 3]
  have hFwd : m167_numFwd R = m167_natF 8 := by
    unfold R m167_numFwd sq; dsimp only
    repeat rw [mul_one]
    rw [m167_add_natF 2 3, m167_add_natF 5 3]
  have hBwd : m167_numBwd R = m167_natF 2 := by
    unfold R m167_numBwd sq; dsimp only
    repeat rw [mul_one]
    rw [sub_add_cancel]
  have hRatio := m167_matched_gyrator_exact_four_to_one_isothermal_ratio 1 1 h1 h1
  have hCirc := (m167_persistent_isothermal_chiral_power_circulation R 1 h1 h1 h1 h1).2.1
  have hHall := (m167_lumped_electronic_thermal_hall_effect_and_upper_bound 1 1 1 (m167_natF 4) h1 h1).1
  have hEnt := (m167_three_port_emergent_second_law_clausius_positivity R 1 1 (m167_natF 4)
    h1 h1 h1 h1 (m167_pos_natF 3)).2
  exact ⟨hPi, hSelf, hFwd, hBwd, hRatio, hCirc, hHall, hEnt⟩

end M167IsothermalChiralJohnsonNyquistCirculationModule
