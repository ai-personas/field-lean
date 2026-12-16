/-! ## Module 6: Complete Resolution of the Two-Capacitor Paradox from Root Physical Constants -/

section TwoCapacitorParadoxResolution

variable {F : Type u} [OrderedField F]

structure LoopParams (F : Type u) [OrderedField F] where
  C1  : F
  C2  : F
  L   : F
  R   : F
  hC1 : (0 : F) < C1
  hC2 : (0 : F) < C2
  hL  : (0 : F) < L
  hR  : (0 : F) ≤ R

/-- **Direct Bridge from Root Continuum Physics (`mkPhysicalLoopParams`)**:
    Constructs `LoopParams F` directly from plate geometry + dielectric permittivity
    (`C_k = eps_k * A_k / d_k` with `eps_k, A_k, d_k > 0`) and `RawWireExperiment`
    (`μ₀ > 0, m_e > 0`), proving `C1 > 0, C2 > 0, L > 0, R ≥ 0` from the root axioms! -/
def mkPhysicalLoopParams {N2 : Nat}
    (eps1 A1 d1 eps2 A2 d2 : F)
    (he1 : (0 : F) < eps1) (hA1 : (0 : F) < A1) (hd1 : (0 : F) < d1)
    (he2 : (0 : F) < eps2) (hA2 : (0 : F) < A2) (hd2 : (0 : F) < d2)
    (W : RawWireExperiment F N2) : LoopParams F :=
  let hw := root_loop_inductance_pos W
  { C1  := (eps1 * A1) / d1
    C2  := (eps2 * A2) / d2
    L   := totalWireInductance W
    R   := totalWireResistance W
    hC1 := div_pos (OrderedField.mul_pos he1 hA1) hd1
    hC2 := div_pos (OrderedField.mul_pos he2 hA2) hd2
    hL  := hw.2.2.1
    hR  := hw.2.2.2 }

structure LoopState (F : Type u) where
  q1   : F
  q2   : F
  v1   : F
  v2   : F
  i    : F
  dq1  : F
  dq2  : F
  di   : F
  dPhi : F

/-- Raw laboratory laws for two capacitors connected in a closed conducting loop:
    1. Continuity: `dq1 = -i`, `dq2 = i`
    2. Coulomb: `v1 = q1 / C1`, `v2 = q2 / C2`
    3. Ohm + Faraday induction + Biot-Savart: `v1 - v2 - R * i = dPhi` and `dPhi = L * di`. -/
structure RawTwoCapLaws (C1 C2 L R : F) (s : LoopState F) : Prop where
  dq1_eq  : s.dq1 = -s.i
  dq2_eq  : s.dq2 = s.i
  v1_eq   : s.v1 = s.q1 / C1
  v2_eq   : s.v2 = s.q2 / C2
  faraday : (s.v1 - s.v2) - R * s.i = s.dPhi
  biot    : s.dPhi = L * s.di

/-- **Theorem 6.1 (`naive_kvl_contradiction`)**:
    Assuming textbook ideal zero-inductance, zero-resistance wires (`L = 0` and `R = 0`)
    forces `q1 / C1 = q2 / C2`, directly contradicting unequal initial voltages! -/
theorem naive_kvl_contradiction {C1 C2 : F} {s : LoopState F}
    (h_laws : RawTwoCapLaws C1 C2 0 0 s)
    (h_unequal : s.q1 / C1 ≠ s.q2 / C2) :
    False := by
  have h_v0 : s.v1 - s.v2 = 0 := by
    calc s.v1 - s.v2
      _ = (s.v1 - s.v2) - (0 : F) * s.i := by rw [zero_mul, sub_zero]
      _ = s.dPhi := h_laws.faraday
      _ = (0 : F) * s.di := h_laws.biot
      _ = 0 := zero_mul s.di
  have hv : s.v1 = s.v2 := sub_eq_zero_iff.mp h_v0
  apply h_unequal
  rw [← h_laws.v1_eq, hv, h_laws.v2_eq]

/-- **Theorem 6.2 (`well_posed_initial_acceleration`)**:
    Under root-proved `L > 0`, ANY unequal initial charges `(q1, q2)` at rest (`i = 0`)
    satisfy `RawTwoCapLaws` consistently with unique finite initial current acceleration
    `di = (q1/C1 - q2/C2) / L ≠ 0`. Zero paradox at `t = 0`! -/
def initialRestState (p : LoopParams F) (q1 q2 : F) : LoopState F :=
  { q1   := q1
    q2   := q2
    v1   := q1 / p.C1
    v2   := q2 / p.C2
    i    := 0
    dq1  := -(0 : F)
    dq2  := 0
    di   := (q1 / p.C1 - q2 / p.C2) / p.L
    dPhi := q1 / p.C1 - q2 / p.C2 }

theorem well_posed_initial_acceleration (p : LoopParams F) (q1 q2 : F) :
    RawTwoCapLaws p.C1 p.C2 p.L p.R (initialRestState p q1 q2) ∧
    (q1 / p.C1 ≠ q2 / p.C2 → (initialRestState p q1 q2).di ≠ 0) := by
  have hL : p.L ≠ 0 := ne_of_gt p.hL
  constructor
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · show (q1 / p.C1 - q2 / p.C2) - p.R * 0 = q1 / p.C1 - q2 / p.C2
      rw [mul_zero, sub_zero]
    · show q1 / p.C1 - q2 / p.C2 = p.L * ((q1 / p.C1 - q2 / p.C2) / p.L)
      exact (mul_div_cancel_left _ hL).symm
  · intro h_neq h_di0
    apply h_neq
    apply sub_eq_zero_iff.mp
    calc q1 / p.C1 - q2 / p.C2
      _ = p.L * (initialRestState p q1 q2).di := (mul_div_cancel_left _ hL).symm
      _ = p.L * 0 := by rw [h_di0]
      _ = 0 := mul_zero p.L

/-- **Theorem 6.3 (`emergent_two_cap_charge_conservation`)**:
    `dq1 + dq2 = 0` emerges from `RawTwoCapLaws`. -/
theorem emergent_two_cap_charge_conservation {C1 C2 L R : F} {s : LoopState F}
    (h : RawTwoCapLaws C1 C2 L R s) :
    s.dq1 + s.dq2 = 0 := by
  rw [h.dq1_eq, h.dq2_eq, neg_add_cancel]

/-- **Theorem 6.4 (`emergent_two_cap_power_identity`)**:
    Purely by multiplying Faraday's loop law by `i` and substituting continuity & Coulomb's law,
    `(q1 / C1) * dq1 + (q2 / C2) * dq2 + L * i * di + R * i^2 = 0` emerges as an exact theorem! -/
theorem emergent_two_cap_power_identity {C1 C2 L R : F} {s : LoopState F}
    (h : RawTwoCapLaws C1 C2 L R s) :
    ((s.q1 / C1) * s.dq1 + (s.q2 / C2) * s.dq2) + L * s.i * s.di + R * sq s.i = 0 := by
  have h_loop_i : ((s.v1 - s.v2) - R * s.i) * s.i = (L * s.di) * s.i :=
    congrArg (fun x => x * s.i) (h.faraday.trans h.biot)
  have hL_comm : L * s.i * s.di = (L * s.di) * s.i := by
    rw [mul_assoc L s.i s.di, mul_comm s.i s.di, ← mul_assoc L s.di s.i]
  have h_cancel : ∀ A B C : F, ((-(A) + B) + ((A - B) - C)) + C = 0 := by
    intro A B C
    calc ((-(A) + B) + ((A - B) - C)) + C
      _ = (-(A) + B) + (((A - B) - C) + C) := add_assoc _ _ C
      _ = (-(A) + B) + (A - B) := by rw [sub_add_cancel (A - B) C]
      _ = (B - A) + (A - B) := by rw [add_comm (-A) B, ← sub_eq_add_neg]
      _ = B - B := sub_add_sub_cancel B A B
      _ = 0 := sub_self B
  unfold sq
  calc ((s.q1 / C1) * s.dq1 + (s.q2 / C2) * s.dq2) + L * s.i * s.di + R * (s.i * s.i)
    _ = ((-(s.v1 * s.i) + s.v2 * s.i) + ((s.v1 - s.v2) - R * s.i) * s.i) + (R * s.i) * s.i := by
        rw [← h.v1_eq, ← h.v2_eq, h.dq1_eq, h.dq2_eq, mul_neg, hL_comm, ← h_loop_i,
            ← mul_assoc R s.i s.i]
    _ = ((-(s.v1 * s.i) + s.v2 * s.i) + ((s.v1 * s.i - s.v2 * s.i) - (R * s.i) * s.i)) +
        (R * s.i) * s.i := by
        rw [sub_mul (s.v1 - s.v2) (R * s.i) s.i, sub_mul s.v1 s.v2 s.i]
    _ = 0 := h_cancel (s.v1 * s.i) (s.v2 * s.i) ((R * s.i) * s.i)

def capQuadratic (C1 C2 q1 q2 : F) : F :=
  sq q1 / (2 * C1) + sq q2 / (2 * C2)

/-- **Theorem 6.5 (`exact_two_cap_quadratic_gap`)**:
    Exact algebraic decomposition over any `OrderedField F` (`C1 > 0, C2 > 0`):
    `(q1^2 / (2*C1) + q2^2 / (2*C2)) - (q1 + q2)^2 / (2*(C1 + C2)) = (C1*C2 / (2*(C1 + C2))) * (q1/C1 - q2/C2)^2`. -/
theorem exact_two_cap_quadratic_gap {C1 C2 : F} (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2)
    (q1 q2 : F) :
    capQuadratic C1 C2 q1 q2 - sq (q1 + q2) / (2 * (C1 + C2)) =
      ((C1 * C2) / (2 * (C1 + C2))) * sq (q1 / C1 - q2 / C2) := by
  have h1 : C1 ≠ 0 := ne_of_gt hC1
  have h2 : C2 ≠ 0 := ne_of_gt hC2
  have h12 : C1 + C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h2_1 : 2 * C1 ≠ 0 := mul_ne_zero two_ne_zero h1
  have h2_2 : 2 * C2 ≠ 0 := mul_ne_zero two_ne_zero h2
  have h2_12 : 2 * (C1 + C2) ≠ 0 := mul_ne_zero two_ne_zero h12
  let v1 := q1 / C1
  let v2 := q2 / C2
  have hq1 : q1 = C1 * v1 := (mul_div_cancel_left q1 h1).symm
  have hq2 : q2 = C2 * v2 := (mul_div_cancel_left q2 h2).symm
  have ht1 : sq (C1 * v1) / (2 * C1) = (C1 * sq v1) / 2 := by
    apply eq_of_mul_right_cancel h2_1
    calc (sq (C1 * v1) / (2 * C1)) * (2 * C1)
      _ = (C1 * v1) * (C1 * v1) := div_mul_cancel _ h2_1
      _ = (C1 * C1) * (v1 * v1) := mul_mul_mul_comm C1 v1 C1 v1
      _ = C1 * (C1 * (v1 * v1)) := mul_assoc C1 C1 (v1 * v1)
      _ = C1 * ((v1 * v1) * C1) := by rw [mul_comm C1 (v1 * v1)]
      _ = (C1 * (v1 * v1)) * C1 := (mul_assoc C1 (v1 * v1) C1).symm
      _ = (((C1 * sq v1) / 2) * 2) * C1 := by
          unfold sq
          rw [div_mul_cancel _ two_ne_zero]
      _ = ((C1 * sq v1) / 2) * (2 * C1) := mul_assoc _ 2 C1
  have ht2 : sq (C2 * v2) / (2 * C2) = (C2 * sq v2) / 2 := by
    apply eq_of_mul_right_cancel h2_2
    calc (sq (C2 * v2) / (2 * C2)) * (2 * C2)
      _ = (C2 * v2) * (C2 * v2) := div_mul_cancel _ h2_2
      _ = (C2 * C2) * (v2 * v2) := mul_mul_mul_comm C2 v2 C2 v2
      _ = C2 * (C2 * (v2 * v2)) := mul_assoc C2 C2 (v2 * v2)
      _ = C2 * ((v2 * v2) * C2) := by rw [mul_comm C2 (v2 * v2)]
      _ = (C2 * (v2 * v2)) * C2 := (mul_assoc C2 (v2 * v2) C2).symm
      _ = (((C2 * sq v2) / 2) * 2) * C2 := by
          unfold sq
          rw [div_mul_cancel _ two_ne_zero]
      _ = ((C2 * sq v2) / 2) * (2 * C2) := mul_assoc _ 2 C2
  apply eq_of_mul_right_cancel h2_12
  have h_lhs :
      (capQuadratic C1 C2 q1 q2 - sq (q1 + q2) / (2 * (C1 + C2))) * (2 * (C1 + C2)) =
        (C1 * sq v1 + C2 * sq v2) * (C1 + C2) - sq (C1 * v1 + C2 * v2) := by
    unfold capQuadratic
    rw [sub_mul, div_mul_cancel _ h2_12, hq1, hq2, ht1, ht2, ← mul_assoc]
    have h_half_sum : ((C1 * sq v1) / 2 + (C2 * sq v2) / 2) * 2 = C1 * sq v1 + C2 * sq v2 := by
      rw [add_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    rw [h_half_sum]
  have h_rhs :
      (((C1 * C2) / (2 * (C1 + C2))) * sq (v1 - v2)) * (2 * (C1 + C2)) =
        (C1 * C2) * sq (v1 - v2) := by
    calc (((C1 * C2) / (2 * (C1 + C2))) * sq (v1 - v2)) * (2 * (C1 + C2))
      _ = (((C1 * C2) / (2 * (C1 + C2))) * (2 * (C1 + C2))) * sq (v1 - v2) := by
          rw [mul_assoc, mul_comm (sq (v1 - v2)) (2 * (C1 + C2)), ← mul_assoc]
      _ = (C1 * C2) * sq (v1 - v2) := by rw [div_mul_cancel _ h2_12]
  have h_poly :
      (C1 * sq v1 + C2 * sq v2) * (C1 + C2) - sq (C1 * v1 + C2 * v2) =
        (C1 * C2) * sq (v1 - v2) := by
    apply sub_eq_zero_iff.mp
    have hexp1 :
        (C1 * sq v1 + C2 * sq v2) * (C1 + C2) =
          ((C1 * C1) * (v1 * v1) + (C2 * C2) * (v2 * v2)) +
          (C1 * C2) * (v1 * v1 + v2 * v2) := by
      unfold sq
      calc (C1 * (v1 * v1) + C2 * (v2 * v2)) * (C1 + C2)
        _ = ((C1 * (v1 * v1)) * C1 + (C1 * (v1 * v1)) * C2) +
            ((C2 * (v2 * v2)) * C1 + (C2 * (v2 * v2)) * C2) := by
            rw [add_mul, mul_add, mul_add]
        _ = ((C1 * C1) * (v1 * v1) + (C1 * C2) * (v1 * v1)) +
            ((C1 * C2) * (v2 * v2) + (C2 * C2) * (v2 * v2)) := by
            have e1 : (C1 * (v1 * v1)) * C1 = (C1 * C1) * (v1 * v1) := by
              rw [mul_comm (C1 * (v1 * v1)) C1, ← mul_assoc]
            have e2 : (C1 * (v1 * v1)) * C2 = (C1 * C2) * (v1 * v1) := by
              rw [mul_assoc, mul_comm (v1 * v1) C2, ← mul_assoc]
            have e3 : (C2 * (v2 * v2)) * C1 = (C1 * C2) * (v2 * v2) := by
              rw [mul_comm (C2 * (v2 * v2)) C1, ← mul_assoc]
            have e4 : (C2 * (v2 * v2)) * C2 = (C2 * C2) * (v2 * v2) := by
              rw [mul_comm (C2 * (v2 * v2)) C2, ← mul_assoc]
            rw [e1, e2, e3, e4]
        _ = ((C1 * C1) * (v1 * v1) + (C2 * C2) * (v2 * v2)) +
            ((C1 * C2) * (v1 * v1) + (C1 * C2) * (v2 * v2)) := by
            rw [add_comm ((C1 * C2) * (v2 * v2)) ((C2 * C2) * (v2 * v2)), add_add_add_comm]
        _ = ((C1 * C1) * (v1 * v1) + (C2 * C2) * (v2 * v2)) +
            (C1 * C2) * (v1 * v1 + v2 * v2) := by rw [← mul_add]
    have hexp2 :
        sq (C1 * v1 + C2 * v2) =
          ((C1 * C1) * (v1 * v1) + (C2 * C2) * (v2 * v2)) +
          (C1 * C2) * (v1 * v2 + v2 * v1) := by
      unfold sq
      calc (C1 * v1 + C2 * v2) * (C1 * v1 + C2 * v2)
        _ = ((C1 * v1) * (C1 * v1) + (C1 * v1) * (C2 * v2)) +
            ((C2 * v2) * (C1 * v1) + (C2 * v2) * (C2 * v2)) := by
            rw [add_mul, mul_add, mul_add]
        _ = ((C1 * C1) * (v1 * v1) + (C1 * C2) * (v1 * v2)) +
            ((C1 * C2) * (v2 * v1) + (C2 * C2) * (v2 * v2)) := by
            rw [mul_mul_mul_comm C1 v1 C1 v1, mul_mul_mul_comm C1 v1 C2 v2,
                mul_mul_mul_comm C2 v2 C1 v1, mul_comm C2 C1,
                mul_mul_mul_comm C2 v2 C2 v2]
        _ = ((C1 * C1) * (v1 * v1) + (C2 * C2) * (v2 * v2)) +
            ((C1 * C2) * (v1 * v2) + (C1 * C2) * (v2 * v1)) := by
            rw [add_comm ((C1 * C2) * (v2 * v1)) ((C2 * C2) * (v2 * v2)), add_add_add_comm]
        _ = ((C1 * C1) * (v1 * v1) + (C2 * C2) * (v2 * v2)) +
            (C1 * C2) * (v1 * v2 + v2 * v1) := by rw [← mul_add]
    have h_vdiff : (v1 * v1 + v2 * v2) - (v1 * v2 + v2 * v1) = sq (v1 - v2) := by
      unfold sq
      calc (v1 * v1 + v2 * v2) - (v1 * v2 + v2 * v1)
        _ = (v1 * v1 - v1 * v2) + (v2 * v2 - v2 * v1) :=
            (sub_add_sub_comm (v1 * v1) (v1 * v2) (v2 * v2) (v2 * v1)).symm
        _ = v1 * (v1 - v2) - v2 * (v1 - v2) := by
            rw [← mul_sub v1 v1 v2, ← mul_sub v2 v2 v1, ← neg_sub v1 v2, mul_neg, ← sub_eq_add_neg]
        _ = (v1 - v2) * (v1 - v2) := (sub_mul v1 v2 (v1 - v2)).symm
    have h_diff_eq :
        (C1 * sq v1 + C2 * sq v2) * (C1 + C2) - sq (C1 * v1 + C2 * v2) =
          (C1 * C2) * sq (v1 - v2) := by
      let A := (C1 * C1) * (v1 * v1) + (C2 * C2) * (v2 * v2)
      calc (C1 * sq v1 + C2 * sq v2) * (C1 + C2) - sq (C1 * v1 + C2 * v2)
        _ = (A + (C1 * C2) * (v1 * v1 + v2 * v2)) - (A + (C1 * C2) * (v1 * v2 + v2 * v1)) := by
            rw [hexp1, hexp2]
        _ = (A - A) + ((C1 * C2) * (v1 * v1 + v2 * v2) - (C1 * C2) * (v1 * v2 + v2 * v1)) :=
            (sub_add_sub_comm A A _ _).symm
        _ = (C1 * C2) * ((v1 * v1 + v2 * v2) - (v1 * v2 + v2 * v1)) := by
            rw [sub_self A, zero_add, ← mul_sub]
        _ = (C1 * C2) * sq (v1 - v2) := by rw [h_vdiff]
    rw [h_diff_eq, sub_self]
  exact h_lhs.trans (h_poly.trans h_rhs.symm)

/-- **Theorem 6.6 (`paradox_free_equalization_accounting`)**:
    Whenever two capacitors starting at `(q1_0, q2_0)` with `q1_0/C1 ≠ q2_0/C2` and `i(0) = 0`
    reach equal voltages `q1(t)/C1 = q2(t)/C2` along a trajectory obeying emergent charge and
    quadratic invariants, the electrostatic gap is **strictly positive** and is transferred
    **100% identically** into magnetic/kinetic energy `(L * i(t)^2) / 2` plus cumulative Joule heat! -/
theorem paradox_free_equalization_accounting (p : LoopParams F)
    (q1_0 q2_0 q1_t q2_t i_t Q_joule : F)
    (h_unequal : q1_0 / p.C1 ≠ q2_0 / p.C2)
    (h_charge_emerged : q1_t + q2_t = q1_0 + q2_0)
    (h_quad_emerged : capQuadratic p.C1 p.C2 q1_0 q2_0 =
                        (capQuadratic p.C1 p.C2 q1_t q2_t + (p.L * sq i_t) / 2) + Q_joule)
    (h_equal_v : q1_t / p.C1 = q2_t / p.C2) :
    let gap := ((p.C1 * p.C2) / (2 * (p.C1 + p.C2))) * sq (q1_0 / p.C1 - q2_0 / p.C2)
    (p.L * sq i_t) / 2 + Q_joule = gap ∧ (0 : F) < gap := by
  intro gap
  have h_gap_0 := exact_two_cap_quadratic_gap p.hC1 p.hC2 q1_0 q2_0
  have h_gap_t := exact_two_cap_quadratic_gap p.hC1 p.hC2 q1_t q2_t
  have h_vdiff_t : q1_t / p.C1 - q2_t / p.C2 = 0 := sub_eq_zero_iff.mpr h_equal_v
  have h_cap_t : capQuadratic p.C1 p.C2 q1_t q2_t = sq (q1_0 + q2_0) / (2 * (p.C1 + p.C2)) := by
    have h0 : capQuadratic p.C1 p.C2 q1_t q2_t - sq (q1_t + q2_t) / (2 * (p.C1 + p.C2)) = 0 := by
      rw [h_gap_t, h_vdiff_t]
      unfold sq
      rw [mul_zero, mul_zero]
    rw [h_charge_emerged] at h0
    exact sub_eq_zero_iff.mp h0
  have h_transfer : (p.L * sq i_t) / 2 + Q_joule = gap := by
    calc (p.L * sq i_t) / 2 + Q_joule
      _ = (capQuadratic p.C1 p.C2 q1_t q2_t + ((p.L * sq i_t) / 2 + Q_joule)) -
          capQuadratic p.C1 p.C2 q1_t q2_t := by
          rw [add_comm (capQuadratic p.C1 p.C2 q1_t q2_t), add_sub_cancel]
      _ = capQuadratic p.C1 p.C2 q1_0 q2_0 - sq (q1_0 + q2_0) / (2 * (p.C1 + p.C2)) := by
          rw [← add_assoc, ← h_quad_emerged, h_cap_t]
      _ = gap := h_gap_0
  have h_pos : (0 : F) < gap := by
    have h_cprod : (0 : F) < p.C1 * p.C2 := OrderedField.mul_pos p.hC1 p.hC2
    have h_csum2 : (0 : F) < 2 * (p.C1 + p.C2) :=
      OrderedField.mul_pos two_pos (add_pos p.hC1 p.hC2)
    have h_coeff : (0 : F) < (p.C1 * p.C2) / (2 * (p.C1 + p.C2)) := div_pos h_cprod h_csum2
    have h_vne : q1_0 / p.C1 - q2_0 / p.C2 ≠ 0 := fun h0 => h_unequal (sub_eq_zero_iff.mp h0)
    exact OrderedField.mul_pos h_coeff (sq_pos_of_ne_zero h_vne)
  exact ⟨h_transfer, h_pos⟩

end TwoCapacitorParadoxResolution
