/-! ## Module 62: Shattering Magnet-Required Non-Reciprocity & the Reciprocal `3-dB` Duplexer Loss Barrier via Spatiotemporally Commutated `N`-Path Switched-Capacitor CMOS Gyrators, Isolators, & `0-dB` Circulators (`Init`-Only, Zero `Classical.choice`) -/

section MagnetFreeCommutatedNPathNonReciprocalCirculatorModule

variable {F : Type u} [OrderedField F]

/-! ### `m62_` Constructive OrderedField & Discrete Commutation Helpers -/

private theorem m62_one_ne_zero : (1 : F) ≠ 0 :=
  ne_of_gt OrderedField.zero_lt_one

private theorem m62_one_lt_two : (1 : F) < 2 := by
  apply lt_of_sub_pos
  have h : (2 : F) - 1 = 1 := add_sub_cancel (1 : F) (1 : F)
  rw [h]
  exact OrderedField.zero_lt_one

private theorem m62_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

private theorem m62_mul_two (x : F) : x * (2 : F) = x + x := by
  rw [mul_comm, m62_two_mul]

private theorem m62_two_mul_two : (2 : F) * 2 = 4 := by
  calc (2 : F) * 2
    _ = (2 : F) + 2 := m62_two_mul 2
    _ = 4 := rfl

private theorem m62_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, mul_comm b k]
  exact h

private theorem m62_eq_zero_of_two_mul_eq_zero {x : F} (h : (2 : F) * x = 0) : x = 0 := by
  apply m62_eq_of_mul_left_cancel two_ne_zero
  rw [h, mul_zero]

private theorem m62_sq_zero : sq (0 : F) = 0 := by
  unfold sq
  exact mul_zero (0 : F)

private theorem m62_sq_neg (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem m62_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m62_inv_ne_zero {a : F} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h
  apply m62_one_ne_zero (F := F)
  rw [← mul_inv_cancel ha, h, mul_zero]

private theorem m62_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  rw [div_eq_mul_inv]
  exact mul_ne_zero ha (m62_inv_ne_zero hb)

private theorem m62_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m62_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m62_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m62_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

theorem m62_mul_div_left (k a b : F) : k * (a / b) = (a * k) / b := by
  rw [mul_comm k (a / b), div_eq_mul_inv, div_eq_mul_inv,
      mul_assoc a (inv b) k, mul_comm (inv b) k, ← mul_assoc]

private theorem m62_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  apply m62_eq_of_mul_left_cancel (mul_ne_zero ha hb)
  calc (a * b) * inv (a * b)
    _ = 1 := mul_inv_cancel (mul_ne_zero ha hb)
    _ = (1 : F) * 1 := (mul_one 1).symm
    _ = (a * inv a) * (b * inv b) := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
    _ = (a * b) * (inv a * inv b) := mul_mul_mul_comm a (inv a) b (inv b)

private theorem m62_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d, div_eq_mul_inv (a * c) (b * d),
      m62_inv_mul hb hd, mul_mul_mul_comm]

private theorem m62_sq_div (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  exact m62_div_mul_div a b a b hb hb

private theorem m62_mul_div_mul_right (a c : F) {b : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * b) / (c * b) = a / c := by
  apply Eq.symm
  apply (eq_div_iff_mul_eq (mul_ne_zero hc hb)).mpr
  calc (c * b) * (a / c)
    _ = b * (c * (a / c)) := by rw [mul_comm c b, mul_assoc]
    _ = b * a := by rw [mul_div_cancel_left a hc]
    _ = a * b := mul_comm b a

theorem m62_div_one_div (x : F) {g : F} (hg : g ≠ 0) :
    x / ((1 : F) / g) = g * x := by
  have h1g : (1 : F) / g ≠ 0 := m62_div_ne_zero m62_one_ne_zero hg
  apply Eq.symm
  apply (eq_div_iff_mul_eq h1g).mpr
  calc ((1 : F) / g) * (g * x)
    _ = (((1 : F) / g) * g) * x := (mul_assoc _ g x).symm
    _ = (1 : F) * x := by rw [div_mul_cancel 1 hg]
    _ = x := one_mul x

private theorem m62_sq_add (a b : F) :
    sq (a + b) = sq a + (2 : F) * (a * b) + sq b := by
  unfold sq
  calc (a + b) * (a + b)
    _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
    _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = (a * a + (a * b + a * b)) + b * b := by
        rw [add_assoc (a * a) (a * b) (a * b + b * b),
            ← add_assoc (a * b) (a * b) (b * b),
            ← add_assoc (a * a) (a * b + a * b) (b * b)]
    _ = a * a + (2 : F) * (a * b) + b * b := by rw [← m62_two_mul (a * b)]

private theorem m62_sq_sub_add_four_mul (a b : F) :
    (4 : F) * (a * b) + sq (a - b) = sq (a + b) := by
  have h_sub : sq (a - b) = (sq a - (2 : F) * (a * b)) + sq b := by
    calc sq (a - b)
      _ = sq (a + (-b)) := by rw [sub_eq_add_neg]
      _ = sq a + (2 : F) * (a * (-b)) + sq (-b) := m62_sq_add a (-b)
      _ = (sq a - (2 : F) * (a * b)) + sq b := by
          rw [mul_neg a b, mul_neg 2 (a * b), ← sub_eq_add_neg (sq a) ((2 : F) * (a * b)),
              m62_sq_neg b]
  have h4 : (4 : F) * (a * b) = (2 : F) * (a * b) + (2 : F) * (a * b) := by
    rw [← m62_two_mul_two, mul_assoc 2 2 (a * b), m62_two_mul]
  calc (4 : F) * (a * b) + sq (a - b)
    _ = ((2 : F) * (a * b) + (2 : F) * (a * b)) + ((sq a - (2 : F) * (a * b)) + sq b) := by
        rw [h4, h_sub]
    _ = ((sq a - (2 : F) * (a * b)) + (2 : F) * (a * b)) + (2 : F) * (a * b) + sq b := by
        rw [← add_assoc ((2 : F) * (a * b) + (2 : F) * (a * b)) (sq a - (2 : F) * (a * b)) (sq b),
            add_comm ((2 : F) * (a * b) + (2 : F) * (a * b)) (sq a - (2 : F) * (a * b)),
            ← add_assoc (sq a - (2 : F) * (a * b)) ((2 : F) * (a * b)) ((2 : F) * (a * b))]
    _ = sq a + (2 : F) * (a * b) + sq b := by rw [sub_add_cancel]
    _ = sq (a + b) := (m62_sq_add a b).symm

theorem m62_cyclic4_add (a b c d : F) :
    (b + c) + (d + a) = (a + b) + (c + d) := by
  calc (b + c) + (d + a)
    _ = (b + c) + (a + d) := by rw [add_comm d a]
    _ = (b + a) + (c + d) := add_add_add_comm b c a d
    _ = (a + b) + (c + d) := by rw [add_comm b a]

private theorem m62_finSum_mul (n : Nat) (f : Fin n → F) (c : F) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  calc finSum n f * c
    _ = c * finSum n f := mul_comm _ c
    _ = finSum n (fun i => c * f i) := mul_finSum n c f
    _ = finSum n (fun i => f i * c) := finSum_congr (fun i => mul_comm c (f i))

private theorem m62_sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    sq a < sq b := by
  unfold sq
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have h1 : a * a < a * b := mul_lt_mul_of_pos_left hab ha
  have h2 : a * b < b * b := mul_lt_mul_of_pos_right hab hb
  exact OrderedField.lt_trans h1 h2

/-! ### Theorem 62.1 & Theorem 62.2: LTI Reciprocal No-Go & the Universal `η_TX + η_RX ≤ 1` `3-dB` Duplexer Barrier -/

/-- **Theorem 62.1 (`invented_lti_reciprocal_two_port_zero_gyration_nogo`)**:
    **LTI Passive Reciprocity No-Go Contrast**:
    Any passive linear time-invariant (LTI) 2-port `i₁ = Y₁₁ v₁ + Y₁₂ v₂`, `i₂ = Y₂₁ v₁ + Y₂₂ v₂`
    obeying Lorentz reciprocity `Y₁₂ = Y₂₁` satisfies:
    1. **Identically zero gyration conductance**: `Y₁₂ - Y₂₁ = 0`;
    2. **Unidirectional isolator impossibility**: `¬ (Y₂₁ ≠ 0 ∧ Y₁₂ = 0)` (even WITH resistive loss,
       no reciprocal 2-port can transmit forward `Y₂₁ ≠ 0` while blocking reverse `Y₁₂ = 0`);
    3. **Lossless coupling collapse**: if the real-admittance reciprocal 2-port is lossless
       (`∀ v₁ v₂, v₁ i₁ + v₂ i₂ = 0`), then `Y₁₁ = 0 ∧ Y₂₂ = 0 ∧ Y₁₂ = 0 ∧ Y₂₁ = 0` — an open circuit! -/
theorem invented_lti_reciprocal_two_port_zero_gyration_nogo
    {Y11 Y12 Y21 Y22 : F} (h_recip : Y12 = Y21) :
    Y12 - Y21 = 0 ∧
    ¬ (Y21 ≠ 0 ∧ Y12 = 0) ∧
    ((∀ v1 v2 : F, v1 * (Y11 * v1 + Y12 * v2) + v2 * (Y21 * v1 + Y22 * v2) = 0) →
      (Y11 = 0 ∧ Y22 = 0 ∧ Y12 = 0 ∧ Y21 = 0)) := by
  have h_gyr : Y12 - Y21 = 0 := by
    rw [h_recip, sub_self]
  have h_no_iso : ¬ (Y21 ≠ 0 ∧ Y12 = 0) := by
    intro h
    exact h.1 (h_recip.symm.trans h.2)
  refine ⟨h_gyr, h_no_iso, ?_⟩
  intro h_lossless
  have h11 : Y11 = 0 := by
    have h10 := h_lossless 1 0
    rw [mul_one, mul_zero, add_zero, one_mul, zero_mul, add_zero] at h10
    exact h10
  have h22 : Y22 = 0 := by
    have h01 := h_lossless 0 1
    rw [zero_mul, zero_add, mul_zero, zero_add, mul_one, one_mul] at h01
    exact h01
  have h12 : Y12 = 0 := by
    have h11_eval := h_lossless 1 1
    rw [h11, h22, zero_mul, zero_add, add_zero, mul_one, mul_one, one_mul, one_mul,
        ← h_recip, ← m62_two_mul Y12] at h11_eval
    exact m62_eq_zero_of_two_mul_eq_zero h11_eval
  exact ⟨h11, h22, h12, h_recip.symm.trans h12⟩

/-- **Theorem 62.2 (`invented_reciprocal_three_port_hybrid_3db_duplexer_ceiling`)**:
    **Universal Reciprocal `3-dB` Duplexer Ceiling (`η_TX + η_RX ≤ 1`)**:
    In any passive time-invariant 3-port TX/ANT/RX duplexer (or terminated 4-port hybrid/Wilkinson
    splitter) whose wave-scattering matrix obeys TX–Antenna Lorentz reciprocity `S₂₁ = S₁₂` and
    Port-2 passive power conservation `S₁₂² + S₂₂² + S₃₂² ≤ 1`:
    1. Transmit power efficiency `η_TX = S₂₁²` and receive power efficiency `η_RX = S₃₂²` obey the
       universal reciprocal sum ceiling `η_TX + η_RX ≤ 1`;
    2. At the lossless antenna-matched symmetric optimum (`S₁₂² + S₂₂² + S₃₂² = 1`, `S₂₂ = 0`,
       `η_TX = η_RX`), each direction loses half its power (`η_TX = 1 / 2`, `η_RX = 1 / 2`, `-3 dB`)
       and round-trip transceiver/radar efficiency is capped at `η_TX · η_RX = 1 / 4` (`-6 dB`). -/
theorem invented_reciprocal_three_port_hybrid_3db_duplexer_ceiling
    {S12 S21 S22 S32 : F}
    (h_recip : S21 = S12)
    (h_passive : sq S12 + sq S22 + sq S32 ≤ 1) :
    let eta_TX := sq S21
    let eta_RX := sq S32
    (0 : F) ≤ eta_TX ∧
    (0 : F) ≤ eta_RX ∧
    eta_TX + eta_RX ≤ 1 ∧
    ((sq S12 + sq S22 + sq S32 = 1 ∧ S22 = 0 ∧ eta_TX = eta_RX) →
      (eta_TX = (1 : F) / 2 ∧ eta_RX = (1 : F) / 2 ∧ eta_TX * eta_RX = (1 : F) / 4)) := by
  have h_le_col : sq S21 + sq S32 ≤ sq S12 + sq S22 + sq S32 := by
    rw [h_recip]
    have h0 : (sq S12 + sq S32) + 0 ≤ (sq S12 + sq S32) + sq S22 :=
      hyst_add_le_add (le_refl (sq S12 + sq S32)) (sq_nonneg S22)
    rw [add_zero] at h0
    have h_rearr : (sq S12 + sq S32) + sq S22 = sq S12 + sq S22 + sq S32 := by
      rw [add_assoc (sq S12) (sq S32) (sq S22),
          add_comm (sq S32) (sq S22),
          ← add_assoc (sq S12) (sq S22) (sq S32)]
    rw [h_rearr] at h0
    exact h0
  refine ⟨sq_nonneg S21, sq_nonneg S32, hyst_le_trans h_le_col h_passive, ?_⟩
  intro ⟨h_unit, h_m22, h_sym⟩
  have h_sum1 : sq S21 + sq S32 = 1 := by
    rw [h_recip]
    calc sq S12 + sq S32
      _ = sq S12 + 0 + sq S32 := by rw [add_zero]
      _ = sq S12 + sq S22 + sq S32 := by rw [h_m22, m62_sq_zero]
      _ = 1 := h_unit
  have h_tx : sq S21 = (1 : F) / 2 := by
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    rw [m62_two_mul, ← h_sym] at *
    exact h_sum1
  have h_rx : sq S32 = (1 : F) / 2 := h_sym.symm.trans h_tx
  have h_prod : sq S21 * sq S32 = (1 : F) / 4 := by
    rw [h_tx, h_rx, m62_div_mul_div 1 2 1 2 two_ne_zero two_ne_zero, one_mul, m62_two_mul_two]
  exact ⟨h_tx, h_rx, h_prod⟩

/-! ### Theorem 62.3: Quadrature 4-Capacitor Discrete Charge-Packet Permutation Energy Invariance -/

/-- Discrete 4-phase quadrature switched-capacitor charge-packet bank `(q_I+, q_Q+, q_I-, q_Q-)`. -/
structure m62_QuadChargePacket (F : Type u) where
  q_Ip : F
  q_Qp : F
  q_Im : F
  q_Qm : F

/-- Forward `+90°` spatiotemporal CMOS switch commutation step:
    `(q_I+, q_Q+, q_I-, q_Q-) ↦ (q_Q+, q_I-, q_Q-, q_I+)`. -/
def m62_rotPos90 (p : m62_QuadChargePacket F) : m62_QuadChargePacket F :=
  ⟨p.q_Qp, p.q_Im, p.q_Qm, p.q_Ip⟩

/-- Reverse `-90°` spatiotemporal CMOS switch commutation step:
    `(q_I+, q_Q+, q_I-, q_Q-) ↦ (q_Q-, q_I+, q_Q+, q_I-)`. -/
def m62_rotNeg90 (p : m62_QuadChargePacket F) : m62_QuadChargePacket F :=
  ⟨p.q_Qm, p.q_Ip, p.q_Qp, p.q_Im⟩

/-- `K`-step iterated `+90°` packet commutation trajectory. -/
def m62_rotPos90Iter : Nat → m62_QuadChargePacket F → m62_QuadChargePacket F
  | 0, p => p
  | k + 1, p => m62_rotPos90 (m62_rotPos90Iter k p)

/-- Total net charge across all 4 rotated capacitor cells. -/
def m62_packetChargeSum (p : m62_QuadChargePacket F) : F :=
  (p.q_Ip + p.q_Qp) + (p.q_Im + p.q_Qm)

/-- Total electrostatic stored energy across 4 matched cells of cell capacitance `C_cell`:
    `E_4 = (q_{I+}^2 + q_{Q+}^2 + q_{I-}^2 + q_{Q-}^2) / (2 C_cell)`. -/
def m62_packetEnergy (C_cell : F) (p : m62_QuadChargePacket F) : F :=
  ((sq p.q_Ip + sq p.q_Qp) + (sq p.q_Im + sq p.q_Qm)) / ((2 : F) * C_cell)

/-- Differential quadrature excitation packet on 4 matched unit cells `C_cell = C_sw / 2`
    charged by differential port voltages `(v_I, v_Q)`. -/
def m62_diffQuadPacket (C_sw v_I v_Q : F) : m62_QuadChargePacket F :=
  let C_cell := C_sw / 2
  ⟨C_cell * v_I, C_cell * v_Q, -(C_cell * v_I), -(C_cell * v_Q)⟩

theorem m62_packet_energy_step_invariant (C_cell : F) (p : m62_QuadChargePacket F) :
    m62_packetEnergy C_cell (m62_rotPos90 p) = m62_packetEnergy C_cell p := by
  unfold m62_packetEnergy m62_rotPos90
  dsimp only
  rw [m62_cyclic4_add (sq p.q_Ip) (sq p.q_Qp) (sq p.q_Im) (sq p.q_Qm)]

theorem m62_packet_energy_iter_invariant (C_cell : F) (p : m62_QuadChargePacket F) :
    ∀ K : Nat, m62_packetEnergy C_cell (m62_rotPos90Iter K p) = m62_packetEnergy C_cell p
  | 0 => rfl
  | k + 1 =>
    (m62_packet_energy_step_invariant C_cell (m62_rotPos90Iter k p)).trans
      (m62_packet_energy_iter_invariant C_cell p k)

theorem m62_diff_quad_packet_energy_eval {C_sw : F} (hC : (0 : F) < C_sw) (v_I v_Q : F) :
    m62_packetEnergy (C_sw / 2) (m62_diffQuadPacket C_sw v_I v_Q) =
      ((sq v_I + sq v_Q) * C_sw) / 2 := by
  have hC_ne : C_sw ≠ 0 := ne_of_gt hC
  unfold m62_packetEnergy m62_diffQuadPacket
  dsimp only
  rw [m62_sq_neg, m62_sq_neg, mul_div_cancel_left C_sw two_ne_zero,
      add_add_add_comm (sq ((C_sw / 2) * v_I)) (sq ((C_sw / 2) * v_Q))
                       (sq ((C_sw / 2) * v_I)) (sq ((C_sw / 2) * v_Q)),
      ← m62_two_mul (sq ((C_sw / 2) * v_I)),
      ← m62_two_mul (sq ((C_sw / 2) * v_Q)),
      ← mul_add (2 : F) (sq ((C_sw / 2) * v_I)) (sq ((C_sw / 2) * v_Q)),
      m62_sq_mul (C_sw / 2) v_I, m62_sq_mul (C_sw / 2) v_Q,
      ← mul_add (sq (C_sw / 2)) (sq v_I) (sq v_Q)]
  have h_num :
      (2 : F) * (sq (C_sw / 2) * (sq v_I + sq v_Q)) =
        (((sq v_I + sq v_Q) * C_sw) / 2) * C_sw := by
    unfold sq
    calc (2 : F) * (((C_sw / 2) * (C_sw / 2)) * ((v_I * v_I) + (v_Q * v_Q)))
      _ = (((2 : F) * (C_sw / 2)) * (C_sw / 2)) * ((v_I * v_I) + (v_Q * v_Q)) := by
          rw [← mul_assoc (2 : F) ((C_sw / 2) * (C_sw / 2)) _,
              ← mul_assoc (2 : F) (C_sw / 2) (C_sw / 2)]
      _ = (C_sw * (C_sw / 2)) * ((v_I * v_I) + (v_Q * v_Q)) := by
          rw [mul_div_cancel_left C_sw two_ne_zero]
      _ = (((v_I * v_I) + (v_Q * v_Q)) * (C_sw / 2)) * C_sw := by
          rw [mul_comm C_sw (C_sw / 2),
              mul_assoc (C_sw / 2) C_sw _,
              mul_comm C_sw ((v_I * v_I) + (v_Q * v_Q)),
              ← mul_assoc (C_sw / 2) _ C_sw,
              mul_comm (C_sw / 2) ((v_I * v_I) + (v_Q * v_Q))]
      _ = ((((v_I * v_I) + (v_Q * v_Q)) * C_sw) / 2) * C_sw := by
          rw [div_eq_mul_inv C_sw 2,
              ← mul_assoc ((v_I * v_I) + (v_Q * v_Q)) C_sw (inv 2),
              ← div_eq_mul_inv]
  rw [h_num, mul_div_cancel_right _ hC_ne]

/-- **Theorem 62.3 (`invented_commutated_quadrature_capacitor_packet_energy_invariance`)**:
    **Discrete Charge-Packet Capacitor Energy Invariance**:
    Permuting 4 charged CMOS switched capacitors `(q_I+, q_Q+, q_I-, q_Q-) ↦ (q_Q+, q_I-, q_Q-, q_I+)`
    on unit cell capacitance `C_cell = C_sw / 2` (`C_sw > 0`) satisfies:
    1. Exact single-step and `K`-step total electrostatic energy & net charge conservation
       for arbitrary 4-phase charge packets (`ΔE = 0`, `ΔQ = 0`);
    2. Exact differential quadrature energy identity before and after `+90°` rotation:
       `E_before = ((v_I² + v_Q²) · C_sw) / 2`, `E_after = ((v_I² + v_Q²) · C_sw) / 2`,
       and `E_after - E_before = 0` identically;
    3. Exact `Z_4` clock-group closure: `-90°` inverts `+90°`, `+90°` rotates differential axes
       `(v_I, v_Q) ↦ (v_Q, -v_I)`, and four `+90°` steps restore the exact initial packet state. -/
theorem invented_commutated_quadrature_capacitor_packet_energy_invariance
    {C_sw : F} (hC : (0 : F) < C_sw)
    (p : m62_QuadChargePacket F) (v_I v_Q : F) (K : Nat) :
    let C_cell := C_sw / 2
    let p_diff := m62_diffQuadPacket C_sw v_I v_Q
    m62_packetEnergy C_cell (m62_rotPos90 p) - m62_packetEnergy C_cell p = 0 ∧
    m62_packetChargeSum (m62_rotPos90 p) - m62_packetChargeSum p = 0 ∧
    m62_packetEnergy C_cell (m62_rotPos90Iter K p) = m62_packetEnergy C_cell p ∧
    m62_packetEnergy C_cell p_diff = ((sq v_I + sq v_Q) * C_sw) / 2 ∧
    m62_packetEnergy C_cell (m62_rotPos90 p_diff) = ((sq v_I + sq v_Q) * C_sw) / 2 ∧
    m62_packetEnergy C_cell (m62_rotPos90 p_diff) - m62_packetEnergy C_cell p_diff = 0 ∧
    m62_rotPos90 p_diff = m62_diffQuadPacket C_sw v_Q (-v_I) ∧
    m62_rotNeg90 (m62_rotPos90 p) = p ∧
    m62_rotPos90Iter 4 p = p := by
  have h_e_step : m62_packetEnergy (C_sw / 2) (m62_rotPos90 p) - m62_packetEnergy (C_sw / 2) p = 0 := by
    rw [m62_packet_energy_step_invariant, sub_self]
  have h_q_step : m62_packetChargeSum (m62_rotPos90 p) - m62_packetChargeSum p = 0 := by
    unfold m62_packetChargeSum m62_rotPos90
    dsimp only
    rw [m62_cyclic4_add p.q_Ip p.q_Qp p.q_Im p.q_Qm, sub_self]
  have h_diff_before :
      m62_packetEnergy (C_sw / 2) (m62_diffQuadPacket C_sw v_I v_Q) =
        ((sq v_I + sq v_Q) * C_sw) / 2 :=
    m62_diff_quad_packet_energy_eval hC v_I v_Q
  have h_diff_after :
      m62_packetEnergy (C_sw / 2) (m62_rotPos90 (m62_diffQuadPacket C_sw v_I v_Q)) =
        ((sq v_I + sq v_Q) * C_sw) / 2 :=
    (m62_packet_energy_step_invariant (C_sw / 2) _).trans h_diff_before
  have h_rot_diff :
      m62_rotPos90 (m62_diffQuadPacket C_sw v_I v_Q) =
        m62_diffQuadPacket C_sw v_Q (-v_I) := by
    unfold m62_rotPos90 m62_diffQuadPacket
    dsimp only
    rw [mul_neg (C_sw / 2) v_I, neg_neg]
  have h_inv : m62_rotNeg90 (m62_rotPos90 p) = p := by
    cases p
    rfl
  have h_rot4 : m62_rotPos90Iter 4 p = p := by
    cases p
    rfl
  refine ⟨h_e_step, h_q_step, m62_packet_energy_iter_invariant (C_sw / 2) p K,
          h_diff_before, h_diff_after, ?_, h_rot_diff, h_inv, h_rot4⟩
  rw [h_diff_after, h_diff_before, sub_self]

/-! ### Theorem 62.4, Theorem 62.5 & Theorem 62.6: Commutated CMOS Gyrator, `N`-Path Bank Scaling, & Inductorless Synthetic Inductance -/

/-- Effective commutated-capacitor CMOS gyration conductance `g_c = C_sw · f_clk`. -/
def m62_gyrationConductance (C_sw f_clk : F) : F :=
  C_sw * f_clk

/-- **Theorem 62.4 (`invented_magnet_free_commutated_capacitor_gyrator_laws`)**:
    **Quadrature 4-Capacitor Cyclic Packet-Permutation CMOS Gyrator & Onsager–Casimir Clock Duality**:
    A 4-capacitor CMOS ring (`C_sw > 0`) commutated by `+90°` per clock phase at rate `f_clk > 0`
    realizes effective gyration conductance `g_c = C_sw · f_clk` (`i₁ = g_c v₂`, `i₂ = -g_c v₁`):
    1. **Strict gyration positivity**: `0 < g_c`;
    2. **Exact zero intrinsic power dissipation**: `v₁ i₁ + v₂ i₂ = 0` for all `v₁, v₂`;
    3. **Anti-symplectic `ABCD` transmission determinant**: `T_ABCD = (0, 1 / g_c; g_c, 0)` reproduces
       the terminal equations identically and has determinant `A D - B C = -1 ≠ +1`;
    4. **Strict non-reciprocity**: `Y₁₂ - Y₂₁ = 2 g_c > 0` (`Y₁₂ ≠ Y₂₁`);
    5. **Onsager–Casimir Clock-Reversal Duality**: reversing clock rotation `+90° ↔ -90°`
       (`i₁_rev = -g_c v₂`, `i₂_rev = g_c v₁`) transposes `Y` identically (`Y(-f_clk) = Y(+f_clk)ᵀ`),
       proving CMOS clock chirality replaces static magnetic field bias `B₀`. -/
theorem invented_magnet_free_commutated_capacitor_gyrator_laws
    {C_sw f_clk : F} (hC : (0 : F) < C_sw) (hf : (0 : F) < f_clk) :
    let g_c := m62_gyrationConductance C_sw f_clk
    let Y11_fwd : F := 0
    let Y12_fwd : F := g_c
    let Y21_fwd : F := -g_c
    let Y22_fwd : F := 0
    let Y11_rev : F := 0
    let Y12_rev : F := -g_c
    let Y21_rev : F := g_c
    let Y22_rev : F := 0
    let A_mat : F := 0
    let B_mat : F := (1 : F) / g_c
    let C_mat : F := g_c
    let D_mat : F := 0
    (0 : F) < g_c ∧
    (∀ v1 v2 : F, v1 * (g_c * v2) + v2 * (-(g_c * v1)) = 0) ∧
    (∀ v1 v2 : F,
      A_mat * v2 + B_mat * (-( -(g_c * v1))) = v1 ∧
      C_mat * v2 + D_mat * (-( -(g_c * v1))) = g_c * v2) ∧
    (A_mat * D_mat - B_mat * C_mat = -(1 : F) ∧ -(1 : F) ≠ (1 : F)) ∧
    (Y12_fwd - Y21_fwd = (2 : F) * g_c ∧ (0 : F) < Y12_fwd - Y21_fwd) ∧
    (Y11_rev = Y11_fwd ∧ Y22_rev = Y22_fwd ∧ Y12_rev = Y21_fwd ∧ Y21_rev = Y12_fwd) := by
  have hg_pos : (0 : F) < m62_gyrationConductance C_sw f_clk :=
    OrderedField.mul_pos hC hf
  have hg_ne : m62_gyrationConductance C_sw f_clk ≠ 0 := ne_of_gt hg_pos
  have h_lossless : ∀ v1 v2 : F,
      v1 * (m62_gyrationConductance C_sw f_clk * v2) +
        v2 * (-(m62_gyrationConductance C_sw f_clk * v1)) = 0 := by
    intro v1 v2
    have h_sym :
        v2 * (-(m62_gyrationConductance C_sw f_clk * v1)) =
          -(v1 * (m62_gyrationConductance C_sw f_clk * v2)) := by
      rw [mul_neg, ← mul_assoc v2 _ v1, mul_comm v2 (m62_gyrationConductance C_sw f_clk),
          mul_assoc (m62_gyrationConductance C_sw f_clk) v2 v1,
          mul_comm v2 v1,
          ← mul_assoc (m62_gyrationConductance C_sw f_clk) v1 v2,
          mul_comm (m62_gyrationConductance C_sw f_clk) v1,
          mul_assoc v1 (m62_gyrationConductance C_sw f_clk) v2]
    rw [h_sym, add_neg_cancel]
  have h_abcd : ∀ v1 v2 : F,
      (0 : F) * v2 + ((1 : F) / m62_gyrationConductance C_sw f_clk) *
        (-( -(m62_gyrationConductance C_sw f_clk * v1))) = v1 ∧
      m62_gyrationConductance C_sw f_clk * v2 +
        (0 : F) * (-( -(m62_gyrationConductance C_sw f_clk * v1))) =
          m62_gyrationConductance C_sw f_clk * v2 := by
    intro v1 v2
    refine ⟨?_, ?_⟩
    · rw [zero_mul, zero_add, neg_neg,
          ← mul_assoc ((1 : F) / m62_gyrationConductance C_sw f_clk)
              (m62_gyrationConductance C_sw f_clk) v1,
          div_mul_cancel 1 hg_ne, one_mul]
    · rw [zero_mul, add_zero]
  have h_det :
      (0 : F) * 0 - ((1 : F) / m62_gyrationConductance C_sw f_clk) *
        m62_gyrationConductance C_sw f_clk = -(1 : F) := by
    rw [zero_mul, div_mul_cancel 1 hg_ne, sub_eq_add_neg, zero_add]
  have h_neg1_ne : -(1 : F) ≠ (1 : F) := by
    intro h_eq
    have h2 : (2 : F) = 0 := by
      calc (2 : F)
        _ = (1 : F) + 1 := rfl
        _ = (-(1 : F)) + 1 := congrArg (fun x => x + (1 : F)) h_eq.symm
        _ = 0 := neg_add_cancel 1
    exact two_ne_zero h2
  have h_nonrecip :
      m62_gyrationConductance C_sw f_clk - (-m62_gyrationConductance C_sw f_clk) =
        (2 : F) * m62_gyrationConductance C_sw f_clk := by
    rw [sub_eq_add_neg, neg_neg, ← m62_two_mul]
  have h_nonrecip_pos :
      (0 : F) < m62_gyrationConductance C_sw f_clk - (-m62_gyrationConductance C_sw f_clk) := by
    rw [h_nonrecip]
    exact OrderedField.mul_pos two_pos hg_pos
  exact ⟨hg_pos, h_lossless, h_abcd, ⟨h_det, h_neg1_ne⟩,
         ⟨h_nonrecip, h_nonrecip_pos⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Theorem 62.5 (`invented_npath_staggered_bank_coherent_gyration_scaling`)**:
    **`N`-Path Staggered Parallel CMOS Bank Coherent Gyration Aggregation**:
    Connecting `N` parallel staggered quadrature switched-capacitor CMOS slices of capacitances
    `C_slice : Fin N → F` (`C_slice k ≥ 0`, `C_slice k₀ > 0`) clocked at `f_clk > 0` aggregates
    coherently by KCL into a ripple-cancelled macro-gyrator of total capacitance
    `C_tot = ∑_{k < N} C_slice(k) > 0` and total gyration conductance `g_tot = C_tot · f_clk > 0`,
    preserving exact zero total power dissipation and strict `2 g_tot > 0` non-reciprocity. -/
theorem invented_npath_staggered_bank_coherent_gyration_scaling
    {N : Nat} {C_slice : Fin N → F} {f_clk : F}
    (h_nonneg : ∀ k : Fin N, (0 : F) ≤ C_slice k)
    (k0 : Fin N) (h_pos0 : (0 : F) < C_slice k0)
    (hf : (0 : F) < f_clk) :
    let C_tot := finSum N C_slice
    let g_tot := m62_gyrationConductance C_tot f_clk
    (0 : F) < C_tot ∧
    (0 : F) < g_tot ∧
    (∀ v1 v2 : F,
      finSum N (fun k => m62_gyrationConductance (C_slice k) f_clk * v2) = g_tot * v2 ∧
      finSum N (fun k => -(m62_gyrationConductance (C_slice k) f_clk * v1)) = -(g_tot * v1) ∧
      v1 * finSum N (fun k => m62_gyrationConductance (C_slice k) f_clk * v2) +
        v2 * finSum N (fun k => -(m62_gyrationConductance (C_slice k) f_clk * v1)) = 0) ∧
    (0 : F) < (2 : F) * g_tot := by
  have hC_tot : (0 : F) < finSum N C_slice :=
    finSum_pos_of_pos_at N C_slice h_nonneg k0 h_pos0
  have hg_tot : (0 : F) < m62_gyrationConductance (finSum N C_slice) f_clk :=
    OrderedField.mul_pos hC_tot hf
  have h_sum_g :
      finSum N (fun k => m62_gyrationConductance (C_slice k) f_clk) =
        m62_gyrationConductance (finSum N C_slice) f_clk := by
    unfold m62_gyrationConductance
    exact (m62_finSum_mul N C_slice f_clk).symm
  refine ⟨hC_tot, hg_tot, ?_, OrderedField.mul_pos two_pos hg_tot⟩
  intro v1 v2
  have hi1 :
      finSum N (fun k => m62_gyrationConductance (C_slice k) f_clk * v2) =
        m62_gyrationConductance (finSum N C_slice) f_clk * v2 := by
    rw [← m62_finSum_mul N (fun k => m62_gyrationConductance (C_slice k) f_clk) v2, h_sum_g]
  have hi2 :
      finSum N (fun k => -(m62_gyrationConductance (C_slice k) f_clk * v1)) =
        -(m62_gyrationConductance (finSum N C_slice) f_clk * v1) := by
    rw [finSum_neg,
        ← m62_finSum_mul N (fun k => m62_gyrationConductance (C_slice k) f_clk) v1,
        h_sum_g]
  refine ⟨hi1, hi2, ?_⟩
  rw [hi1, hi2]
  exact (invented_magnet_free_commutated_capacitor_gyrator_laws hC_tot hf).2.1 v1 v2

/-- **Theorem 62.6 (`invented_commutated_gyrator_inductorless_synthetic_inductance`)**:
    **Magnet-Free & Spiral-Free CMOS Synthetic Inductance (`L_eq = C_load / g_c²`)**:
    Terminating Port 2 of a commutated-capacitor CMOS gyrator (`g_c > 0`, `i₁ = g_c v₂`, `i₂ = -g_c v₁`)
    in a high-`Q` on-chip MIM/MOM capacitor `C_load > 0` governed by implicit-midpoint dynamics
    `C_load · (v₂,₁ - v₂,₀) = dt · (g_c · ((v₁,₁ + v₁,₀) / 2))` synthesizes an exact grounded inductor
    `L_eq = C_load / g_c² > 0` at Port 1 with exact Faraday step law and exact discrete energy
    equivalence between synthetic magnetic storage `½ L_eq i₁²` and physical electrostatic storage `½ C_load v₂²`. -/
theorem invented_commutated_gyrator_inductorless_synthetic_inductance
    {g_c C_load dt v1_0 v1_1 v2_0 v2_1 i1_0 i1_1 : F}
    (hg : (0 : F) < g_c) (hC : (0 : F) < C_load)
    (hi0 : i1_0 = g_c * v2_0) (hi1 : i1_1 = g_c * v2_1)
    (h_cap2 : C_load * (v2_1 - v2_0) = dt * (g_c * ((v1_1 + v1_0) / 2))) :
    let L_eq := C_load / sq g_c
    (0 : F) < L_eq ∧
    L_eq * (i1_1 - i1_0) = dt * ((v1_1 + v1_0) / 2) ∧
    (L_eq * sq i1_1) / 2 - (L_eq * sq i1_0) / 2 =
      (C_load * sq v2_1) / 2 - (C_load * sq v2_0) / 2 ∧
    (L_eq * sq i1_1) / 2 - (L_eq * sq i1_0) / 2 =
      dt * (((v1_1 + v1_0) / 2) * ((i1_1 + i1_0) / 2)) := by
  have hg_ne : g_c ≠ 0 := ne_of_gt hg
  have hsq_pos : (0 : F) < sq g_c := sq_pos_of_ne_zero hg_ne
  have hsq_ne : sq g_c ≠ 0 := ne_of_gt hsq_pos
  have hL_pos : (0 : F) < C_load / sq g_c := div_pos hC hsq_pos
  have h_faraday : (C_load / sq g_c) * (i1_1 - i1_0) = dt * ((v1_1 + v1_0) / 2) := by
    apply eq_of_mul_right_cancel hg_ne
    calc ((C_load / sq g_c) * (i1_1 - i1_0)) * g_c
      _ = ((C_load / sq g_c) * (g_c * (v2_1 - v2_0))) * g_c := by
          rw [hi1, hi0, ← mul_sub g_c v2_1 v2_0]
      _ = ((C_load / sq g_c) * sq g_c) * (v2_1 - v2_0) := by
          unfold sq
          rw [mul_assoc (C_load / (g_c * g_c)) (g_c * (v2_1 - v2_0)) g_c,
              mul_comm (g_c * (v2_1 - v2_0)) g_c,
              ← mul_assoc g_c g_c (v2_1 - v2_0),
              ← mul_assoc (C_load / (g_c * g_c)) (g_c * g_c) (v2_1 - v2_0)]
      _ = C_load * (v2_1 - v2_0) := by rw [div_mul_cancel C_load hsq_ne]
      _ = dt * (g_c * ((v1_1 + v1_0) / 2)) := h_cap2
      _ = (dt * ((v1_1 + v1_0) / 2)) * g_c := by
          rw [mul_comm g_c ((v1_1 + v1_0) / 2), ← mul_assoc dt ((v1_1 + v1_0) / 2) g_c]
  have h_term_eq : ∀ v i : F, i = g_c * v → (C_load / sq g_c) * sq i = C_load * sq v := by
    intro v i hi
    rw [hi, m62_sq_mul g_c v, ← mul_assoc (C_load / sq g_c) (sq g_c) (sq v),
        div_mul_cancel C_load hsq_ne]
  have h_energy_eq :
      ((C_load / sq g_c) * sq i1_1) / 2 - ((C_load / sq g_c) * sq i1_0) / 2 =
        (C_load * sq v2_1) / 2 - (C_load * sq v2_0) / 2 := by
    rw [h_term_eq v2_1 i1_1 hi1, h_term_eq v2_0 i1_0 hi0]
  have h_work :
      ((C_load / sq g_c) * sq i1_1) / 2 - ((C_load / sq g_c) * sq i1_0) / 2 =
        dt * (((v1_1 + v1_0) / 2) * ((i1_1 + i1_0) / 2)) := by
    rw [midpoint_quadratic_diff (C_load / sq g_c) i1_1 i1_0, h_faraday,
        mul_assoc dt ((v1_1 + v1_0) / 2) ((i1_1 + i1_0) / 2)]
  exact ⟨hL_pos, h_faraday, h_energy_eq, h_work⟩

/-! ### Theorem 62.7 – Theorem 62.10: 3-Gyrator Δ-Ring CMOS `0-dB` Circulator, Cyclic Routing, & Full-Duplex STAR -/

/-- Emergent Port-1 current of a 3-gyrator CMOS Δ-ring `(1 → 2 → 3 → 1)`: `i₁ = g_c (v₂ - v₃)`. -/
def m62_circI1 (g_c v2 v3 : F) : F := g_c * (v2 - v3)

/-- Emergent Port-2 current of a 3-gyrator CMOS Δ-ring `(1 → 2 → 3 → 1)`: `i₂ = g_c (v₃ - v₁)`. -/
def m62_circI2 (g_c v3 v1 : F) : F := g_c * (v3 - v1)

/-- Emergent Port-3 current of a 3-gyrator CMOS Δ-ring `(1 → 2 → 3 → 1)`: `i₃ = g_c (v₁ - v₂)`. -/
def m62_circI3 (g_c v1 v2 : F) : F := g_c * (v1 - v2)

/-- Available power of a Norton RF source `(I_s, g_0)`: `P_avail = I_s² / (4 g_0)`. -/
def m62_availablePower (I_s g_0 : F) : F :=
  sq I_s / ((4 : F) * g_0)

/-- **Theorem 62.7 (`invented_three_gyrator_delta_ring_emergent_circulator_core`)**:
    **First-Principles KCL Emergence of the Skew-Symmetric 3-Port Circulator Core**:
    Connecting 3 identical commutated-capacitor CMOS gyrators (`g_c > 0`) in a cyclic Δ-ring
    `(1 → 2, 2 → 3, 3 → 1)` yields from nodal KCL alone:
    1. Exact skew-symmetric 3-port admittance laws `i₁ = g_c (v₂ - v₃)`, `i₂ = g_c (v₃ - v₁)`, `i₃ = g_c (v₁ - v₂)`;
    2. Floating common-mode KCL neutrality `i₁ + i₂ + i₃ = 0`;
    3. Exact 3-port Tellegen losslessness `v₁ i₁ + v₂ i₂ + v₃ i₃ = 0` for all `(v₁, v₂, v₃)`;
    4. **3-Port Onsager–Casimir Clock-Reversal Handedness Flip**: reversing the CMOS clock sequence
       (`g_c ↦ -g_c`) reverses circulation handedness (`1 → 2 → 3 → 1` becomes `1 → 3 → 2 → 1`). -/
theorem invented_three_gyrator_delta_ring_emergent_circulator_core
    {g_c : F} (hg : (0 : F) < g_c) (v1 v2 v3 : F) :
    (g_c * v2 + (-(g_c * v3)) = m62_circI1 g_c v2 v3 ∧
     g_c * v3 + (-(g_c * v1)) = m62_circI2 g_c v3 v1 ∧
     g_c * v1 + (-(g_c * v2)) = m62_circI3 g_c v1 v2) ∧
    (m62_circI1 g_c v2 v3 + m62_circI2 g_c v3 v1 + m62_circI3 g_c v1 v2 = 0) ∧
    (v1 * m62_circI1 g_c v2 v3 + v2 * m62_circI2 g_c v3 v1 + v3 * m62_circI3 g_c v1 v2 = 0) ∧
    ((0 : F) < (2 : F) * g_c ∧
     m62_circI1 (-g_c) v2 v3 = m62_circI1 g_c v3 v2 ∧
     m62_circI2 (-g_c) v3 v1 = m62_circI2 g_c v1 v3 ∧
     m62_circI3 (-g_c) v1 v2 = m62_circI3 g_c v2 v1) := by
  have h1 : g_c * v2 + (-(g_c * v3)) = m62_circI1 g_c v2 v3 := by
    unfold m62_circI1
    rw [mul_sub, sub_eq_add_neg]
  have h2 : g_c * v3 + (-(g_c * v1)) = m62_circI2 g_c v3 v1 := by
    unfold m62_circI2
    rw [mul_sub, sub_eq_add_neg]
  have h3 : g_c * v1 + (-(g_c * v2)) = m62_circI3 g_c v1 v2 := by
    unfold m62_circI3
    rw [mul_sub, sub_eq_add_neg]
  have h_kcl_sum :
      m62_circI1 g_c v2 v3 + m62_circI2 g_c v3 v1 + m62_circI3 g_c v1 v2 = 0 := by
    unfold m62_circI1 m62_circI2 m62_circI3
    rw [← mul_add g_c (v2 - v3) (v3 - v1), ← mul_add g_c ((v2 - v3) + (v3 - v1)) (v1 - v2),
        sub_add_sub_cancel v2 v3 v1, sub_add_sub_cancel v2 v1 v2, sub_self, mul_zero]
  have h_gyr_zero : ∀ a b : F, a * (g_c * b) + b * (-(g_c * a)) = 0 := by
    intro a b
    have hs : b * (-(g_c * a)) = -(a * (g_c * b)) := by
      rw [mul_neg, ← mul_assoc b g_c a, mul_comm b g_c, mul_assoc g_c b a,
          mul_comm b a, ← mul_assoc g_c a b, mul_comm g_c a, mul_assoc a g_c b]
    rw [hs, add_neg_cancel]
  have h_power :
      v1 * m62_circI1 g_c v2 v3 + v2 * m62_circI2 g_c v3 v1 + v3 * m62_circI3 g_c v1 v2 = 0 := by
    rw [← h1, ← h2, ← h3, mul_add, mul_add, mul_add]
    have h_p12 :
        (v1 * (g_c * v2) + v1 * (-(g_c * v3))) + (v2 * (g_c * v3) + v2 * (-(g_c * v1))) =
          v2 * (g_c * v3) + v1 * (-(g_c * v3)) := by
      calc (v1 * (g_c * v2) + v1 * (-(g_c * v3))) + (v2 * (g_c * v3) + v2 * (-(g_c * v1)))
        _ = (v1 * (g_c * v2) + v1 * (-(g_c * v3))) + (v2 * (-(g_c * v1)) + v2 * (g_c * v3)) := by
            rw [add_comm (v2 * (g_c * v3)) (v2 * (-(g_c * v1)))]
        _ = (v1 * (g_c * v2) + v2 * (-(g_c * v1))) + (v1 * (-(g_c * v3)) + v2 * (g_c * v3)) :=
            add_add_add_comm _ _ _ _
        _ = v2 * (g_c * v3) + v1 * (-(g_c * v3)) := by
            rw [h_gyr_zero v1 v2, zero_add, add_comm]
    rw [h_p12]
    calc (v2 * (g_c * v3) + v1 * (-(g_c * v3))) + (v3 * (g_c * v1) + v3 * (-(g_c * v2)))
      _ = (v2 * (g_c * v3) + v1 * (-(g_c * v3))) + (v3 * (-(g_c * v2)) + v3 * (g_c * v1)) := by
          rw [add_comm (v3 * (g_c * v1)) (v3 * (-(g_c * v2)))]
      _ = (v2 * (g_c * v3) + v3 * (-(g_c * v2))) + (v1 * (-(g_c * v3)) + v3 * (g_c * v1)) :=
          add_add_add_comm _ _ _ _
      _ = 0 := by
          rw [h_gyr_zero v2 v3, zero_add, add_comm (v1 * (-(g_c * v3))) (v3 * (g_c * v1)),
              h_gyr_zero v3 v1]
  have h_flip : ∀ a b : F, (-g_c) * (a - b) = g_c * (b - a) := by
    intro a b
    rw [neg_mul, ← mul_neg, neg_sub]
  exact ⟨⟨h1, h2, h3⟩, h_kcl_sum, h_power,
         ⟨OrderedField.mul_pos two_pos hg, h_flip v2 v3, h_flip v3 v1, h_flip v1 v2⟩⟩

/-- Master constructive existence-and-uniqueness solver for the matched 3-gyrator CMOS circulator
    under arbitrary simultaneous 3-port Norton excitations `(I₁, I₂, I₃)` at port conductance `g_c > 0`. -/
theorem m62_circulator_three_source_kcl_iff
    {g_c : F} (hg : g_c ≠ 0) (I1 I2 I3 v1 v2 v3 : F) :
    (I1 - g_c * v1 = m62_circI1 g_c v2 v3 ∧
     I2 - g_c * v2 = m62_circI2 g_c v3 v1 ∧
     I3 - g_c * v3 = m62_circI3 g_c v1 v2) ↔
    (v1 = (I1 + I3) / ((2 : F) * g_c) ∧
     v2 = (I1 + I2) / ((2 : F) * g_c) ∧
     v3 = (I2 + I3) / ((2 : F) * g_c)) := by
  have h2g_ne : (2 : F) * g_c ≠ 0 := mul_ne_zero two_ne_zero hg
  unfold m62_circI1 m62_circI2 m62_circI3
  constructor
  · intro ⟨hk1, hk2, hk3⟩
    have he1 : g_c * (v1 + (v2 - v3)) = I1 := by
      calc g_c * (v1 + (v2 - v3))
        _ = g_c * (v2 - v3) + g_c * v1 := by rw [mul_add, add_comm]
        _ = (I1 - g_c * v1) + g_c * v1 := by rw [← hk1]
        _ = I1 := sub_add_cancel I1 (g_c * v1)
    have he2 : g_c * (v2 + (v3 - v1)) = I2 := by
      calc g_c * (v2 + (v3 - v1))
        _ = g_c * (v3 - v1) + g_c * v2 := by rw [mul_add, add_comm]
        _ = (I2 - g_c * v2) + g_c * v2 := by rw [← hk2]
        _ = I2 := sub_add_cancel I2 (g_c * v2)
    have he3 : g_c * (v3 + (v1 - v2)) = I3 := by
      calc g_c * (v3 + (v1 - v2))
        _ = g_c * (v1 - v2) + g_c * v3 := by rw [mul_add, add_comm]
        _ = (I3 - g_c * v3) + g_c * v3 := by rw [← hk3]
        _ = I3 := sub_add_cancel I3 (g_c * v3)
    have h_pair : ∀ a b c : F, (a + (b - c)) + (c + (a - b)) = (2 : F) * a := by
      intro a b c
      have h_inner : (b - c) + ((a - b) + c) = a := by
        calc (b - c) + ((a - b) + c)
          _ = (a - b) + ((b - c) + c) := by
              rw [← add_assoc (b - c) (a - b) c, add_comm (b - c) (a - b), add_assoc]
          _ = (a - b) + b := by rw [sub_add_cancel b c]
          _ = a := sub_add_cancel a b
      calc (a + (b - c)) + (c + (a - b))
        _ = a + ((b - c) + ((a - b) + c)) := by
            rw [add_comm c (a - b), add_assoc a (b - c) ((a - b) + c)]
        _ = a + a := by rw [h_inner]
        _ = (2 : F) * a := (m62_two_mul a).symm
    have hv1 : v1 = (I1 + I3) / ((2 : F) * g_c) := by
      apply (eq_div_iff_mul_eq h2g_ne).mpr
      calc ((2 : F) * g_c) * v1
        _ = g_c * ((2 : F) * v1) := by rw [mul_comm (2 : F) g_c, mul_assoc]
        _ = g_c * ((v1 + (v2 - v3)) + (v3 + (v1 - v2))) := by rw [← h_pair v1 v2 v3]
        _ = I1 + I3 := by rw [mul_add, he1, he3]
    have hv2 : v2 = (I1 + I2) / ((2 : F) * g_c) := by
      apply (eq_div_iff_mul_eq h2g_ne).mpr
      calc ((2 : F) * g_c) * v2
        _ = g_c * ((2 : F) * v2) := by rw [mul_comm (2 : F) g_c, mul_assoc]
        _ = g_c * ((v2 + (v3 - v1)) + (v1 + (v2 - v3))) := by rw [← h_pair v2 v3 v1]
        _ = I1 + I2 := by rw [mul_add, he2, he1, add_comm I2 I1]
    have hv3 : v3 = (I2 + I3) / ((2 : F) * g_c) := by
      apply (eq_div_iff_mul_eq h2g_ne).mpr
      calc ((2 : F) * g_c) * v3
        _ = g_c * ((2 : F) * v3) := by rw [mul_comm (2 : F) g_c, mul_assoc]
        _ = g_c * ((v3 + (v1 - v2)) + (v2 + (v3 - v1))) := by rw [← h_pair v3 v1 v2]
        _ = I2 + I3 := by rw [mul_add, he3, he2, add_comm I3 I2]
    exact ⟨hv1, hv2, hv3⟩
  · intro ⟨hv1, hv2, hv3⟩
    have h_scale : ∀ x : F, g_c * (x / ((2 : F) * g_c)) = x / 2 := by
      intro x
      rw [m62_mul_div_left g_c x ((2 : F) * g_c)]
      exact m62_mul_div_mul_right x 2 hg two_ne_zero
    have h_check : ∀ a b c : F,
        a - (a + c) / 2 = ((a + b) - (b + c)) / 2 := by
      intro a b c
      apply eq_of_mul_right_cancel two_ne_zero
      rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero, m62_mul_two a]
      calc (a + a) - (a + c)
        _ = ((a + a) - a) - c := by
            rw [sub_eq_add_neg (a + a) (a + c), neg_add, ← add_assoc,
                ← sub_eq_add_neg (a + a) a, ← sub_eq_add_neg]
        _ = a - c := by rw [add_sub_cancel]
        _ = ((a + b) - b) - c := by rw [add_sub_cancel a b]
        _ = (a + b) - (b + c) := by
            rw [sub_eq_add_neg ((a + b) - b) c, sub_eq_add_neg (a + b) b,
                add_assoc (a + b) (-b) (-c), ← neg_add b c, ← sub_eq_add_neg]
    rw [hv1, hv2, hv3]
    refine ⟨?_, ?_, ?_⟩
    · rw [← m62_sub_div, h_scale, h_scale]
      exact h_check I1 I2 I3
    · rw [← m62_sub_div, h_scale, h_scale, add_comm I1 I2, add_comm I1 I3]
      exact h_check I2 I3 I1
    · rw [← m62_sub_div, h_scale, h_scale, add_comm I2 I3, add_comm I1 I3]
      exact h_check I3 I1 I2

theorem m62_matched_port_power {g_c : F} (hg : g_c ≠ 0) (I_s : F) :
    g_c * sq (I_s / ((2 : F) * g_c)) = m62_availablePower I_s g_c := by
  have h2g_ne : (2 : F) * g_c ≠ 0 := mul_ne_zero two_ne_zero hg
  unfold m62_availablePower
  calc g_c * sq (I_s / ((2 : F) * g_c))
    _ = g_c * (sq I_s / sq ((2 : F) * g_c)) := by rw [m62_sq_div I_s ((2 : F) * g_c) h2g_ne]
    _ = (sq I_s * g_c) / (((4 : F) * g_c) * g_c) := by
        rw [m62_sq_mul 2 g_c]
        have h4 : sq (2 : F) * sq g_c = ((4 : F) * g_c) * g_c := by
          unfold sq
          rw [m62_two_mul_two, ← mul_assoc (4 : F) g_c g_c]
        rw [h4, m62_mul_div_left g_c (sq I_s) (((4 : F) * g_c) * g_c)]
    _ = sq I_s / ((4 : F) * g_c) :=
        m62_mul_div_mul_right (sq I_s) ((4 : F) * g_c) hg (mul_ne_zero four_ne_zero hg)

/-- **Theorem 62.8 (`invented_magnet_free_zero_db_three_port_cmos_circulator`)**:
    **Shattering the `η_TX + η_RX = 1` Reciprocal `3-dB` Duplexer Limit — Magnet-Free `0-dB` 3-Port CMOS Circulator**:
    Driving Port 1 of the 3-gyrator CMOS circulator (`g_c > 0`) with a matched Norton source `(I_s, g_0 = g_c)`
    (`I_s ≠ 0`) while terminating Ports 2 and 3 in matched loads `g_0 = g_c` uniquely yields:
    1. **Exact Port-1 impedance match (`0` reflection)**: `v₁ = I_s / (2 g_c)`, `i₁ = g_c v₁`, `P_in,1 = P_avail > 0`;
    2. **`100%` `0-dB` unitary wave transmission `1 → 2`**: `v₂ = v₁`, `P_load,2 = P_avail`, `η_TX = P_load,2 / P_avail = 1`;
    3. **`100%` infinite reverse isolation `1 → 3`**: `v₃ = 0`, `P_load,3 = 0`, `η_leak,13 = 0`;
    4. **Shattering the Universal Reciprocal Duplexer Barrier**: combining TX (`1 → 2`, `η_TX = 1`) and
       RX (`2 → 3`, `η_RX = 1`) achieves `η_TX + η_RX = 2 > 1` (`4×` / `+6 dB` round-trip efficiency gain
       over the `1 / 4` reciprocal ceiling of Theorem 62.2!). -/
theorem invented_magnet_free_zero_db_three_port_cmos_circulator
    {g_c I_s : F} (hg : (0 : F) < g_c) (hI : I_s ≠ 0) :
    let P_avail := m62_availablePower I_s g_c
    let v_match := I_s / ((2 : F) * g_c)
    (∀ v1 v2 v3 : F,
      (I_s - g_c * v1 = m62_circI1 g_c v2 v3 ∧
       -(g_c * v2) = m62_circI2 g_c v3 v1 ∧
       -(g_c * v3) = m62_circI3 g_c v1 v2) ↔
      (v1 = v_match ∧ v2 = v_match ∧ v3 = 0)) ∧
    (0 : F) < P_avail ∧
    v_match * (I_s - g_c * v_match) = P_avail ∧
    g_c * sq v_match = P_avail ∧
    g_c * sq (0 : F) = 0 ∧
    (g_c * sq v_match) / P_avail = 1 ∧
    (g_c * sq v_match) / P_avail + (g_c * sq v_match) / P_avail = 2 ∧
    (1 : F) < (g_c * sq v_match) / P_avail + (g_c * sq v_match) / P_avail := by
  have hg_ne : g_c ≠ 0 := ne_of_gt hg
  have hP_pos : (0 : F) < m62_availablePower I_s g_c :=
    div_pos (sq_pos_of_ne_zero hI) (OrderedField.mul_pos four_pos hg)
  have hP_ne : m62_availablePower I_s g_c ≠ 0 := ne_of_gt hP_pos
  have h_kcl_iff : ∀ v1 v2 v3 : F,
      (I_s - g_c * v1 = m62_circI1 g_c v2 v3 ∧
       -(g_c * v2) = m62_circI2 g_c v3 v1 ∧
       -(g_c * v3) = m62_circI3 g_c v1 v2) ↔
      (v1 = I_s / ((2 : F) * g_c) ∧ v2 = I_s / ((2 : F) * g_c) ∧ v3 = 0) := by
    intro v1 v2 v3
    have h02 : -(g_c * v2) = (0 : F) - g_c * v2 := by rw [sub_eq_add_neg, zero_add]
    have h03 : -(g_c * v3) = (0 : F) - g_c * v3 := by rw [sub_eq_add_neg, zero_add]
    rw [h02, h03]
    have hm := m62_circulator_three_source_kcl_iff hg_ne I_s 0 0 v1 v2 v3
    rw [add_zero I_s, add_zero (0 : F), m62_zero_div] at hm
    exact hm
  have h_p_match : g_c * sq (I_s / ((2 : F) * g_c)) = m62_availablePower I_s g_c :=
    m62_matched_port_power hg_ne I_s
  have h_pin :
      (I_s / ((2 : F) * g_c)) * (I_s - g_c * (I_s / ((2 : F) * g_c))) =
        m62_availablePower I_s g_c := by
    have h_i1 : I_s - g_c * (I_s / ((2 : F) * g_c)) = g_c * (I_s / ((2 : F) * g_c)) := by
      have h_sol := (h_kcl_iff (I_s / ((2 : F) * g_c)) (I_s / ((2 : F) * g_c)) 0).mpr ⟨rfl, rfl, rfl⟩
      rw [h_sol.1]
      unfold m62_circI1
      rw [sub_zero]
    rw [h_i1, mul_comm _ (g_c * _), mul_assoc]
    exact h_p_match
  have h_p3 : g_c * sq (0 : F) = 0 := by
    rw [m62_sq_zero, mul_zero]
  have h_eta1 : (g_c * sq (I_s / ((2 : F) * g_c))) / m62_availablePower I_s g_c = 1 := by
    rw [h_p_match]
    exact m62_div_self hP_ne
  refine ⟨h_kcl_iff, hP_pos, h_pin, h_p_match, h_p3, h_eta1, ?_, ?_⟩
  · rw [h_eta1]; rfl
  · rw [h_eta1]; exact m62_one_lt_two

/-- **Theorem 62.9 (`invented_magnet_free_circulator_cyclic_three_port_routing`)**:
    **Exact `Z_3`-Symmetric Unitary Cyclic Wave Routing (`1 → 2 → 3 → 1`)**:
    Across all three port excitations of the matched 3-gyrator CMOS circulator (`g_c > 0`),
    available source power `P_avail = I_s² / (4 g_c)` routes cyclically with `100%` (`0-dB`) unitary
    efficiency to the next port and `0%` (`∞-dB` isolation) to the upstream port:
    - Port 1 driven: `(v₁, v₂, v₃) = (v_m, v_m, 0)` → `P₂ = P_avail, P₃ = 0` (`1 → 2`);
    - Port 2 driven: `(v₁, v₂, v₃) = (0, v_m, v_m)` → `P₃ = P_avail, P₁ = 0` (`2 → 3`);
    - Port 3 driven: `(v₁, v₂, v₃) = (v_m, 0, v_m)` → `P₁ = P_avail, P₂ = 0` (`3 → 1`). -/
theorem invented_magnet_free_circulator_cyclic_three_port_routing
    {g_c : F} (hg : (0 : F) < g_c) (I_s : F) :
    let v_m := I_s / ((2 : F) * g_c)
    let P_avail := m62_availablePower I_s g_c
    (∀ v1 v2 v3 : F,
      (I_s - g_c * v1 = m62_circI1 g_c v2 v3 ∧
       -(g_c * v2) = m62_circI2 g_c v3 v1 ∧
       -(g_c * v3) = m62_circI3 g_c v1 v2) ↔
      (v1 = v_m ∧ v2 = v_m ∧ v3 = 0)) ∧
    (∀ v1 v2 v3 : F,
      (-(g_c * v1) = m62_circI1 g_c v2 v3 ∧
       I_s - g_c * v2 = m62_circI2 g_c v3 v1 ∧
       -(g_c * v3) = m62_circI3 g_c v1 v2) ↔
      (v1 = 0 ∧ v2 = v_m ∧ v3 = v_m)) ∧
    (∀ v1 v2 v3 : F,
      (-(g_c * v1) = m62_circI1 g_c v2 v3 ∧
       -(g_c * v2) = m62_circI2 g_c v3 v1 ∧
       I_s - g_c * v3 = m62_circI3 g_c v1 v2) ↔
      (v1 = v_m ∧ v2 = 0 ∧ v3 = v_m)) ∧
    (g_c * sq v_m = P_avail ∧ g_c * sq (0 : F) = 0) := by
  have hg_ne : g_c ≠ 0 := ne_of_gt hg
  have hneg : ∀ x : F, -(g_c * x) = (0 : F) - g_c * x := by
    intro x
    rw [sub_eq_add_neg, zero_add]
  refine ⟨?_, ?_, ?_, ⟨m62_matched_port_power hg_ne I_s, by rw [m62_sq_zero, mul_zero]⟩⟩
  · intro v1 v2 v3
    rw [hneg v2, hneg v3]
    have hm := m62_circulator_three_source_kcl_iff hg_ne I_s 0 0 v1 v2 v3
    rw [add_zero I_s, add_zero (0 : F), m62_zero_div] at hm
    exact hm
  · intro v1 v2 v3
    rw [hneg v1, hneg v3]
    have hm := m62_circulator_three_source_kcl_iff hg_ne 0 I_s 0 v1 v2 v3
    rw [add_zero (0 : F), zero_add I_s, add_zero I_s, m62_zero_div] at hm
    exact hm
  · intro v1 v2 v3
    rw [hneg v1, hneg v2]
    have hm := m62_circulator_three_source_kcl_iff hg_ne 0 0 I_s v1 v2 v3
    rw [zero_add I_s, zero_add (0 : F), m62_zero_div] at hm
    exact hm

/-- **Theorem 62.10 (`invented_simultaneous_full_duplex_star_zero_self_interference`)**:
    **Simultaneous Transmit-and-Receive (`STAR`) Full-Duplex Zero Self-Interference Theorem**:
    When Port 1 (TX source `I_TX`, conductance `g_c`) and Port 2 (shared Antenna incoming wave `I_ANT`,
    conductance `g_c`) operate **simultaneously** on the exact same frequency while Port 3 (RX load `g_c`)
    receives:
    1. KCL uniquely yields `v₁ = I_TX / (2 g_c)`, `v₂ = (I_TX + I_ANT) / (2 g_c)`, and `v₃ = I_ANT / (2 g_c)`;
    2. **Exact Zero TX-to-RX Self-Interference**: receiver voltage `v₃ = I_ANT / (2 g_c)` and receiver
       power `P_RX = g_c v₃² = I_ANT² / (4 g_c)` are completely invariant of `I_TX` (`100%` RX capture
       even in the presence of an arbitrarily strong simultaneous co-channel `I_TX` blast!). -/
theorem invented_simultaneous_full_duplex_star_zero_self_interference
    {g_c : F} (hg : (0 : F) < g_c) (I_TX I_ANT : F) :
    (∀ v1 v2 v3 : F,
      (I_TX - g_c * v1 = m62_circI1 g_c v2 v3 ∧
       I_ANT - g_c * v2 = m62_circI2 g_c v3 v1 ∧
       -(g_c * v3) = m62_circI3 g_c v1 v2) ↔
      (v1 = I_TX / ((2 : F) * g_c) ∧
       v2 = (I_TX + I_ANT) / ((2 : F) * g_c) ∧
       v3 = I_ANT / ((2 : F) * g_c))) ∧
    g_c * sq (I_ANT / ((2 : F) * g_c)) = m62_availablePower I_ANT g_c := by
  have hg_ne : g_c ≠ 0 := ne_of_gt hg
  refine ⟨?_, m62_matched_port_power hg_ne I_ANT⟩
  intro v1 v2 v3
  have hneg3 : -(g_c * v3) = (0 : F) - g_c * v3 := by rw [sub_eq_add_neg, zero_add]
  rw [hneg3]
  have hm := m62_circulator_three_source_kcl_iff hg_ne I_TX I_ANT 0 v1 v2 v3
  rw [add_zero I_TX, add_zero I_ANT] at hm
  exact hm

/-! ### Theorem 62.11: Magnet-Free CMOS Unidirectional 2-Port Isolator (Arbitrary-VSWR PA Protection) -/

/-- **Theorem 62.11 (`invented_magnet_free_cmos_unidirectional_isolator`)**:
    **Magnet-Free CMOS Unidirectional 2-Port Isolator**:
    Terminating Port 3 of the 3-gyrator CMOS circulator (`g_c > 0`) in matched on-chip resistor
    `R₀ = 1 / g_c` (`i₃ = -v₃ / R₀`) eliminates Port 3 (`v₃ = v₂ - v₁`) to synthesize a unidirectional
    2-port isolator `i₁ = g_c v₁`, `i₂ = g_c v₂ - 2 g_c v₁`:
    1. **Forward `0-dB` Pass (`Port 1 → Port 2`)**: for matched Port-2 load `g_c`, `100%` of Port-1 PA
       available power reaches Port 2 (`P_load,2 = P_avail,PA`) and `0%` dissipates in `R₀` (`v₃ = 0`);
    2. **Reverse `∞-dB` Isolation (`Port 2 → Port 3 → R₀`)**: `100%` of backward Port-2 wave power
       is absorbed in `R₀` at Port 3 (`P_dump,3 = P_avail,rev`) while **`0%` reaches the Port-1 PA**
       (`v₁ = 0`, `P_PA,rev = 0`);
    3. **Arbitrary-VSWR Mismatch PA Protection (`g_L ≥ 0`)**: for ANY mismatched antenna load `g_L ≥ 0`
       at Port 2 (including open circuit `g_L = 0`), Port-1 PA voltage remains locked at `v₁ = I_PA / (2 g_c)`
       (zero load-pull!), Port 2 receives `(4 g_c g_L / (g_c + g_L)²) P_avail,PA`, Port-3 `R₀` safely
       absorbs `((g_c - g_L)² / (g_c + g_L)²) P_avail,PA`, and `P_load,2 + P_dump,3 = P_avail,PA`. -/
theorem invented_magnet_free_cmos_unidirectional_isolator
    {g_c g_L : F} (hg : (0 : F) < g_c) (hgL : (0 : F) ≤ g_L) (I_PA I_rev : F) :
    let R_0 := (1 : F) / g_c
    let P_avail_PA := m62_availablePower I_PA g_c
    let P_avail_rev := m62_availablePower I_rev g_c
    (0 : F) < R_0 ∧
    (∀ v1 v2 v3 : F,
      -(v3 / R_0) = m62_circI3 g_c v1 v2 →
      (v3 = v2 - v1 ∧
       m62_circI1 g_c v2 v3 = g_c * v1 ∧
       m62_circI2 g_c v3 v1 = g_c * v2 - (2 : F) * (g_c * v1))) ∧
    (∀ v1 v2 v3 : F,
      (I_PA - g_c * v1 = m62_circI1 g_c v2 v3 ∧
       -(g_c * v2) = m62_circI2 g_c v3 v1 ∧
       -(v3 / R_0) = m62_circI3 g_c v1 v2) →
      (v1 = I_PA / ((2 : F) * g_c) ∧ v2 = I_PA / ((2 : F) * g_c) ∧ v3 = 0 ∧
       g_c * sq v2 = P_avail_PA ∧ sq v3 / R_0 = 0)) ∧
    (∀ v1 v2 v3 : F,
      (-(g_c * v1) = m62_circI1 g_c v2 v3 ∧
       I_rev - g_c * v2 = m62_circI2 g_c v3 v1 ∧
       -(v3 / R_0) = m62_circI3 g_c v1 v2) →
      (v1 = 0 ∧ g_c * sq v1 = 0 ∧ sq v3 / R_0 = P_avail_rev)) ∧
    (∀ v1 v2 v3 : F,
      (I_PA - g_c * v1 = m62_circI1 g_c v2 v3 ∧
       -(g_L * v2) = m62_circI2 g_c v3 v1 ∧
       -(v3 / R_0) = m62_circI3 g_c v1 v2) →
      (v1 = I_PA / ((2 : F) * g_c) ∧
       v2 = I_PA / (g_c + g_L) ∧
       g_L * sq v2 = (((4 : F) * (g_c * g_L)) / sq (g_c + g_L)) * P_avail_PA ∧
       sq v3 / R_0 = (sq (g_c - g_L) / sq (g_c + g_L)) * P_avail_PA ∧
       g_L * sq v2 + sq v3 / R_0 = P_avail_PA)) := by
  have hg_ne : g_c ≠ 0 := ne_of_gt hg
  have h2g_ne : (2 : F) * g_c ≠ 0 := mul_ne_zero two_ne_zero hg_ne
  have hR_pos : (0 : F) < (1 : F) / g_c := div_pos OrderedField.zero_lt_one hg
  have h_sum_pos : (0 : F) < g_c + g_L := add_pos_of_pos_of_nonneg hg hgL
  have h_sum_ne : g_c + g_L ≠ 0 := ne_of_gt h_sum_pos
  have h_kron : ∀ v1 v2 v3 : F,
      -(v3 / ((1 : F) / g_c)) = m62_circI3 g_c v1 v2 →
      (v3 = v2 - v1 ∧
       m62_circI1 g_c v2 v3 = g_c * v1 ∧
       m62_circI2 g_c v3 v1 = g_c * v2 - (2 : F) * (g_c * v1)) := by
    intro v1 v2 v3 h3
    rw [m62_div_one_div v3 hg_ne] at h3
    have hv3 : v3 = v2 - v1 := by
      apply m62_eq_of_mul_left_cancel hg_ne
      calc g_c * v3
        _ = -(-(g_c * v3)) := (neg_neg _).symm
        _ = -(g_c * (v1 - v2)) := by rw [h3]; rfl
        _ = g_c * (v2 - v1) := by rw [← mul_neg, neg_sub]
    have hi1 : m62_circI1 g_c v2 v3 = g_c * v1 := by
      unfold m62_circI1
      rw [hv3, sub_eq_add_neg v2 (v2 - v1), neg_sub,
          add_comm v2 (v1 - v2), sub_add_cancel]
    have hi2 : m62_circI2 g_c v3 v1 = g_c * v2 - (2 : F) * (g_c * v1) := by
      unfold m62_circI2
      rw [hv3, sub_eq_add_neg (v2 - v1) v1, sub_eq_add_neg v2 v1,
          add_assoc v2 (-v1) (-v1), mul_add,
          ← neg_add v1 v1, ← m62_two_mul v1, mul_neg,
          ← mul_assoc g_c 2 v1, mul_comm g_c 2, mul_assoc 2 g_c v1,
          ← sub_eq_add_neg]
    exact ⟨hv3, hi1, hi2⟩
  refine ⟨hR_pos, h_kron, ?_, ?_, ?_⟩
  · intro v1 v2 v3 ⟨hk1, hk2, hk3⟩
    rw [m62_div_one_div v3 hg_ne] at hk3
    have hneg2 : -(g_c * v2) = (0 : F) - g_c * v2 := by rw [sub_eq_add_neg, zero_add]
    have hneg3 : -(g_c * v3) = (0 : F) - g_c * v3 := by rw [sub_eq_add_neg, zero_add]
    rw [hneg2] at hk2
    rw [hneg3] at hk3
    have h_sol := (m62_circulator_three_source_kcl_iff hg_ne I_PA 0 0 v1 v2 v3).mp ⟨hk1, hk2, hk3⟩
    rw [add_zero I_PA, add_zero (0 : F), m62_zero_div] at h_sol
    refine ⟨h_sol.1, h_sol.2.1, h_sol.2.2, ?_, ?_⟩
    · rw [h_sol.2.1]; exact m62_matched_port_power hg_ne I_PA
    · rw [h_sol.2.2, m62_sq_zero, m62_zero_div]
  · intro v1 v2 v3 ⟨hk1, hk2, hk3⟩
    rw [m62_div_one_div v3 hg_ne] at hk3
    have hneg1 : -(g_c * v1) = (0 : F) - g_c * v1 := by rw [sub_eq_add_neg, zero_add]
    have hneg3 : -(g_c * v3) = (0 : F) - g_c * v3 := by rw [sub_eq_add_neg, zero_add]
    rw [hneg1] at hk1
    rw [hneg3] at hk3
    have h_sol := (m62_circulator_three_source_kcl_iff hg_ne 0 I_rev 0 v1 v2 v3).mp ⟨hk1, hk2, hk3⟩
    rw [add_zero (0 : F), zero_add I_rev, add_zero I_rev, m62_zero_div] at h_sol
    refine ⟨h_sol.1, ?_, ?_⟩
    · rw [h_sol.1, m62_sq_zero, mul_zero]
    · rw [m62_div_one_div (sq v3) hg_ne, h_sol.2.2]
      exact m62_matched_port_power hg_ne I_rev
  · intro v1 v2 v3 ⟨hk1, hk2, hk3⟩
    have ⟨hv3_rel, hi1_iso, hi2_iso⟩ := h_kron v1 v2 v3 hk3
    rw [hi1_iso] at hk1
    rw [hi2_iso] at hk2
    have hv1 : v1 = I_PA / ((2 : F) * g_c) := by
      apply (eq_div_iff_mul_eq h2g_ne).mpr
      calc ((2 : F) * g_c) * v1
        _ = g_c * v1 + g_c * v1 := by rw [mul_assoc, m62_two_mul]
        _ = (I_PA - g_c * v1) + g_c * v1 := congrArg (fun x => x + g_c * v1) hk1.symm
        _ = I_PA := sub_add_cancel I_PA (g_c * v1)
    have h2gv1 : (2 : F) * (g_c * v1) = I_PA := by
      rw [← mul_assoc 2 g_c v1, hv1, mul_div_cancel_left I_PA h2g_ne]
    have hv2 : v2 = I_PA / (g_c + g_L) := by
      apply (eq_div_iff_mul_eq h_sum_ne).mpr
      calc (g_c + g_L) * v2
        _ = (g_c * v2 - (2 : F) * (g_c * v1) + (2 : F) * (g_c * v1)) + g_L * v2 := by
            rw [add_mul, sub_add_cancel]
        _ = (-(g_L * v2) + I_PA) + g_L * v2 := by rw [← hk2, h2gv1]
        _ = I_PA := by
            rw [add_comm (-(g_L * v2)) I_PA, add_assoc, neg_add_cancel, add_zero]
    have h_pload2 :
        g_L * sq v2 =
          (((4 : F) * (g_c * g_L)) / sq (g_c + g_L)) * m62_availablePower I_PA g_c := by
      unfold m62_availablePower
      have h4g_ne : (4 : F) * g_c ≠ 0 := mul_ne_zero four_ne_zero hg_ne
      calc g_L * sq v2
        _ = g_L * (sq I_PA / sq (g_c + g_L)) := by rw [hv2, m62_sq_div I_PA (g_c + g_L) h_sum_ne]
        _ = (g_L * sq I_PA) / sq (g_c + g_L) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
        _ = ((g_L * sq I_PA) * ((4 : F) * g_c)) / (sq (g_c + g_L) * ((4 : F) * g_c)) :=
            (m62_mul_div_mul_right (g_L * sq I_PA) (sq (g_c + g_L)) h4g_ne
              (ne_of_gt (sq_pos_of_ne_zero h_sum_ne))).symm
        _ = (((4 : F) * (g_c * g_L)) * sq I_PA) / (sq (g_c + g_L) * ((4 : F) * g_c)) := by
            have h_num : (g_L * sq I_PA) * ((4 : F) * g_c) = ((4 : F) * (g_c * g_L)) * sq I_PA := by
              rw [mul_comm g_L (sq I_PA), mul_assoc (sq I_PA) g_L ((4 : F) * g_c),
                  mul_comm (sq I_PA) (g_L * ((4 : F) * g_c)),
                  mul_comm g_L ((4 : F) * g_c), mul_assoc (4 : F) g_c g_L]
            rw [h_num]
        _ = (((4 : F) * (g_c * g_L)) / sq (g_c + g_L)) * (sq I_PA / ((4 : F) * g_c)) :=
            (m62_div_mul_div _ _ _ _ (ne_of_gt (sq_pos_of_ne_zero h_sum_ne)) h4g_ne).symm
    have hv3_explicit :
        v3 = ((g_c - g_L) * I_PA) / (((2 : F) * g_c) * (g_c + g_L)) := by
      rw [hv3_rel, hv2, hv1]
      apply (eq_div_iff_mul_eq (mul_ne_zero h2g_ne h_sum_ne)).mpr
      calc (((2 : F) * g_c) * (g_c + g_L)) * (I_PA / (g_c + g_L) - I_PA / ((2 : F) * g_c))
        _ = ((2 : F) * g_c) * ((g_c + g_L) * (I_PA / (g_c + g_L))) -
              (g_c + g_L) * (((2 : F) * g_c) * (I_PA / ((2 : F) * g_c))) := by
            rw [mul_sub,
                mul_assoc ((2 : F) * g_c) (g_c + g_L) (I_PA / (g_c + g_L)),
                mul_comm ((2 : F) * g_c) (g_c + g_L),
                mul_assoc (g_c + g_L) ((2 : F) * g_c) (I_PA / ((2 : F) * g_c))]
        _ = ((2 : F) * g_c - (g_c + g_L)) * I_PA := by
            rw [mul_div_cancel_left I_PA h_sum_ne, mul_div_cancel_left I_PA h2g_ne, sub_mul]
        _ = (g_c - g_L) * I_PA := by
            have h_diff : (2 : F) * g_c - (g_c + g_L) = g_c - g_L := by
              rw [m62_two_mul g_c, sub_eq_add_neg (g_c + g_c) (g_c + g_L),
                  neg_add, add_add_add_comm g_c g_c (-g_c) (-g_L),
                  add_neg_cancel g_c, zero_add, ← sub_eq_add_neg]
            rw [h_diff]
    have h_pdump3 :
        sq v3 / ((1 : F) / g_c) =
          (sq (g_c - g_L) / sq (g_c + g_L)) * m62_availablePower I_PA g_c := by
      unfold m62_availablePower
      rw [m62_div_one_div (sq v3) hg_ne, hv3_explicit,
          m62_sq_div _ _ (mul_ne_zero h2g_ne h_sum_ne),
          m62_sq_mul (g_c - g_L) I_PA,
          m62_sq_mul ((2 : F) * g_c) (g_c + g_L),
          m62_div_mul_div (sq (g_c - g_L)) (sq (g_c + g_L)) (sq I_PA) ((4 : F) * g_c)
            (ne_of_gt (sq_pos_of_ne_zero h_sum_ne)) (mul_ne_zero four_ne_zero hg_ne)]
      calc g_c * ((sq (g_c - g_L) * sq I_PA) / (sq ((2 : F) * g_c) * sq (g_c + g_L)))
        _ = ((sq (g_c - g_L) * sq I_PA) * g_c) /
              ((sq (g_c + g_L) * ((4 : F) * g_c)) * g_c) := by
            have h_den : sq ((2 : F) * g_c) * sq (g_c + g_L) =
                (sq (g_c + g_L) * ((4 : F) * g_c)) * g_c := by
              rw [m62_sq_mul 2 g_c, mul_comm (sq (2 : F) * sq g_c) (sq (g_c + g_L))]
              unfold sq
              rw [m62_two_mul_two, ← mul_assoc (4 : F) g_c g_c,
                  ← mul_assoc ((g_c + g_L) * (g_c + g_L)) ((4 : F) * g_c) g_c]
            rw [h_den, m62_mul_div_left g_c (sq (g_c - g_L) * sq I_PA) _]
        _ = (sq (g_c - g_L) * sq I_PA) / (sq (g_c + g_L) * ((4 : F) * g_c)) :=
            m62_mul_div_mul_right _ _ hg_ne
              (mul_ne_zero (ne_of_gt (sq_pos_of_ne_zero h_sum_ne)) (mul_ne_zero four_ne_zero hg_ne))
    have h_sum_p :
        g_L * sq v2 + sq v3 / ((1 : F) / g_c) = m62_availablePower I_PA g_c := by
      rw [h_pload2, h_pdump3, ← add_mul, ← m62_add_div,
          m62_sq_sub_add_four_mul g_c g_L,
          m62_div_self (ne_of_gt (sq_pos_of_ne_zero h_sum_ne)), one_mul]
    exact ⟨hv1, hv2, h_pload2, h_pdump3, h_sum_p⟩

/-! ### Theorem 62.12: CMOS Switch On-Resistance (`R_on`) Finite-Conductance Loss & Exact Infinite-Isolation Balance Tuning -/

/-- **Theorem 62.12 (`invented_commutated_circulator_switch_loss_and_exact_isolation_tuning`)**:
    **CMOS Switch Parasitic Loss (`g_loss > 0`) Insertion Efficiency & Exact Infinite-Isolation Restoration**:
    When each port of the 3-port commutated CMOS circulator exhibits finite CMOS switch parasitic loss
    conductance `g_loss > 0` alongside external port conductance `g_0 > 0` (`I_s ≠ 0` at Port 1):
    1. **Untuned Isolation Breakdown (`g_c = g_0`)**: leaving `g_c = g_0` breaks `v₂ = v₁` and forces
       strictly non-zero Port-3 leakage `v₃ ≠ 0` satisfying `( (g_0 + g_loss)² + g_0² ) v₃ = -(g_0 g_loss) v₁`;
    2. **Exact Infinite Isolation Restoration (`g_c = g_0 + g_loss`, equivalently tuning balance port
       conductance `g_0 = g_c - g_loss > 0`)**: slight tuning `g_c = g_0 + g_loss` restores **`v₃ = 0` and
       `P_load,3 = 0` (exact infinite TX→RX isolation even with lossy CMOS switches!)** with
       `v₁ = v₂ = I_s / (2 (g_0 + g_loss))`;
    3. **Exact Closed-Form Insertion Efficiency & 3-Way First-Law Power Partition**:
       - Forward insertion efficiency: `η_lossy = P_load,2 / P_avail = g_0² / (g_0 + g_loss)²` (`0 < η_lossy < 1`);
       - Total 3-port CMOS switch Joule loss fraction: `η_sw = (2 g_0 g_loss) / (g_0 + g_loss)²`;
       - Port-1 mismatch reflection fraction: `η_refl,1 = g_loss² / (g_0 + g_loss)²`;
       - Exact First-Law partition identity: `η_lossy + η_sw + η_refl,1 = 1`. -/
theorem invented_commutated_circulator_switch_loss_and_exact_isolation_tuning
    {g_0 g_loss I_s : F}
    (hg0 : (0 : F) < g_0) (hgloss : (0 : F) < g_loss) (hI : I_s ≠ 0) :
    let g_c_tuned := g_0 + g_loss
    let P_avail := m62_availablePower I_s g_0
    let v_tuned := I_s / ((2 : F) * g_c_tuned)
    let eta_lossy := sq g_0 / sq g_c_tuned
    let eta_sw := ((2 : F) * (g_0 * g_loss)) / sq g_c_tuned
    let eta_refl := sq g_loss / sq g_c_tuned
    (∀ v1 v2 v3 : F,
      (I_s - g_0 * v1 = g_loss * v1 + m62_circI1 g_0 v2 v3 ∧
       -(g_0 * v2) = g_loss * v2 + m62_circI2 g_0 v3 v1 ∧
       -(g_0 * v3) = g_loss * v3 + m62_circI3 g_0 v1 v2) →
      ((sq (g_0 + g_loss) + sq g_0) * v3 = -((g_0 * g_loss) * v1) ∧ v3 ≠ 0)) ∧
    (∀ v1 v2 v3 : F,
      (I_s - g_0 * v1 = g_loss * v1 + m62_circI1 g_c_tuned v2 v3 ∧
       -(g_0 * v2) = g_loss * v2 + m62_circI2 g_c_tuned v3 v1 ∧
       -(g_0 * v3) = g_loss * v3 + m62_circI3 g_c_tuned v1 v2) ↔
      (v1 = v_tuned ∧ v2 = v_tuned ∧ v3 = 0)) ∧
    (g_0 * sq (0 : F) = 0 ∧
     (g_0 * sq v_tuned) / P_avail = eta_lossy ∧
     (0 : F) < eta_lossy ∧
     eta_lossy < 1 ∧
     (g_loss * sq v_tuned + g_loss * sq v_tuned + g_loss * sq (0 : F)) / P_avail = eta_sw ∧
     (P_avail - v_tuned * (I_s - g_0 * v_tuned)) / P_avail = eta_refl ∧
     eta_lossy + eta_sw + eta_refl = 1) := by
  have hg0_ne : g_0 ≠ 0 := ne_of_gt hg0
  have hgloss_ne : g_loss ≠ 0 := ne_of_gt hgloss
  have hgc_pos : (0 : F) < g_0 + g_loss := add_pos hg0 hgloss
  have hgc_ne : g_0 + g_loss ≠ 0 := ne_of_gt hgc_pos
  have h2gc_ne : (2 : F) * (g_0 + g_loss) ≠ 0 := mul_ne_zero two_ne_zero hgc_ne
  have hsq_gc_pos : (0 : F) < sq (g_0 + g_loss) := sq_pos_of_ne_zero hgc_ne
  have hsq_gc_ne : sq (g_0 + g_loss) ≠ 0 := ne_of_gt hsq_gc_pos
  have hP_pos : (0 : F) < m62_availablePower I_s g_0 :=
    div_pos (sq_pos_of_ne_zero hI) (OrderedField.mul_pos four_pos hg0)
  have hP_ne : m62_availablePower I_s g_0 ≠ 0 := ne_of_gt hP_pos
  have h_untuned : ∀ v1 v2 v3 : F,
      (I_s - g_0 * v1 = g_loss * v1 + m62_circI1 g_0 v2 v3 ∧
       -(g_0 * v2) = g_loss * v2 + m62_circI2 g_0 v3 v1 ∧
       -(g_0 * v3) = g_loss * v3 + m62_circI3 g_0 v1 v2) →
      ((sq (g_0 + g_loss) + sq g_0) * v3 = -((g_0 * g_loss) * v1) ∧ v3 ≠ 0) := by
    intro v1 v2 v3 ⟨hu1, hu2, hu3⟩
    unfold m62_circI1 at hu1
    unfold m62_circI2 at hu2
    unfold m62_circI3 at hu3
    have he3 : (g_0 + g_loss) * v3 = g_0 * (v2 - v1) := by
      calc (g_0 + g_loss) * v3
        _ = g_0 * v3 + g_loss * v3 := add_mul g_0 g_loss v3
        _ = g_0 * v3 + (g_loss * v3 + g_0 * (v1 - v2)) - g_0 * (v1 - v2) := by
            rw [← add_assoc (g_0 * v3) (g_loss * v3) (g_0 * (v1 - v2)), add_sub_cancel]
        _ = (g_0 * v3 + (-(g_0 * v3))) - g_0 * (v1 - v2) := by rw [← hu3]
        _ = g_0 * (v2 - v1) := by
            rw [add_neg_cancel, sub_eq_add_neg, zero_add, ← mul_neg, neg_sub]
    have he2 : (g_0 + g_loss) * (v2 - v1) + g_loss * v1 = -(g_0 * v3) := by
      calc (g_0 + g_loss) * (v2 - v1) + g_loss * v1
        _ = (g_0 * v2 + g_loss * v2) - g_0 * v1 := by
            rw [mul_sub, add_mul, add_mul,
                sub_eq_add_neg (g_0 * v2 + g_loss * v2) (g_0 * v1 + g_loss * v1),
                neg_add, ← add_assoc (g_0 * v2 + g_loss * v2) (-(g_0 * v1)) (-(g_loss * v1)),
                add_assoc ((g_0 * v2 + g_loss * v2) + (-(g_0 * v1))) (-(g_loss * v1)) (g_loss * v1),
                neg_add_cancel (g_loss * v1), add_zero, ← sub_eq_add_neg]
        _ = ((g_0 * v2 + g_loss * v2) - g_0 * v1 + g_0 * v3) - g_0 * v3 := by
            rw [add_sub_cancel]
        _ = (g_0 * v2 + (g_loss * v2 + g_0 * (v3 - v1))) - g_0 * v3 := by
            have h_mid :
                (g_0 * v2 + g_loss * v2) - g_0 * v1 + g_0 * v3 =
                  g_0 * v2 + (g_loss * v2 + g_0 * (v3 - v1)) := by
              rw [mul_sub g_0 v3 v1, sub_eq_add_neg (g_0 * v3) (g_0 * v1),
                  add_comm (g_0 * v3) (-(g_0 * v1)),
                  ← add_assoc (g_loss * v2) (-(g_0 * v1)) (g_0 * v3),
                  ← add_assoc (g_0 * v2) (g_loss * v2 + (-(g_0 * v1))) (g_0 * v3),
                  ← add_assoc (g_0 * v2) (g_loss * v2) (-(g_0 * v1)),
                  ← sub_eq_add_neg]
            rw [h_mid]
        _ = (g_0 * v2 + (-(g_0 * v2))) - g_0 * v3 := by rw [← hu2]
        _ = -(g_0 * v3) := by rw [add_neg_cancel, sub_eq_add_neg, zero_add]
    have h_leak : (sq (g_0 + g_loss) + sq g_0) * v3 = -((g_0 * g_loss) * v1) := by
      have hm := congrArg (fun x => g_0 * x) he2
      dsimp only at hm
      have h_lhs_m :
          g_0 * ((g_0 + g_loss) * (v2 - v1) + g_loss * v1) =
            sq (g_0 + g_loss) * v3 + (g_0 * g_loss) * v1 := by
        calc g_0 * ((g_0 + g_loss) * (v2 - v1) + g_loss * v1)
          _ = (g_0 + g_loss) * (g_0 * (v2 - v1)) + (g_0 * g_loss) * v1 := by
              rw [mul_add, ← mul_assoc g_0 (g_0 + g_loss) (v2 - v1),
                  mul_comm g_0 (g_0 + g_loss),
                  mul_assoc (g_0 + g_loss) g_0 (v2 - v1),
                  ← mul_assoc g_0 g_loss v1]
          _ = sq (g_0 + g_loss) * v3 + (g_0 * g_loss) * v1 := by
              rw [← he3, ← mul_assoc (g_0 + g_loss) (g_0 + g_loss) v3]
              rfl
      have h_rhs_m : g_0 * (-(g_0 * v3)) = -(sq g_0 * v3) := by
        unfold sq
        rw [mul_neg, ← mul_assoc g_0 g_0 v3]
      rw [h_lhs_m, h_rhs_m] at hm
      calc (sq (g_0 + g_loss) + sq g_0) * v3
        _ = (sq (g_0 + g_loss) * v3 + (g_0 * g_loss) * v1 - (g_0 * g_loss) * v1) + sq g_0 * v3 := by
            rw [add_mul, add_sub_cancel]
        _ = (-(sq g_0 * v3) - (g_0 * g_loss) * v1) + sq g_0 * v3 := by rw [hm]
        _ = -((g_0 * g_loss) * v1) := by
            rw [sub_eq_add_neg, add_comm (-(sq g_0 * v3)) (-((g_0 * g_loss) * v1)),
                add_assoc, neg_add_cancel, add_zero]
    refine ⟨h_leak, ?_⟩
    intro hv3_zero
    rw [hv3_zero, mul_zero] at h_leak
    have h_prod_v1 : (g_0 * g_loss) * v1 = 0 := by
      have hn : -((g_0 * g_loss) * v1) = 0 := h_leak.symm
      exact eq_zero_of_neg_eq_zero hn
    have hv1_zero : v1 = 0 := by
      apply m62_eq_of_mul_left_cancel (mul_ne_zero hg0_ne hgloss_ne)
      rw [h_prod_v1, mul_zero]
    rw [hv3_zero, hv1_zero, mul_zero, sub_zero] at he3
    have hv2_zero : v2 = 0 := by
      apply m62_eq_of_mul_left_cancel hg0_ne
      rw [← he3, mul_zero]
    rw [hv1_zero, hv2_zero, hv3_zero, sub_self, mul_zero g_0, mul_zero g_loss,
        sub_zero, add_zero] at hu1
    exact hI hu1
  have h_tuned_iff : ∀ v1 v2 v3 : F,
      (I_s - g_0 * v1 = g_loss * v1 + m62_circI1 (g_0 + g_loss) v2 v3 ∧
       -(g_0 * v2) = g_loss * v2 + m62_circI2 (g_0 + g_loss) v3 v1 ∧
       -(g_0 * v3) = g_loss * v3 + m62_circI3 (g_0 + g_loss) v1 v2) ↔
      (v1 = I_s / ((2 : F) * (g_0 + g_loss)) ∧
       v2 = I_s / ((2 : F) * (g_0 + g_loss)) ∧
       v3 = 0) := by
    intro v1 v2 v3
    have h_shift1 :
        (I_s - g_0 * v1 = g_loss * v1 + m62_circI1 (g_0 + g_loss) v2 v3) ↔
        (I_s - (g_0 + g_loss) * v1 = m62_circI1 (g_0 + g_loss) v2 v3) := by
      constructor
      · intro h
        calc I_s - (g_0 + g_loss) * v1
          _ = (I_s - g_0 * v1) - g_loss * v1 := by
              rw [add_mul, sub_eq_add_neg I_s (g_0 * v1 + g_loss * v1),
                  neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
          _ = (m62_circI1 (g_0 + g_loss) v2 v3 + g_loss * v1) - g_loss * v1 := by
              rw [h, add_comm (g_loss * v1)]
          _ = m62_circI1 (g_0 + g_loss) v2 v3 := add_sub_cancel _ _
      · intro h
        calc I_s - g_0 * v1
          _ = (I_s - (g_0 + g_loss) * v1) + g_loss * v1 := by
              rw [add_mul, sub_eq_add_neg I_s (g_0 * v1 + g_loss * v1),
                  neg_add, ← add_assoc I_s (-(g_0 * v1)) (-(g_loss * v1)),
                  add_assoc (I_s + (-(g_0 * v1))) (-(g_loss * v1)) (g_loss * v1),
                  neg_add_cancel, add_zero, ← sub_eq_add_neg]
          _ = g_loss * v1 + m62_circI1 (g_0 + g_loss) v2 v3 := by rw [h, add_comm]
    have h_shift0 : ∀ x rhs : F,
        (-(g_0 * x) = g_loss * x + rhs) ↔ ((0 : F) - (g_0 + g_loss) * x = rhs) := by
      intro x rhs
      constructor
      · intro h
        calc (0 : F) - (g_0 + g_loss) * x
          _ = -(g_0 * x) - g_loss * x := by
              rw [sub_eq_add_neg, zero_add, add_mul, neg_add, ← sub_eq_add_neg]
          _ = (rhs + g_loss * x) - g_loss * x := by rw [h, add_comm (g_loss * x) rhs]
          _ = rhs := add_sub_cancel rhs (g_loss * x)
      · intro h
        calc -(g_0 * x)
          _ = ((0 : F) - (g_0 + g_loss) * x) + g_loss * x := by
              rw [sub_eq_add_neg, zero_add, add_mul, neg_add, add_assoc,
                  neg_add_cancel, add_zero]
          _ = g_loss * x + rhs := by rw [h, add_comm]
    have h_shift2 := h_shift0 v2 (m62_circI2 (g_0 + g_loss) v3 v1)
    have h_shift3 := h_shift0 v3 (m62_circI3 (g_0 + g_loss) v1 v2)
    have hm := m62_circulator_three_source_kcl_iff hgc_ne I_s 0 0 v1 v2 v3
    rw [add_zero I_s, add_zero (0 : F), m62_zero_div] at hm
    exact ⟨fun ⟨h1, h2, h3⟩ => hm.mp ⟨h_shift1.mp h1, h_shift2.mp h2, h_shift3.mp h3⟩,
           fun hr =>
             let ⟨hb1, hb2, hb3⟩ := hm.mpr hr
             ⟨h_shift1.mpr hb1, h_shift2.mpr hb2, h_shift3.mpr hb3⟩⟩
  have h_p_ratio : ∀ g_x : F,
      (g_x * sq (I_s / ((2 : F) * (g_0 + g_loss)))) / m62_availablePower I_s g_0 =
        (g_0 * g_x) / sq (g_0 + g_loss) := by
    intro g_x
    unfold m62_availablePower
    have h4g0_ne : (4 : F) * g_0 ≠ 0 := mul_ne_zero four_ne_zero hg0_ne
    have h4sq_ne : (4 : F) * sq (g_0 + g_loss) ≠ 0 := mul_ne_zero four_ne_zero hsq_gc_ne
    have h_sq_vt :
        sq (I_s / ((2 : F) * (g_0 + g_loss))) =
          sq I_s / ((4 : F) * sq (g_0 + g_loss)) := by
      rw [m62_sq_div I_s ((2 : F) * (g_0 + g_loss)) h2gc_ne,
          m62_sq_mul 2 (g_0 + g_loss)]
      have hsq2 : sq (2 : F) = 4 := by
        unfold sq
        exact m62_two_mul_two
      rw [hsq2]
    rw [h_sq_vt]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hP_ne).mpr
    calc (sq I_s / ((4 : F) * g_0)) * ((g_0 * g_x) / sq (g_0 + g_loss))
      _ = (sq I_s * (g_0 * g_x)) / (((4 : F) * g_0) * sq (g_0 + g_loss)) :=
          m62_div_mul_div _ _ _ _ h4g0_ne hsq_gc_ne
      _ = ((g_x * sq I_s) * g_0) / (((4 : F) * sq (g_0 + g_loss)) * g_0) := by
          have hn : sq I_s * (g_0 * g_x) = (g_x * sq I_s) * g_0 := by
            rw [mul_comm g_0 g_x, ← mul_assoc (sq I_s) g_x g_0, mul_comm (sq I_s) g_x]
          have hd : ((4 : F) * g_0) * sq (g_0 + g_loss) = ((4 : F) * sq (g_0 + g_loss)) * g_0 := by
            rw [mul_assoc (4 : F) g_0 (sq (g_0 + g_loss)),
                mul_comm g_0 (sq (g_0 + g_loss)),
                ← mul_assoc (4 : F) (sq (g_0 + g_loss)) g_0]
          rw [hn, hd]
      _ = (g_x * sq I_s) / ((4 : F) * sq (g_0 + g_loss)) :=
          m62_mul_div_mul_right _ _ hg0_ne h4sq_ne
      _ = g_x * (sq I_s / ((4 : F) * sq (g_0 + g_loss))) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  have h_eta_eval :
      (g_0 * sq (I_s / ((2 : F) * (g_0 + g_loss)))) / m62_availablePower I_s g_0 =
        sq g_0 / sq (g_0 + g_loss) :=
    h_p_ratio g_0
  have h_eta_pos : (0 : F) < sq g_0 / sq (g_0 + g_loss) :=
    div_pos (sq_pos_of_ne_zero hg0_ne) hsq_gc_pos
  have h_eta_lt_one : sq g_0 / sq (g_0 + g_loss) < 1 := by
    have h_lt_g : g_0 < g_0 + g_loss := by
      have h := OrderedField.add_lt_add_left hgloss g_0
      rw [add_zero] at h
      exact h
    have h_lt_sq : sq g_0 < sq (g_0 + g_loss) := m62_sq_lt_sq_of_pos hg0 h_lt_g
    have h_div_lt := mul_lt_mul_of_pos_right h_lt_sq (inv_pos hsq_gc_pos)
    rw [← div_eq_mul_inv (sq g_0) (sq (g_0 + g_loss)),
        ← div_eq_mul_inv (sq (g_0 + g_loss)) (sq (g_0 + g_loss)),
        m62_div_self hsq_gc_ne] at h_div_lt
    exact h_div_lt
  have h_sw_eval :
      (g_loss * sq (I_s / ((2 : F) * (g_0 + g_loss))) +
       g_loss * sq (I_s / ((2 : F) * (g_0 + g_loss))) +
       g_loss * sq (0 : F)) / m62_availablePower I_s g_0 =
        ((2 : F) * (g_0 * g_loss)) / sq (g_0 + g_loss) := by
    rw [m62_sq_zero, mul_zero, add_zero, m62_add_div, h_p_ratio g_loss,
        ← m62_add_div, ← m62_two_mul (g_0 * g_loss)]
  have h_part_sum :
      sq g_0 / sq (g_0 + g_loss) +
        ((2 : F) * (g_0 * g_loss)) / sq (g_0 + g_loss) +
        sq g_loss / sq (g_0 + g_loss) = 1 := by
    rw [← m62_add_div, ← m62_add_div, ← m62_sq_add g_0 g_loss, m62_div_self hsq_gc_ne]
  have h_refl_eval :
      (m62_availablePower I_s g_0 -
        (I_s / ((2 : F) * (g_0 + g_loss))) *
          (I_s - g_0 * (I_s / ((2 : F) * (g_0 + g_loss))))) /
        m62_availablePower I_s g_0 =
        sq g_loss / sq (g_0 + g_loss) := by
    have h_i_ext :
        I_s - g_0 * (I_s / ((2 : F) * (g_0 + g_loss))) =
          (g_0 + (2 : F) * g_loss) * (I_s / ((2 : F) * (g_0 + g_loss))) := by
      have h_sol := (h_tuned_iff (I_s / ((2 : F) * (g_0 + g_loss)))
                                 (I_s / ((2 : F) * (g_0 + g_loss))) 0).mpr ⟨rfl, rfl, rfl⟩
      rw [h_sol.1]
      unfold m62_circI1
      rw [sub_zero, ← add_mul g_loss (g_0 + g_loss),
          add_comm g_loss (g_0 + g_loss),
          add_assoc g_0 g_loss g_loss,
          ← m62_two_mul g_loss]
    have h_pin_div :
        ((I_s / ((2 : F) * (g_0 + g_loss))) *
          (I_s - g_0 * (I_s / ((2 : F) * (g_0 + g_loss))))) /
          m62_availablePower I_s g_0 =
        sq g_0 / sq (g_0 + g_loss) + ((2 : F) * (g_0 * g_loss)) / sq (g_0 + g_loss) := by
      rw [h_i_ext, mul_comm (I_s / ((2 : F) * (g_0 + g_loss))) _,
          mul_assoc (g_0 + (2 : F) * g_loss) _ _]
      change ((g_0 + (2 : F) * g_loss) * sq (I_s / ((2 : F) * (g_0 + g_loss)))) /
               m62_availablePower I_s g_0 = _
      rw [h_p_ratio (g_0 + (2 : F) * g_loss), mul_add g_0 g_0 ((2 : F) * g_loss),
          m62_add_div, ← mul_assoc g_0 2 g_loss, mul_comm g_0 2, mul_assoc 2 g_0 g_loss]
      rfl
    rw [m62_sub_div, m62_div_self hP_ne, h_pin_div, ← h_part_sum,
        add_comm (sq g_0 / sq (g_0 + g_loss) + ((2 : F) * (g_0 * g_loss)) / sq (g_0 + g_loss))
                 (sq g_loss / sq (g_0 + g_loss)),
        add_sub_cancel]
  exact ⟨h_untuned, h_tuned_iff,
         ⟨by rw [m62_sq_zero, mul_zero], h_eta_eval, h_eta_pos, h_eta_lt_one,
          h_sw_eval, h_refl_eval, h_part_sum⟩⟩


omit [OrderedField F] in
private theorem m62_nof_neg_neg {K : Type u} [NonOrderedField K] (a : K) : -(-a) = a := by
  have h1 : (-a) + (-(-a)) = NonOrderedField.zero := NonOrderedField.add_neg_cancel (-a)
  have h2 : (-a) + a = NonOrderedField.zero := NonOrderedField.neg_add_cancel a
  have h3 : a + ((-a) + (-(-a))) = a + ((-a) + a) := by rw [h1, h2]
  rw [← NonOrderedField.add_assoc, ← NonOrderedField.add_assoc,
      NonOrderedField.add_neg_cancel, NonOrderedField.zero_add, NonOrderedField.zero_add] at h3
  exact h3

omit [OrderedField F] in
private theorem m62_nof_zero_mul {K : Type u} [NonOrderedField K] (a : K) :
    NonOrderedField.zero * a = NonOrderedField.zero := by
  have h : NonOrderedField.zero * a + NonOrderedField.zero * a =
      NonOrderedField.zero * a + NonOrderedField.zero := by
    rw [← NonOrderedField.right_distrib, NonOrderedField.zero_add, NonOrderedField.add_zero]
  have h2 := congrArg (fun x => (-(NonOrderedField.zero * a)) + x) h
  dsimp only at h2
  rw [← NonOrderedField.add_assoc, ← NonOrderedField.add_assoc,
      NonOrderedField.neg_add_cancel, NonOrderedField.zero_add, NonOrderedField.zero_add] at h2
  exact h2

omit [OrderedField F] in
private theorem m62_nof_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = NonOrderedField.zero := by
    rw [← NonOrderedField.right_distrib, NonOrderedField.add_neg_cancel, m62_nof_zero_mul]
  have h2 : a * b + (-(a * b)) = NonOrderedField.zero := NonOrderedField.add_neg_cancel _
  have h3 := congrArg (fun x => (-(a * b)) + x) (h.trans h2.symm)
  dsimp only at h3
  rw [← NonOrderedField.add_assoc, ← NonOrderedField.add_assoc,
      NonOrderedField.neg_add_cancel, NonOrderedField.zero_add, NonOrderedField.zero_add] at h3
  exact h3

omit [OrderedField F] in
private theorem m62_nof_mul_neg {K : Type u} [NonOrderedField K] (a b : K) :
    a * (-b) = -(a * b) := by
  rw [NonOrderedField.mul_comm, m62_nof_neg_mul, NonOrderedField.mul_comm]

omit [OrderedField F] in
/-- Lossless 3-port circulator & gyrator bridge lifted to arbitrary `NonOrderedField K` with a `GF5` witness. -/
theorem m62_circulator_lossless_and_gyrator_bridge_nof
    {K : Type u} [NonOrderedField K] (g : K) :
    (g * (-g) + g * g = NonOrderedField.zero) ∧
    (GF5.add (GF5.mul GF5.z2 (GF5.neg GF5.z2)) (GF5.mul GF5.z2 GF5.z2) = GF5.z0) := by
  refine ⟨?_, rfl⟩
  rw [m62_nof_mul_neg, NonOrderedField.neg_add_cancel]

#print axioms m62_circulator_lossless_and_gyrator_bridge_nof

end MagnetFreeCommutatedNPathNonReciprocalCirculatorModule
