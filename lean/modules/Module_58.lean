/-! ## Module 58: Invented Magnet-Free Reciprocal Full-Duplex (`STAR`) Skewed Electrical-Balance Hybrid Duplexer (`EBD`) & Universal `η_TX + η_RX = 1` Pareto Frontier (`Init`-Only, Zero `Classical.choice`) -/

section TimeReversalFreeReciprocalFullDuplexHybridDuplexerModule

variable {F : Type u} [OrderedField F]

private theorem m58_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

/-- **Theorem 58.1 (Magnet-Free Skewed-Tap Hybrid Autotransformer Exact Lossless Tellegen Identity)** -/
theorem invented_skewed_ebd_core_lossless_power_identity
    {m n_rx v_tx v_core i_ant i_bal i_rx : F}
    (h_mmf : i_ant = m * i_bal + n_rx * i_rx) :
    let v_ant := v_tx - v_core
    let v_bal := v_tx + m * v_core
    let v_rx := n_rx * v_core
    let i_tx := i_ant + i_bal
    v_tx * i_tx = (v_ant * i_ant + v_bal * i_bal) + v_rx * i_rx := by
  dsimp only
  rw [mul_add v_tx i_ant i_bal, sub_mul v_tx v_core i_ant, add_mul v_tx (m * v_core) i_bal]
  have h1 : (m * v_core) * i_bal = v_core * (m * i_bal) := by
    rw [mul_comm m v_core, mul_assoc v_core m i_bal]
  have h2 : (n_rx * v_core) * i_rx = v_core * (n_rx * i_rx) := by
    rw [mul_comm n_rx v_core, mul_assoc v_core n_rx i_rx]
  rw [h1, h2,
      sub_eq_add_neg (v_tx * i_ant) (v_core * i_ant),
      add_add_add_comm (v_tx * i_ant) (-(v_core * i_ant)) (v_tx * i_bal) (v_core * (m * i_bal)),
      add_assoc (v_tx * i_ant + v_tx * i_bal) _ (v_core * (n_rx * i_rx)),
      add_assoc (-(v_core * i_ant)) (v_core * (m * i_bal)) (v_core * (n_rx * i_rx)),
      ← mul_add v_core (m * i_bal) (n_rx * i_rx),
      ← h_mmf, neg_add_cancel, add_zero]

/-- **Theorem 58.2 (Exact TX-to-RX Self-Interference Cancellation Equivalence & Antenna VSWR
    Mismatch Leakage Formula)** -/
theorem invented_skewed_ebd_exact_tx_rx_isolation_iff
    {m n_rx R_ant R_bal R_rx v_tx v_core : F}
    (hR_ant : (0 : F) < R_ant) (hR_bal : (0 : F) < R_bal) (hR_rx : (0 : F) < R_rx)
    (hn_rx : n_rx ≠ 0) (hv_tx : v_tx ≠ 0)
    (h_mmf_closed :
      (v_tx - v_core) / R_ant =
        m * ((v_tx + m * v_core) / R_bal) + n_rx * ((n_rx * v_core) / R_rx)) :
    let D_ebd := ((1 : F) / R_ant + sq m / R_bal) + sq n_rx / R_rx
    (0 : F) < D_ebd ∧
    D_ebd * v_core = ((R_bal - m * R_ant) / (R_ant * R_bal)) * v_tx ∧
    (n_rx * v_core = 0 ↔ R_bal = m * R_ant) := by
  have hRa_ne : R_ant ≠ 0 := ne_of_gt hR_ant
  have hRb_ne : R_bal ≠ 0 := ne_of_gt hR_bal
  have hRab_ne : R_ant * R_bal ≠ 0 := mul_ne_zero hRa_ne hRb_ne
  have hD_pos : (0 : F) < ((1 : F) / R_ant + sq m / R_bal) + sq n_rx / R_rx := by
    have h1 : (0 : F) < (1 : F) / R_ant := div_pos OrderedField.zero_lt_one hR_ant
    have h2 : (0 : F) ≤ sq m / R_bal := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (sq_nonneg m) (le_of_lt (inv_pos hR_bal))
    have h3 : (0 : F) < sq n_rx / R_rx := div_pos (sq_pos_of_ne_zero hn_rx) hR_rx
    exact add_pos (add_pos_of_pos_of_nonneg h1 h2) h3
  have h_eq :
      (((1 : F) / R_ant + sq m / R_bal) + sq n_rx / R_rx) * v_core =
      ((R_bal - m * R_ant) / (R_ant * R_bal)) * v_tx := by
    have hL : (v_tx - v_core) / R_ant = v_tx / R_ant - ((1 : F) / R_ant) * v_core := by
      rw [div_eq_mul_inv (v_tx - v_core) R_ant, sub_mul, ← div_eq_mul_inv v_tx R_ant]
      have hc : v_core * inv R_ant = ((1 : F) / R_ant) * v_core := by
        rw [div_eq_mul_inv (1 : F) R_ant, one_mul, mul_comm]
      rw [hc]
    have hR1 : m * ((v_tx + m * v_core) / R_bal) =
        (m / R_bal) * v_tx + (sq m / R_bal) * v_core := by
      rw [div_eq_mul_inv (v_tx + m * v_core) R_bal]
      calc m * ((v_tx + m * v_core) * inv R_bal)
        _ = (m * (v_tx + m * v_core)) * inv R_bal := (mul_assoc m _ (inv R_bal)).symm
        _ = (m * v_tx + m * (m * v_core)) * inv R_bal := by rw [mul_add m v_tx (m * v_core)]
        _ = (m * v_tx) * inv R_bal + ((m * m) * v_core) * inv R_bal := by
            rw [← mul_assoc m m v_core, add_mul]
        _ = (m / R_bal) * v_tx + (sq m / R_bal) * v_core := by
            unfold sq
            rw [mul_comm m v_tx, mul_assoc v_tx m (inv R_bal), ← div_eq_mul_inv m R_bal,
                mul_comm v_tx (m / R_bal),
                mul_comm (m * m) v_core, mul_assoc v_core (m * m) (inv R_bal),
                ← div_eq_mul_inv (m * m) R_bal, mul_comm v_core _]
    have hR2 : n_rx * ((n_rx * v_core) / R_rx) = (sq n_rx / R_rx) * v_core := by
      unfold sq
      rw [div_eq_mul_inv (n_rx * v_core) R_rx, ← mul_assoc n_rx (n_rx * v_core) (inv R_rx),
          ← mul_assoc n_rx n_rx v_core,
          mul_comm (n_rx * n_rx) v_core, mul_assoc v_core (n_rx * n_rx) (inv R_rx),
          ← div_eq_mul_inv (n_rx * n_rx) R_rx, mul_comm v_core _]
    rw [hL, hR1, hR2] at h_mmf_closed
    have h_shift :
        (((1 : F) / R_ant + sq m / R_bal) + sq n_rx / R_rx) * v_core =
        v_tx / R_ant - (m / R_bal) * v_tx := by
      rw [add_mul, add_mul]
      have h1 := congrArg (fun z => z + ((1 : F) / R_ant) * v_core) h_mmf_closed
      dsimp only at h1
      rw [sub_add_cancel] at h1
      have h_re :
          (((m / R_bal) * v_tx + (sq m / R_bal) * v_core) + (sq n_rx / R_rx) * v_core) +
            ((1 : F) / R_ant) * v_core =
          (m / R_bal) * v_tx +
            ((((1 : F) / R_ant) * v_core + (sq m / R_bal) * v_core) + (sq n_rx / R_rx) * v_core) := by
        rw [add_assoc ((m / R_bal) * v_tx) ((sq m / R_bal) * v_core) ((sq n_rx / R_rx) * v_core),
            add_assoc ((m / R_bal) * v_tx) _ (((1 : F) / R_ant) * v_core),
            add_comm (((sq m / R_bal) * v_core) + (sq n_rx / R_rx) * v_core) (((1 : F) / R_ant) * v_core),
            ← add_assoc (((1 : F) / R_ant) * v_core) ((sq m / R_bal) * v_core) ((sq n_rx / R_rx) * v_core)]
      rw [h_re] at h1
      have h2 := congrArg (fun z => z - (m / R_bal) * v_tx) h1
      dsimp only at h2
      rw [add_comm ((m / R_bal) * v_tx) _, add_sub_cancel] at h2
      exact h2.symm
    rw [h_shift]
    have h_vt : v_tx / R_ant - (m / R_bal) * v_tx = ((1 : F) / R_ant - m / R_bal) * v_tx := by
      rw [sub_mul, div_eq_mul_inv (1 : F) R_ant, one_mul, mul_comm (inv R_ant) v_tx,
          ← div_eq_mul_inv v_tx R_ant]
    rw [h_vt]
    apply congrArg (fun z => z * v_tx)
    apply eq_of_mul_right_cancel hRab_ne
    rw [div_mul_cancel _ hRab_ne, sub_mul,
        ← mul_assoc ((1 : F) / R_ant) R_ant R_bal, div_mul_cancel _ hRa_ne, one_mul,
        mul_comm R_ant R_bal, ← mul_assoc (m / R_bal) R_bal R_ant, div_mul_cancel _ hRb_ne]
  refine ⟨hD_pos, h_eq, ?_⟩
  have hD_ne : (((1 : F) / R_ant + sq m / R_bal) + sq n_rx / R_rx) ≠ 0 := ne_of_gt hD_pos
  constructor
  · intro h_vrx0
    have h_vc0 : v_core = 0 := by
      calc v_core
        _ = (inv n_rx * n_rx) * v_core := by rw [inv_mul_cancel hn_rx, one_mul]
        _ = inv n_rx * (n_rx * v_core) := mul_assoc _ _ _
        _ = 0 := by rw [h_vrx0, mul_zero]
    rw [h_vc0, mul_zero] at h_eq
    have h_frac0 : (R_bal - m * R_ant) / (R_ant * R_bal) = 0 := by
      calc (R_bal - m * R_ant) / (R_ant * R_bal)
        _ = (((R_bal - m * R_ant) / (R_ant * R_bal)) * v_tx) * inv v_tx := by
            rw [mul_assoc, mul_inv_cancel hv_tx, mul_one]
        _ = 0 * inv v_tx := by rw [← h_eq]
        _ = 0 := zero_mul _
    have h_diff0 : R_bal - m * R_ant = 0 := by
      calc R_bal - m * R_ant
        _ = ((R_bal - m * R_ant) / (R_ant * R_bal)) * (R_ant * R_bal) :=
            (div_mul_cancel _ hRab_ne).symm
        _ = 0 * (R_ant * R_bal) := by rw [h_frac0]
        _ = 0 := zero_mul _
    exact sub_eq_zero_iff.mp h_diff0
  · intro h_bal
    have h_rhs0 : ((R_bal - m * R_ant) / (R_ant * R_bal)) * v_tx = 0 := by
      rw [h_bal, sub_self, div_eq_mul_inv, zero_mul, zero_mul]
    rw [h_rhs0] at h_eq
    have h_vc0 : v_core = 0 := by
      calc v_core
        _ = (inv (((1 : F) / R_ant + sq m / R_bal) + sq n_rx / R_rx) *
              (((1 : F) / R_ant + sq m / R_bal) + sq n_rx / R_rx)) * v_core := by
            rw [inv_mul_cancel hD_ne, one_mul]
        _ = inv (((1 : F) / R_ant + sq m / R_bal) + sq n_rx / R_rx) *
              ((((1 : F) / R_ant + sq m / R_bal) + sq n_rx / R_rx) * v_core) :=
            mul_assoc _ _ _
        _ = 0 := by rw [h_eq, mul_zero]
    rw [h_vc0, mul_zero]

/-- **Theorem 58.3 (Simultaneous 4-Port Full-Duplex `STAR` Solution, Complete `V_tx` Cancellation
    During Active Receive, & The Universal Reciprocal Pareto Law `η_TX + η_RX = 1`)** -/
theorem invented_skewed_ebd_full_duplex_star_and_universal_pareto_law
    {m n_rx R_ant V_tx V_echo : F}
    (hm : (0 : F) < m) (hR_ant : (0 : F) < R_ant) (hn_rx : n_rx ≠ 0) :
    let m1 := m + 1
    let R_bal := m * R_ant
    let R_tx := (m / m1) * R_ant
    let R_rx := (sq n_rx * R_ant) / m1
    let v_tx := (V_tx + (m / m1) * V_echo) / 2
    let v_core := -(V_echo / (2 * m1))
    let v_ant := v_tx - v_core
    let v_bal := v_tx + m * v_core
    let v_rx := n_rx * v_core
    let i_ant := (v_ant - V_echo) / R_ant
    let i_bal := v_bal / R_bal
    let i_rx := v_rx / R_rx
    let i_tx := i_ant + i_bal
    let eta_TX := m / m1
    let eta_RX := (1 : F) / m1
    v_tx = V_tx - R_tx * i_tx ∧
    i_ant = m * i_bal + n_rx * i_rx ∧
    v_rx = -((n_rx * V_echo) / (2 * m1)) ∧
    (0 : F) < eta_TX ∧ (0 : F) < eta_RX ∧ eta_TX + eta_RX = 1 ∧
    (V_echo ≠ 0 → (v_rx * i_rx) / (sq V_echo / (4 * R_ant)) = eta_RX) := by
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hm1_pos : (0 : F) < m + 1 := add_pos hm OrderedField.zero_lt_one
  have hm1_ne : m + 1 ≠ 0 := ne_of_gt hm1_pos
  have hRa_ne : R_ant ≠ 0 := ne_of_gt hR_ant
  have hRb_ne : m * R_ant ≠ 0 := mul_ne_zero hm_ne hRa_ne
  have h2m1_ne : (2 : F) * (m + 1) ≠ 0 := mul_ne_zero two_ne_zero hm1_ne
  have h_nrx_sq_ne : sq n_rx ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hn_rx)
  have hRrx_ne : (sq n_rx * R_ant) / (m + 1) ≠ 0 :=
    ne_of_gt (div_pos (OrderedField.mul_pos (sq_pos_of_ne_zero hn_rx) hR_ant) hm1_pos)
  dsimp only
  have h_itx_simp : ∀ vt vc : F,
      ((vt - vc) - V_echo) / R_ant + (vt + m * vc) / (m * R_ant) =
      (((m + 1) / (m * R_ant)) * vt) - V_echo / R_ant := by
    intro vt vc
    apply eq_of_mul_right_cancel hRb_ne
    rw [add_mul, sub_mul, div_mul_cancel _ hRb_ne,
        mul_assoc ((m + 1) / (m * R_ant)) vt (m * R_ant),
        mul_comm vt (m * R_ant),
        ← mul_assoc ((m + 1) / (m * R_ant)) (m * R_ant) vt,
        div_mul_cancel _ hRb_ne,
        mul_comm m R_ant,
        ← mul_assoc (((vt - vc) - V_echo) / R_ant) R_ant m,
        div_mul_cancel _ hRa_ne,
        ← mul_assoc (V_echo / R_ant) R_ant m,
        div_mul_cancel _ hRa_ne]
    rw [sub_mul (vt - vc) V_echo m, sub_mul vt vc m,
        add_mul m 1 vt, one_mul, mul_comm m vt, mul_comm vc m,
        sub_eq_add_neg (vt * m - m * vc) (V_echo * m),
        sub_eq_add_neg (vt * m) (m * vc),
        add_assoc (vt * m + -(m * vc)) (-(V_echo * m)) (vt + m * vc),
        add_comm (-(V_echo * m)) (vt + m * vc),
        ← add_assoc (vt * m + -(m * vc)) (vt + m * vc) (-(V_echo * m)),
        add_add_add_comm (vt * m) (-(m * vc)) vt (m * vc),
        neg_add_cancel, add_zero, ← sub_eq_add_neg]
  have h_pa_eq :
      (V_tx + (m / (m + 1)) * V_echo) / 2 =
      V_tx - ((m / (m + 1)) * R_ant) *
        (((((V_tx + (m / (m + 1)) * V_echo) / 2 - -(V_echo / (2 * (m + 1)))) - V_echo) / R_ant) +
          (((V_tx + (m / (m + 1)) * V_echo) / 2 + m * -(V_echo / (2 * (m + 1)))) / (m * R_ant))) := by
    rw [h_itx_simp]
    have h_rtx_prod :
        ((m / (m + 1)) * R_ant) *
          ((((m + 1) / (m * R_ant)) * ((V_tx + (m / (m + 1)) * V_echo) / 2)) - V_echo / R_ant) =
        ((V_tx + (m / (m + 1)) * V_echo) / 2) - (m / (m + 1)) * V_echo := by
      rw [mul_sub]
      have hp1 :
          ((m / (m + 1)) * R_ant) * (((m + 1) / (m * R_ant)) * ((V_tx + (m / (m + 1)) * V_echo) / 2)) =
          (V_tx + (m / (m + 1)) * V_echo) / 2 := by
        have h_inv_pair : ((m / (m + 1)) * R_ant) * ((m + 1) / (m * R_ant)) = 1 := by
          apply eq_of_mul_right_cancel hRb_ne
          rw [one_mul, mul_assoc _ ((m + 1) / (m * R_ant)) (m * R_ant),
              div_mul_cancel _ hRb_ne,
              mul_comm (m / (m + 1)) R_ant, mul_assoc R_ant (m / (m + 1)) (m + 1),
              div_mul_cancel _ hm1_ne, mul_comm R_ant m]
        rw [← mul_assoc ((m / (m + 1)) * R_ant) ((m + 1) / (m * R_ant)) _,
            h_inv_pair, one_mul]
      have hp2 : ((m / (m + 1)) * R_ant) * (V_echo / R_ant) = (m / (m + 1)) * V_echo := by
        rw [mul_assoc (m / (m + 1)) R_ant (V_echo / R_ant),
            mul_div_cancel_left _ hRa_ne]
      rw [hp1, hp2]
    rw [h_rtx_prod]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, sub_mul, sub_mul,
        div_mul_cancel _ two_ne_zero,
        mul_comm V_tx 2, m58_two_mul V_tx,
        mul_comm ((m / (m + 1)) * V_echo) 2, m58_two_mul ((m / (m + 1)) * V_echo)]
    have h_alg : ∀ A X : F, A + X = (A + A) - ((A + X) - (X + X)) := by
      intro A X
      rw [sub_eq_add_neg (A + X) (X + X), neg_add,
          add_assoc A X (-X + -X),
          ← add_assoc X (-X) (-X), add_neg_cancel, zero_add,
          sub_eq_add_neg (A + A) (A + -X), neg_add, neg_neg,
          ← add_assoc (A + A) (-A) X,
          add_assoc A A (-A), add_neg_cancel, add_zero]
    exact h_alg V_tx ((m / (m + 1)) * V_echo)
  have h_mmf_eq :
      ((((V_tx + (m / (m + 1)) * V_echo) / 2 - -(V_echo / (2 * (m + 1)))) - V_echo) / R_ant) =
      m * (((V_tx + (m / (m + 1)) * V_echo) / 2 + m * -(V_echo / (2 * (m + 1)))) / (m * R_ant)) +
        n_rx * ((n_rx * -(V_echo / (2 * (m + 1)))) / ((sq n_rx * R_ant) / (m + 1))) := by
    apply eq_of_mul_right_cancel hRa_ne
    rw [div_mul_cancel _ hRa_ne, add_mul]
    have ht1 :
        (m * (((V_tx + (m / (m + 1)) * V_echo) / 2 + m * -(V_echo / (2 * (m + 1)))) / (m * R_ant))) * R_ant =
        (V_tx + (m / (m + 1)) * V_echo) / 2 + m * -(V_echo / (2 * (m + 1))) := by
      calc (m * (((V_tx + (m / (m + 1)) * V_echo) / 2 + m * -(V_echo / (2 * (m + 1)))) / (m * R_ant))) * R_ant
        _ = (((V_tx + (m / (m + 1)) * V_echo) / 2 + m * -(V_echo / (2 * (m + 1)))) / (m * R_ant)) * (m * R_ant) := by
            rw [mul_comm m _, mul_assoc _ m R_ant]
        _ = (V_tx + (m / (m + 1)) * V_echo) / 2 + m * -(V_echo / (2 * (m + 1))) :=
            div_mul_cancel _ hRb_ne
    have ht2 :
        (n_rx * ((n_rx * -(V_echo / (2 * (m + 1)))) / ((sq n_rx * R_ant) / (m + 1)))) * R_ant =
        (m + 1) * -(V_echo / (2 * (m + 1))) := by
      apply eq_of_mul_right_cancel h_nrx_sq_ne
      unfold sq at *
      have h_r : (n_rx * R_ant) * (n_rx * n_rx) = ((n_rx * n_rx) * R_ant) * n_rx := by
        calc (n_rx * R_ant) * (n_rx * n_rx)
          _ = (n_rx * n_rx) * (R_ant * n_rx) := by
              rw [mul_comm (n_rx * R_ant) (n_rx * n_rx), mul_comm n_rx R_ant]
          _ = ((n_rx * n_rx) * R_ant) * n_rx := (mul_assoc (n_rx * n_rx) R_ant n_rx).symm
      have h_num :
          ((n_rx * ((n_rx * -(V_echo / (2 * (m + 1)))) / (((n_rx * n_rx) * R_ant) / (m + 1)))) * R_ant) *
            (n_rx * n_rx) =
          ((((n_rx * -(V_echo / (2 * (m + 1)))) / (((n_rx * n_rx) * R_ant) / (m + 1))) *
            (((n_rx * n_rx) * R_ant) / (m + 1))) * (m + 1)) * n_rx := by
        calc ((n_rx * ((n_rx * -(V_echo / (2 * (m + 1)))) / (((n_rx * n_rx) * R_ant) / (m + 1)))) * R_ant) *
               (n_rx * n_rx)
          _ = (((n_rx * -(V_echo / (2 * (m + 1)))) / (((n_rx * n_rx) * R_ant) / (m + 1))) *
                ((n_rx * R_ant) * (n_rx * n_rx))) := by
              rw [mul_comm n_rx _, mul_assoc _ n_rx R_ant, mul_assoc _ (n_rx * R_ant) (n_rx * n_rx)]
          _ = (((n_rx * -(V_echo / (2 * (m + 1)))) / (((n_rx * n_rx) * R_ant) / (m + 1))) *
                ((n_rx * n_rx) * R_ant)) * n_rx := by
              rw [h_r, ← mul_assoc _ ((n_rx * n_rx) * R_ant) n_rx]
          _ = ((((n_rx * -(V_echo / (2 * (m + 1)))) / (((n_rx * n_rx) * R_ant) / (m + 1))) *
                (((n_rx * n_rx) * R_ant) / (m + 1))) * (m + 1)) * n_rx := by
              have h_divm : ((n_rx * n_rx) * R_ant) = (((n_rx * n_rx) * R_ant) / (m + 1)) * (m + 1) :=
                (div_mul_cancel _ hm1_ne).symm
              conv => lhs; arg 1; arg 2; rw [h_divm]
              rw [← mul_assoc _ (((n_rx * n_rx) * R_ant) / (m + 1)) (m + 1)]
      rw [h_num, div_mul_cancel _ hRrx_ne]
      calc ((n_rx * -(V_echo / (2 * (m + 1)))) * (m + 1)) * n_rx
        _ = ((m + 1) * -(V_echo / (2 * (m + 1)))) * (n_rx * n_rx) := by
            rw [mul_comm n_rx _, mul_assoc _ n_rx (m + 1),
                mul_comm n_rx (m + 1), ← mul_assoc _ (m + 1) n_rx,
                mul_assoc _ n_rx n_rx,
                mul_comm (-(V_echo / (2 * (m + 1)))) (m + 1)]
    rw [ht1, ht2, add_assoc ((V_tx + (m / (m + 1)) * V_echo) / 2) _ _,
        ← add_mul m (m + 1) (-(V_echo / (2 * (m + 1))))]
    rw [sub_eq_add_neg _ (-(V_echo / (2 * (m + 1)))), neg_neg, sub_eq_add_neg _ V_echo,
        add_assoc ((V_tx + (m / (m + 1)) * V_echo) / 2) _ (-V_echo)]
    apply congrArg (fun z => (V_tx + (m / (m + 1)) * V_echo) / 2 + z)
    apply eq_of_mul_right_cancel h2m1_ne
    rw [add_mul, div_mul_cancel _ h2m1_ne, mul_neg,
        neg_mul ((m + (m + 1)) * (V_echo / (2 * (m + 1)))) (2 * (m + 1)),
        mul_assoc (m + (m + 1)) (V_echo / (2 * (m + 1))) (2 * (m + 1)),
        div_mul_cancel _ h2m1_ne,
        neg_mul V_echo (2 * (m + 1))]
    have h_2m1_split : V_echo * (2 * (m + 1)) = V_echo + (m + (m + 1)) * V_echo := by
      rw [m58_two_mul (m + 1), mul_comm V_echo _,
          ← add_assoc (m + 1) m 1, add_comm (m + 1) m,
          add_mul (m + (m + 1)) 1 V_echo, one_mul, add_comm]
    rw [h_2m1_split, neg_add, ← add_assoc V_echo (-V_echo) _, add_neg_cancel, zero_add]
  have h_vrx_clean :
      n_rx * -(V_echo / (2 * (m + 1))) = -((n_rx * V_echo) / (2 * (m + 1))) := by
    rw [mul_neg]
    apply congrArg (fun z => -z)
    apply eq_of_mul_right_cancel h2m1_ne
    rw [div_mul_cancel _ h2m1_ne, mul_assoc n_rx _ (2 * (m + 1)),
        div_mul_cancel _ h2m1_ne]
  have h_pareto : m / (m + 1) + (1 : F) / (m + 1) = 1 := by
    apply eq_of_mul_right_cancel hm1_ne
    rw [add_mul, one_mul, div_mul_cancel _ hm1_ne, div_mul_cancel _ hm1_ne]
  have h_rx_eff :
      V_echo ≠ 0 →
      ((n_rx * -(V_echo / (2 * (m + 1)))) *
        ((n_rx * -(V_echo / (2 * (m + 1)))) / ((sq n_rx * R_ant) / (m + 1)))) /
        (sq V_echo / (4 * R_ant)) = (1 : F) / (m + 1) := by
    intro hVe_ne
    have h4R_pos : (0 : F) < (4 : F) * R_ant := OrderedField.mul_pos four_pos hR_ant
    have h4R_ne : (4 : F) * R_ant ≠ 0 := ne_of_gt h4R_pos
    have h_pavail_ne : sq V_echo / (4 * R_ant) ≠ 0 :=
      ne_of_gt (div_pos (sq_pos_of_ne_zero hVe_ne) h4R_pos)
    apply eq_of_mul_right_cancel h_pavail_ne
    rw [div_mul_cancel _ h_pavail_ne]
    apply eq_of_mul_right_cancel hRrx_ne
    have h_lhs_clean :
        ((n_rx * -(V_echo / (2 * (m + 1)))) *
          ((n_rx * -(V_echo / (2 * (m + 1)))) / ((sq n_rx * R_ant) / (m + 1)))) *
          ((sq n_rx * R_ant) / (m + 1)) =
        sq n_rx * sq (V_echo / (2 * (m + 1))) := by
      rw [mul_assoc (n_rx * -(V_echo / (2 * (m + 1)))) _ _,
          div_mul_cancel _ hRrx_ne]
      unfold sq
      rw [mul_neg, neg_mul_neg]
      exact mul_mul_mul_comm n_rx (V_echo / (2 * (m + 1))) n_rx (V_echo / (2 * (m + 1)))
    rw [h_lhs_clean]
    apply eq_of_mul_right_cancel h2m1_ne
    apply eq_of_mul_right_cancel h2m1_ne
    have h_L2 :
        ((sq n_rx * sq (V_echo / (2 * (m + 1)))) * (2 * (m + 1))) * (2 * (m + 1)) =
        sq n_rx * sq V_echo := by
      unfold sq
      rw [mul_assoc (n_rx * n_rx) _ (2 * (m + 1)),
          mul_assoc (n_rx * n_rx) _ (2 * (m + 1)),
          mul_assoc ((V_echo / (2 * (m + 1))) * (V_echo / (2 * (m + 1)))) (2 * (m + 1)) (2 * (m + 1)),
          mul_mul_mul_comm (V_echo / (2 * (m + 1))) (V_echo / (2 * (m + 1))) (2 * (m + 1)) (2 * (m + 1)),
          div_mul_cancel _ h2m1_ne]
    rw [h_L2]
    have h_22_4 : (2 : F) * 2 = 4 := by
      rw [m58_two_mul 2]; rfl
    have h_R_step1 :
        ((((1 : F) / (m + 1)) * (sq V_echo / (4 * R_ant))) * ((sq n_rx * R_ant) / (m + 1))) *
          (2 * (m + 1)) =
        (((1 : F) / (m + 1)) * (sq V_echo / (4 * R_ant))) * (2 * (sq n_rx * R_ant)) := by
      rw [mul_assoc _ ((sq n_rx * R_ant) / (m + 1)) (2 * (m + 1)),
          mul_comm (2 : F) (m + 1),
          ← mul_assoc ((sq n_rx * R_ant) / (m + 1)) (m + 1) 2,
          div_mul_cancel _ hm1_ne, mul_comm (sq n_rx * R_ant) 2]
    rw [h_R_step1]
    have h_R_step2 : (2 * (sq n_rx * R_ant)) * (2 * (m + 1)) =
        (m + 1) * ((4 * R_ant) * sq n_rx) := by
      calc (2 * (sq n_rx * R_ant)) * (2 * (m + 1))
        _ = ((2 : F) * 2) * ((sq n_rx * R_ant) * (m + 1)) :=
            mul_mul_mul_comm 2 (sq n_rx * R_ant) 2 (m + 1)
        _ = 4 * ((m + 1) * (R_ant * sq n_rx)) := by
            rw [h_22_4, mul_comm (sq n_rx * R_ant) (m + 1), mul_comm (sq n_rx) R_ant]
        _ = (m + 1) * ((4 * R_ant) * sq n_rx) := by
            rw [← mul_assoc 4 (m + 1) (R_ant * sq n_rx),
                mul_comm (4 : F) (m + 1),
                mul_assoc (m + 1) 4 (R_ant * sq n_rx),
                ← mul_assoc 4 R_ant (sq n_rx)]
    apply Eq.symm
    calc ((((1 : F) / (m + 1)) * (sq V_echo / (4 * R_ant))) * (2 * (sq n_rx * R_ant))) *
           (2 * (m + 1))
      _ = (((1 : F) / (m + 1)) * (sq V_echo / (4 * R_ant))) * ((m + 1) * ((4 * R_ant) * sq n_rx)) := by
          rw [mul_assoc _ (2 * (sq n_rx * R_ant)) (2 * (m + 1)), h_R_step2]
      _ = (((1 : F) / (m + 1)) * (m + 1)) * ((sq V_echo / (4 * R_ant)) * ((4 * R_ant) * sq n_rx)) :=
          mul_mul_mul_comm _ _ (m + 1) ((4 * R_ant) * sq n_rx)
      _ = sq n_rx * sq V_echo := by
          rw [div_mul_cancel _ hm1_ne, one_mul,
              ← mul_assoc (sq V_echo / (4 * R_ant)) (4 * R_ant) (sq n_rx),
              div_mul_cancel _ h4R_ne, mul_comm (sq V_echo) (sq n_rx)]
  exact ⟨h_pa_eq, h_mmf_eq, h_vrx_clean,
    div_pos hm hm1_pos, div_pos OrderedField.zero_lt_one hm1_pos, h_pareto, h_rx_eff⟩

/-- **Theorem 58.4 (Exact Antenna Port RX Impedance Match & Zero Reflection)** -/
theorem invented_skewed_ebd_rx_antenna_exact_impedance_match
    {m R_ant V_echo : F}
    (hm : (0 : F) < m) (hR_ant : (0 : F) < R_ant) (hVe : V_echo ≠ 0) :
    let m1 := m + 1
    let v_tx := ((0 : F) + (m / m1) * V_echo) / 2
    let v_core := -(V_echo / (2 * m1))
    let v_ant := v_tx - v_core
    let i_ant := (v_ant - V_echo) / R_ant
    v_ant = V_echo / 2 ∧
    -i_ant = V_echo / (2 * R_ant) ∧
    v_ant / (-i_ant) = R_ant := by
  have hm1_pos : (0 : F) < m + 1 := add_pos hm OrderedField.zero_lt_one
  have hm1_ne : m + 1 ≠ 0 := ne_of_gt hm1_pos
  have h2m1_ne : (2 : F) * (m + 1) ≠ 0 := mul_ne_zero two_ne_zero hm1_ne
  have hRa_ne : R_ant ≠ 0 := ne_of_gt hR_ant
  have h2Ra_ne : (2 : F) * R_ant ≠ 0 := mul_ne_zero two_ne_zero hRa_ne
  dsimp only
  have h_vant : ((0 : F) + (m / (m + 1)) * V_echo) / 2 - -(V_echo / (2 * (m + 1))) = V_echo / 2 := by
    rw [zero_add, sub_eq_add_neg _ (-(V_echo / (2 * (m + 1)))), neg_neg]
    apply eq_of_mul_right_cancel h2m1_ne
    rw [add_mul, div_mul_cancel _ h2m1_ne]
    have ht1 : (((m / (m + 1)) * V_echo) / 2) * (2 * (m + 1)) = m * V_echo := by
      rw [← mul_assoc _ 2 (m + 1), div_mul_cancel _ two_ne_zero,
          mul_comm ((m / (m + 1)) * V_echo) (m + 1),
          ← mul_assoc (m + 1) (m / (m + 1)) V_echo,
          mul_div_cancel_left _ hm1_ne]
    have ht2 : (V_echo / 2) * (2 * (m + 1)) = m * V_echo + V_echo := by
      rw [← mul_assoc (V_echo / 2) 2 (m + 1), div_mul_cancel _ two_ne_zero,
          mul_comm V_echo (m + 1), add_mul m 1 V_echo, one_mul]
    rw [ht1, ht2]
  have h_iant : -(((V_echo / 2) - V_echo) / R_ant) = V_echo / (2 * R_ant) := by
    have h_half_sub : (V_echo / 2) - V_echo = -(V_echo / 2) := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [sub_mul, neg_mul, div_mul_cancel _ two_ne_zero,
          mul_comm V_echo 2, m58_two_mul V_echo,
          sub_eq_add_neg V_echo (V_echo + V_echo), neg_add,
          ← add_assoc V_echo (-V_echo) (-V_echo), add_neg_cancel, zero_add]
    rw [h_half_sub, div_eq_mul_inv (-(V_echo / 2)) R_ant, neg_mul, neg_neg]
    apply eq_of_mul_right_cancel h2Ra_ne
    rw [div_mul_cancel _ h2Ra_ne,
        mul_assoc (V_echo / 2) (inv R_ant) (2 * R_ant),
        mul_comm (2 : F) R_ant,
        ← mul_assoc (inv R_ant) R_ant 2,
        inv_mul_cancel hRa_ne, one_mul,
        div_mul_cancel _ two_ne_zero]
  refine ⟨h_vant, ?_, ?_⟩
  · rw [h_vant]; exact h_iant
  · rw [h_vant, h_iant]
    have h_i_ne : V_echo / (2 * R_ant) ≠ 0 := by
      intro hz
      have h0 : V_echo = 0 := by
        calc V_echo
          _ = (V_echo / (2 * R_ant)) * (2 * R_ant) := (div_mul_cancel _ h2Ra_ne).symm
          _ = 0 * (2 * R_ant) := by rw [hz]
          _ = 0 := zero_mul _
      exact hVe h0
    apply eq_of_mul_right_cancel h_i_ne
    rw [div_mul_cancel _ h_i_ne]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero,
        mul_assoc R_ant (V_echo / (2 * R_ant)) 2,
        mul_comm (V_echo / (2 * R_ant)) 2,
        ← mul_assoc R_ant 2 (V_echo / (2 * R_ant)),
        mul_comm R_ant 2,
        mul_div_cancel_left _ h2Ra_ne]

end TimeReversalFreeReciprocalFullDuplexHybridDuplexerModule
