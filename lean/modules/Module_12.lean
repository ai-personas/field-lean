/-! ## Module 12: Dual Saturating Two-Inductor Flux-Sharing Paradox & Strict Magnetic Bregman Gap -/

section MagneticBregmanParadoxModule

variable {F : Type u} [OrderedField F]

/-- Magnetic Hopkinson Bregman divergence `W_L(Φ) - W_L(Φ_f) - i_L(Φ_f) * (Φ - Φ_f)`. -/
def bregmanHopkinson (Gamma0 beta phi phif : F) : F :=
  (wHopkinson Gamma0 beta phi - wHopkinson Gamma0 beta phif) -
    iHopkinson Gamma0 beta phif * (phi - phif)

/-- **Theorem 12.1 (`bregmanHopkinson_pos`)**:
    Exact sum-of-squares positivity of the magnetic Bregman divergence:
    `4 * D_W(Φ || Φ_f) = (2 Γ₀) * (Φ - Φ_f)² + β * ((Φ - Φ_f)² * ((Φ + Φ_f)² + 2 Φ_f²)) > 0`
    for all `Φ ≠ Φ_f` whenever `0 < Γ₀` and `0 ≤ β`. -/
theorem bregmanHopkinson_pos {Gamma0 beta : F} (hG : (0 : F) < Gamma0) (hb : (0 : F) ≤ beta)
    {phi phif : F} (hne : phi ≠ phif) :
    (0 : F) < bregmanHopkinson Gamma0 beta phi phif := by
  have h4_id :
      4 * bregmanHopkinson Gamma0 beta phi phif =
        (2 * Gamma0) * sq (phi - phif) + beta * (sq (phi - phif) * (sq (phi + phif) + 2 * sq phif)) := by
    unfold bregmanHopkinson wHopkinson iHopkinson
    have h4_2 : (4 : F) = 2 * 2 := by
      show (1 + 1) + (1 + 1) = (1 + 1) * (1 + 1)
      rw [mul_add, add_mul, one_mul]
    have h22 : (2 : F) * 2 = 4 := h4_2.symm
    have h_4half : ∀ X : F, 4 * (X / 2) = 2 * X := by
      intro X
      rw [mul_comm 4 (X / 2), h4_2, ← mul_assoc (X / 2) 2 2,
          div_mul_cancel X two_ne_zero, mul_comm X 2]
    have h_4quart : ∀ X : F, 4 * (X / 4) = X := fun X => mul_div_cancel_left X four_ne_zero
    have h_lin :
        (2 * (Gamma0 * sq phi) - 2 * (Gamma0 * sq phif)) - 4 * ((Gamma0 * phif) * (phi - phif)) =
          (2 * Gamma0) * sq (phi - phif) := by
      have k1 : 2 * (Gamma0 * sq phi) - 2 * (Gamma0 * sq phif) = (2 * Gamma0) * (sq phi - sq phif) := by
        rw [← mul_assoc 2 Gamma0 (sq phi), ← mul_assoc 2 Gamma0 (sq phif), ← mul_sub (2 * Gamma0)]
      have k2 : 4 * ((Gamma0 * phif) * (phi - phif)) = (2 * Gamma0) * ((2 * phif) * (phi - phif)) := by
        rw [← h22]
        calc (2 * 2) * ((Gamma0 * phif) * (phi - phif))
          _ = 2 * (2 * (Gamma0 * (phif * (phi - phif)))) := by
              rw [mul_assoc 2 2 _, mul_assoc Gamma0 phif (phi - phif)]
          _ = 2 * ((2 * Gamma0) * (phif * (phi - phif))) := by rw [← mul_assoc 2 Gamma0 _]
          _ = (2 * (2 * Gamma0)) * (phif * (phi - phif)) := (mul_assoc 2 (2 * Gamma0) _).symm
          _ = ((2 * Gamma0) * 2) * (phif * (phi - phif)) := by rw [mul_comm 2 (2 * Gamma0)]
          _ = (2 * Gamma0) * ((2 * phif) * (phi - phif)) := by
              rw [mul_assoc (2 * Gamma0) 2 _, ← mul_assoc 2 phif (phi - phif)]
      have h_sq_id : (sq phi - sq phif) - (2 * phif) * (phi - phif) = sq (phi - phif) := by
        unfold sq
        have h2pf : (2 * phif) * (phi - phif) = (phif * phi - phif * phif) + (phif * phi - phif * phif) := by
          have h2 : (2 : F) = 1 + 1 := rfl
          rw [h2, add_mul, one_mul, add_mul, mul_sub]
        calc (phi * phi - phif * phif) - (2 * phif) * (phi - phif)
          _ = ((phi * phi - phif * phi) + (phif * phi - phif * phif)) -
              ((phif * phi - phif * phif) + (phif * phi - phif * phif)) := by
              rw [h2pf, sub_add_sub_cancel (phi * phi) (phif * phi) (phif * phif)]
          _ = ((phi * phi - phif * phi) - (phif * phi - phif * phif)) +
              ((phif * phi - phif * phif) - (phif * phi - phif * phif)) :=
              (sub_add_sub_comm _ _ _ _).symm
          _ = (phi - phif) * phi - (phi - phif) * phif := by
              rw [sub_self, add_zero, ← sub_mul phi phif phi,
                  mul_comm phif phi, ← sub_mul phi phif phif]
          _ = (phi - phif) * (phi - phif) := (mul_sub (phi - phif) phi phif).symm
      rw [k1, k2, ← mul_sub (2 * Gamma0), h_sq_id]
    have h_quart :
        (sq (sq phi) - sq (sq phif)) - 4 * ((phif * sq phif) * (phi - phif)) =
          sq (phi - phif) * (sq (phi + phif) + 2 * sq phif) := by
      have h_diff4_fac :
          sq (sq phi) - sq (sq phif) =
            (phi - phif) * (((phi * sq phi + phif * sq phi) + phi * sq phif) + phif * sq phif) := by
        unfold sq
        have hd2 : phi * phi - phif * phif = (phi - phif) * (phi + phif) := by
          calc phi * phi - phif * phif
            _ = (phi * phi - phif * phi) + (phif * phi - phif * phif) :=
                (sub_add_sub_cancel _ _ _).symm
            _ = (phi - phif) * phi + (phi - phif) * phif := by
                rw [← sub_mul phi phif phi, mul_comm phif phi, ← sub_mul phi phif phif]
            _ = (phi - phif) * (phi + phif) := (mul_add (phi - phif) phi phif).symm
        calc (phi * phi) * (phi * phi) - (phif * phif) * (phif * phif)
          _ = ((phi * phi - phif * phif) * (phi * phi + phif * phif)) := by
              calc (phi * phi) * (phi * phi) - (phif * phif) * (phif * phif)
                _ = ((phi * phi) * (phi * phi) - (phif * phif) * (phi * phi)) +
                    ((phif * phif) * (phi * phi) - (phif * phif) * (phif * phif)) :=
                    (sub_add_sub_cancel _ _ _).symm
                _ = (phi * phi - phif * phif) * (phi * phi) +
                    (phi * phi - phif * phif) * (phif * phif) := by
                    rw [← sub_mul (phi * phi) (phif * phif) (phi * phi),
                        mul_comm (phif * phif) (phi * phi),
                        ← sub_mul (phi * phi) (phif * phif) (phif * phif)]
                _ = (phi * phi - phif * phif) * (phi * phi + phif * phif) := (mul_add _ _ _).symm
          _ = (phi - phif) * ((phi + phif) * (phi * phi + phif * phif)) := by
              rw [hd2, mul_assoc]
          _ = (phi - phif) * (((phi * (phi * phi) + phif * (phi * phi)) + phi * (phif * phif)) +
                              phif * (phif * phif)) := by
              rw [mul_add (phi + phif), add_mul phi phif (phi * phi),
                  add_mul phi phif (phif * phif), ← add_assoc]
      have h_4term :
          4 * ((phif * sq phif) * (phi - phif)) = (phi - phif) * (4 * (phif * sq phif)) := by
        rw [mul_comm (phif * sq phif) (phi - phif), ← mul_assoc 4 (phi - phif) _,
            mul_comm 4 (phi - phif), mul_assoc (phi - phif) 4 _]
      have h_cubic_rem :
          (((phi * sq phi + phif * sq phi) + phi * sq phif) + phif * sq phif) -
            4 * (phif * sq phif) =
            (phi - phif) * (sq (phi + phif) + 2 * sq phif) := by
        unfold sq
        have h_1_minus_4 :
            (((phi * (phi * phi) + phif * (phi * phi)) + phi * (phif * phif)) +
              phif * (phif * phif)) - 4 * (phif * (phif * phif)) =
              ((phi * (phi * phi) + phif * (phi * phi)) + phi * (phif * phif)) -
                3 * (phif * (phif * phif)) := by
          let A := (phi * (phi * phi) + phif * (phi * phi)) + phi * (phif * phif)
          let Y := phif * (phif * phif)
          have h4_31 : 4 * Y = 3 * Y + Y := by
            have h43 : (4 : F) = 3 + 1 := by
              show (1 + 1) + (1 + 1) = ((1 + 1) + 1) + 1
              rw [← add_assoc (1 + 1) 1 1]
            rw [h43, add_mul, one_mul]
          show (A + Y) - 4 * Y = A - 3 * Y
          rw [h4_31, add_comm (3 * Y) Y, sub_eq_add_neg (A + Y) (Y + 3 * Y),
              neg_add, ← add_assoc (A + Y) (-Y) (-(3 * Y)),
              ← sub_eq_add_neg (A + Y) Y, add_sub_cancel, ← sub_eq_add_neg A (3 * Y)]
        rw [h_1_minus_4]
        have h_quad_sum :
            (phi + phif) * (phi + phif) + 2 * (phif * phif) =
              (phi * phi + 2 * (phi * phif)) + 3 * (phif * phif) := by
          have hexp : (phi + phif) * (phi + phif) = (phi * phi + 2 * (phi * phif)) + phif * phif := by
            calc (phi + phif) * (phi + phif)
              _ = (phi * phi + phi * phif) + (phi * phif + phif * phif) := by
                  rw [add_mul, mul_add, mul_add, mul_comm phif phi]
              _ = ((phi * phi + phi * phif) + phi * phif) + phif * phif :=
                  (add_assoc _ (phi * phif) (phif * phif)).symm
              _ = (phi * phi + (phi * phif + phi * phif)) + phif * phif := by
                  rw [add_assoc (phi * phi) (phi * phif) (phi * phif)]
              _ = (phi * phi + 2 * (phi * phif)) + phif * phif := by
                  have h2 : (2 : F) = 1 + 1 := rfl
                  rw [h2, add_mul, one_mul]
          have h123 : (phif * phif) + 2 * (phif * phif) = 3 * (phif * phif) := by
            calc (phif * phif) + 2 * (phif * phif)
              _ = 1 * (phif * phif) + 2 * (phif * phif) := by rw [one_mul]
              _ = (1 + 2) * (phif * phif) := (add_mul 1 2 _).symm
              _ = 3 * (phif * phif) := by
                  have h12 : (1 : F) + 2 = 3 := by
                    show 1 + (1 + 1) = (1 + 1) + 1
                    rw [add_comm 1 (1 + 1)]
                  rw [h12]
          rw [hexp, add_assoc (phi * phi + 2 * (phi * phif)) (phif * phif) (2 * (phif * phif)), h123]
        rw [h_quad_sum, mul_add (phi - phif), mul_add (phi - phif),
            sub_mul, sub_mul, sub_mul]
        have q1 : phi * (2 * (phi * phif)) = 2 * (phif * (phi * phi)) := by
          calc phi * (2 * (phi * phif))
            _ = 2 * (phi * (phi * phif)) := by rw [← mul_assoc phi 2 _, mul_comm phi 2, mul_assoc 2 phi _]
            _ = 2 * (phif * (phi * phi)) := by
                have hm : phi * (phi * phif) = phif * (phi * phi) := by
                  rw [mul_comm phi phif, ← mul_assoc phi phif phi,
                      mul_comm phi phif, mul_assoc phif phi phi]
                rw [hm]
        have q2 : phif * (2 * (phi * phif)) = 2 * (phi * (phif * phif)) := by
          calc phif * (2 * (phi * phif))
            _ = 2 * (phif * (phi * phif)) := by rw [← mul_assoc phif 2 _, mul_comm phif 2, mul_assoc 2 phif _]
            _ = 2 * (phi * (phif * phif)) := by
                have hm : phif * (phi * phif) = phi * (phif * phif) := by
                  rw [← mul_assoc phif phi phif, mul_comm phif phi, mul_assoc phi phif phif]
                rw [hm]
        have q3 : phi * (3 * (phif * phif)) = 3 * (phi * (phif * phif)) := by
          rw [← mul_assoc phi 3 _, mul_comm phi 3, mul_assoc 3 phi _]
        have q4 : phif * (3 * (phif * phif)) = 3 * (phif * (phif * phif)) := by
          rw [← mul_assoc phif 3 _, mul_comm phif 3, mul_assoc 3 phif _]
        rw [q1, q2, q3, q4]
        let U1 := phi * (phi * phi)
        let U2 := phif * (phi * phi)
        let U3 := phi * (phif * phif)
        let U4 := phif * (phif * phif)
        have h2U2 : 2 * U2 = U2 + U2 := by
          have h2 : (2 : F) = 1 + 1 := rfl
          rw [h2, add_mul, one_mul]
        have h2U3 : 2 * U3 = U3 + U3 := by
          have h2 : (2 : F) = 1 + 1 := rfl
          rw [h2, add_mul, one_mul]
        have h3U3 : 3 * U3 = (U3 + U3) + U3 := by
          have h3 : (3 : F) = (1 + 1) + 1 := rfl
          rw [h3, add_mul, add_mul, one_mul]
        show ((U1 + U2) + U3) - 3 * U4 = ((U1 - U2) + (2 * U2 - 2 * U3)) + (3 * U3 - 3 * U4)
        have step1 : (U1 - U2) + (2 * U2 - 2 * U3) = (U1 + U2) - 2 * U3 := by
          calc (U1 - U2) + (2 * U2 - 2 * U3)
            _ = (U1 - U2) + ((U2 + U2) - 2 * U3) := by rw [h2U2]
            _ = ((U1 - U2) + U2) + (U2 - 2 * U3) := by
                rw [sub_eq_add_neg (U2 + U2) (2 * U3), add_assoc U2 U2 (-(2 * U3)),
                    ← sub_eq_add_neg U2 (2 * U3), ← add_assoc (U1 - U2) U2 _]
            _ = U1 + (U2 - 2 * U3) := by rw [sub_add_cancel]
            _ = (U1 + U2) - 2 * U3 := by
                rw [sub_eq_add_neg U2 (2 * U3), ← add_assoc U1 U2 (-(2 * U3)), ← sub_eq_add_neg]
        have step2 : ((U1 + U2) - 2 * U3) + (3 * U3 - 3 * U4) = ((U1 + U2) + U3) - 3 * U4 := by
          calc ((U1 + U2) - 2 * U3) + (3 * U3 - 3 * U4)
            _ = ((U1 + U2) - (U3 + U3)) + (((U3 + U3) + U3) - 3 * U4) := by rw [h2U3, h3U3]
            _ = (((U1 + U2) - (U3 + U3)) + (U3 + U3)) + (U3 - 3 * U4) := by
                rw [sub_eq_add_neg ((U3 + U3) + U3) (3 * U4),
                    add_assoc (U3 + U3) U3 (-(3 * U4)),
                    ← sub_eq_add_neg U3 (3 * U4),
                    ← add_assoc ((U1 + U2) - (U3 + U3)) (U3 + U3) _]
            _ = (U1 + U2) + (U3 - 3 * U4) := by rw [sub_add_cancel]
            _ = ((U1 + U2) + U3) - 3 * U4 := by
                rw [sub_eq_add_neg U3 (3 * U4), ← add_assoc (U1 + U2) U3 (-(3 * U4)), ← sub_eq_add_neg]
        rw [step1, step2]
      rw [h_diff4_fac, h_4term, ← mul_sub (phi - phif), h_cubic_rem]
      unfold sq
      rw [← mul_assoc (phi - phif) (phi - phif) _]
    have h_split :
        4 * (((Gamma0 * sq phi) / 2 + (beta * sq (sq phi)) / 4 -
             ((Gamma0 * sq phif) / 2 + (beta * sq (sq phif)) / 4)) -
             (Gamma0 * phif + beta * (phif * sq phif)) * (phi - phif)) =
        ((2 * (Gamma0 * sq phi) - 2 * (Gamma0 * sq phif)) - 4 * ((Gamma0 * phif) * (phi - phif))) +
        beta * ((sq (sq phi) - sq (sq phif)) - 4 * ((phif * sq phif) * (phi - phif))) := by
      rw [mul_sub 4, ← sub_add_sub_comm ((Gamma0 * sq phi) / 2) _ _ _, mul_add 4,
          mul_sub 4, mul_sub 4, h_4half, h_4half, h_4quart, h_4quart,
          add_mul (Gamma0 * phif) (beta * (phif * sq phif)) (phi - phif), mul_add 4,
          ← sub_add_sub_comm (2 * (Gamma0 * sq phi) - 2 * (Gamma0 * sq phif))]
      have hb_pull :
          (beta * sq (sq phi) - beta * sq (sq phif)) -
            4 * ((beta * (phif * sq phif)) * (phi - phif)) =
            beta * ((sq (sq phi) - sq (sq phif)) - 4 * ((phif * sq phif) * (phi - phif))) := by
        rw [← mul_sub beta (sq (sq phi)) (sq (sq phif)),
            mul_assoc beta (phif * sq phif) (phi - phif),
            ← mul_assoc 4 beta _, mul_comm 4 beta, mul_assoc beta 4 _,
            ← mul_sub beta]
      rw [hb_pull]
    rw [h_split, h_lin, h_quart]
  have h_pne : phi - phif ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
  have h_t1 : (0 : F) < (2 * Gamma0) * sq (phi - phif) :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hG) (sq_pos_of_ne_zero h_pne)
  have h_t2 : (0 : F) ≤ beta * (sq (phi - phif) * (sq (phi + phif) + 2 * sq phif)) :=
    mul_nonneg hb
      (mul_nonneg (sq_nonneg _)
        (add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt two_pos) (sq_nonneg phif))))
  have h4_pos : (0 : F) < 4 * bregmanHopkinson Gamma0 beta phi phif := by
    rw [h4_id]
    exact add_pos_of_pos_of_nonneg h_t1 h_t2
  have hm := OrderedField.mul_pos (inv_pos four_pos) h4_pos
  rw [← mul_assoc (inv 4) 4 _, inv_mul_cancel four_ne_zero, one_mul] at hm
  exact hm

/-- **Theorem 12.2 (`saturating_two_inductor_bregman_gap_pos`)**:
    Magnetic Dual of the Two-Capacitor Paradox: when two saturating ferromagnetic inductors
    `(Γ₁, β₁)` and `(Γ₂, β₂)` equalize terminal current `i₁(Φ₁_f) = i₂(Φ₂_f) = i_f` while conserving
    total Faraday flux linkage `Φ₁_0 + Φ₂_0 = Φ₁_f + Φ₂_f`, if `Φ₁_0 ≠ Φ₁_f`, then
    `(W₁(Φ₁_0) + W₂(Φ₂_0)) - (W₁(Φ₁_f) + W₂(Φ₂_f)) > 0` strictly! -/
theorem saturating_two_inductor_bregman_gap_pos
    {G1 b1 G2 b2 p1_0 p2_0 p1_f p2_f : F}
    (hG1 : (0 : F) < G1) (hb1 : (0 : F) ≤ b1)
    (hG2 : (0 : F) < G2) (hb2 : (0 : F) ≤ b2)
    (h_flux : p1_0 + p2_0 = p1_f + p2_f)
    (h_curr_eq : iHopkinson G1 b1 p1_f = iHopkinson G2 b2 p2_f)
    (h_neq : p1_0 ≠ p1_f) :
    (0 : F) < (wHopkinson G1 b1 p1_0 + wHopkinson G2 b2 p2_0) -
              (wHopkinson G1 b1 p1_f + wHopkinson G2 b2 p2_f) := by
  have h_pdiff_zero : (p1_0 - p1_f) + (p2_0 - p2_f) = 0 := by
    rw [sub_add_sub_comm, h_flux, sub_self]
  have h_sum_breg :
      (wHopkinson G1 b1 p1_0 + wHopkinson G2 b2 p2_0) -
        (wHopkinson G1 b1 p1_f + wHopkinson G2 b2 p2_f) =
        bregmanHopkinson G1 b1 p1_0 p1_f + bregmanHopkinson G2 b2 p2_0 p2_f := by
    unfold bregmanHopkinson
    let DW1 := wHopkinson G1 b1 p1_0 - wHopkinson G1 b1 p1_f
    let DW2 := wHopkinson G2 b2 p2_0 - wHopkinson G2 b2 p2_f
    let ifin := iHopkinson G1 b1 p1_f
    rw [← h_curr_eq]
    show (wHopkinson G1 b1 p1_0 + wHopkinson G2 b2 p2_0) -
         (wHopkinson G1 b1 p1_f + wHopkinson G2 b2 p2_f) =
         (DW1 - ifin * (p1_0 - p1_f)) + (DW2 - ifin * (p2_0 - p2_f))
    calc (wHopkinson G1 b1 p1_0 + wHopkinson G2 b2 p2_0) -
         (wHopkinson G1 b1 p1_f + wHopkinson G2 b2 p2_f)
      _ = (DW1 + DW2) - 0 := by rw [sub_zero, ← sub_add_sub_comm]
      _ = (DW1 + DW2) - ifin * ((p1_0 - p1_f) + (p2_0 - p2_f)) := by rw [h_pdiff_zero, mul_zero]
      _ = (DW1 + DW2) - (ifin * (p1_0 - p1_f) + ifin * (p2_0 - p2_f)) := by rw [mul_add]
      _ = (DW1 - ifin * (p1_0 - p1_f)) + (DW2 - ifin * (p2_0 - p2_f)) :=
          (sub_add_sub_comm _ _ _ _).symm
  have hb1_pos : (0 : F) < bregmanHopkinson G1 b1 p1_0 p1_f := bregmanHopkinson_pos hG1 hb1 h_neq
  have hb2_nn : (0 : F) ≤ bregmanHopkinson G2 b2 p2_0 p2_f := by
    cases OrderedField.lt_trichotomy p2_0 p2_f with
    | inl hlt =>
      have hne2 : p2_0 ≠ p2_f := fun h => OrderedField.lt_irrefl p2_f (h ▸ hlt)
      exact le_of_lt (bregmanHopkinson_pos hG2 hb2 hne2)
    | inr hrest =>
      cases hrest with
      | inl heq =>
        unfold bregmanHopkinson
        rw [heq, sub_self, sub_self, mul_zero, sub_zero]
        exact le_refl 0
      | inr hgt =>
        exact le_of_lt (bregmanHopkinson_pos hG2 hb2 (ne_of_gt hgt))
  rw [h_sum_breg]
  exact add_pos_of_pos_of_nonneg hb1_pos hb2_nn

end MagneticBregmanParadoxModule
