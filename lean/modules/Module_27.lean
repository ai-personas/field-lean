/-! ## Module 27: Emergent Cross-State Lorentz-Tellegen Orthogonality, Rayleigh-Carson Reciprocity, Thomson-Dirichlet Variational Minimum Dissipation, Rayleigh Resistance Monotonicity, & Jacobi Maximum Power Transfer -/

section VariationalReciprocityAndRayleighModule

variable {F : Type u} [OrderedField F]

/-! ### 27.1 Bilinear Inner-Product Algebra & Discrete Coboundary / Divergence Linearity -/

private theorem m24_sub_sub_sub_comm (a b c d : F) :
    (a - b) - (c - d) = (a - c) - (b - d) := by
  rw [sub_eq_add_neg (a - b) (c - d), sub_eq_add_neg a b, sub_eq_add_neg c d,
      neg_add c (-d), neg_neg d,
      sub_eq_add_neg (a - c) (b - d), sub_eq_add_neg a c, sub_eq_add_neg b d,
      neg_add b (-d), neg_neg d]
  exact add_add_add_comm a (-b) (-c) d

private theorem m24_ite_sub (p : Prop) [inst : Decidable p] (a b : F) :
    (if p then a - b else (0 : F)) = (if p then a else 0) - (if p then b else 0) := by
  cases inst with
  | isFalse _ => exact (sub_zero (0 : F)).symm
  | isTrue _  => rfl

/-- Symmetry of the finite-dimensional `OrderedField` inner product `dot`. -/
private theorem m24_dot_comm {n : Nat} (x y : Fin n → F) :
    dot x y = dot y x :=
  finSum_congr (fun k => mul_comm (x k) (y k))

/-- Left additivity of `dot`. -/
private theorem m24_dot_add_left {n : Nat} (x y z : Fin n → F) :
    dot (fun k => x k + y k) z = dot x z + dot y z := by
  unfold dot
  calc finSum n (fun k => (x k + y k) * z k)
    _ = finSum n (fun k => x k * z k + y k * z k) := finSum_congr (fun k => add_mul _ _ _)
    _ = finSum n (fun k => x k * z k) + finSum n (fun k => y k * z k) := finSum_add n _ _

/-- Right additivity of `dot`. -/
private theorem m24_dot_add_right {n : Nat} (x y z : Fin n → F) :
    dot x (fun k => y k + z k) = dot x y + dot x z := by
  unfold dot
  calc finSum n (fun k => x k * (y k + z k))
    _ = finSum n (fun k => x k * y k + x k * z k) := finSum_congr (fun k => mul_add _ _ _)
    _ = finSum n (fun k => x k * y k) + finSum n (fun k => x k * z k) := finSum_add n _ _

/-- Right subtraction linearity of `dot`. -/
private theorem m24_dot_sub_right {n : Nat} (x y z : Fin n → F) :
    dot x (fun k => y k - z k) = dot x y - dot x z := by
  unfold dot
  calc finSum n (fun k => x k * (y k - z k))
    _ = finSum n (fun k => x k * y k - x k * z k) := finSum_congr (fun k => mul_sub _ _ _)
    _ = finSum n (fun k => x k * y k) - finSum n (fun k => x k * z k) := finSum_sub n _ _

theorem m24_dot_zero_left {n : Nat} (x y : Fin n → F) (hx : ∀ k, x k = 0) :
    dot x y = 0 := by
  rw [m24_dot_comm]
  exact dot_zero_right y x hx

/-- Exact linearity of discrete graph `divergence` under edge-current subtraction. -/
private theorem divergence_sub {V E : Nat}
    (G : CircuitGraph V E) (i1 i2 : Fin E → F) (v : Fin V) :
    divergence G (fun e => i1 e - i2 e) v = divergence G i1 v - divergence G i2 v := by
  unfold divergence
  calc finSum E (fun e =>
          (if G.src e = v then i1 e - i2 e else 0) -
          (if G.dst e = v then i1 e - i2 e else 0))
    _ = finSum E (fun e =>
          ((if G.src e = v then i1 e else 0) - (if G.dst e = v then i1 e else 0)) -
          ((if G.src e = v then i2 e else 0) - (if G.dst e = v then i2 e else 0))) := by
        apply finSum_congr
        intro e
        rw [m24_ite_sub (G.src e = v) (i1 e) (i2 e),
            m24_ite_sub (G.dst e = v) (i1 e) (i2 e)]
        exact m24_sub_sub_sub_comm _ _ _ _
    _ = finSum E (fun e =>
          (if G.src e = v then i1 e else 0) - (if G.dst e = v then i1 e else 0)) -
        finSum E (fun e =>
          (if G.src e = v then i2 e else 0) - (if G.dst e = v then i2 e else 0)) :=
        finSum_sub E _ _

/-- Exact linearity of discrete graph `coboundary` under node-potential subtraction. -/
private theorem coboundary_sub {V E : Nat}
    (G : CircuitGraph V E) (phi1 phi2 : Fin V → F) (e : Fin E) :
    coboundary G (fun v => phi1 v - phi2 v) e =
      coboundary G phi1 e - coboundary G phi2 e := by
  unfold coboundary
  exact m24_sub_sub_sub_comm (phi1 (G.src e)) (phi2 (G.src e))
    (phi1 (G.dst e)) (phi2 (G.dst e))

/-! ### 27.2 Emergent Cross-State Faraday-Lorentz-Tellegen Orthogonality -/

/-- **Theorem 27.1 (`emergent_cross_state_faraday_tellegen`)**:
    Cross-experiment bilinear orthogonality between ANY Faraday state `(phi_A, v_A, dPhi_A)`
    (`v_A e = coboundary G phi_A e - dPhi_A e`) and ANY KCL state `i_B` (`∀ w, divergence G i_B w = 0`)
    on `G` — even across distinct times, frequencies, constitutive laws, or nonlinear operating points:
    `dot v_A i_B + dot dPhi_A i_B = 0`. -/
theorem emergent_cross_state_faraday_tellegen {V E : Nat}
    (G : CircuitGraph V E) (phi_A : Fin V → F) (v_A dPhi_A i_B : Fin E → F)
    (h_faraday_A : ∀ e : Fin E, v_A e = coboundary G phi_A e - dPhi_A e)
    (h_kcl_B : ∀ w : Fin V, divergence G i_B w = 0) :
    dot v_A i_B + dot dPhi_A i_B = 0 := by
  have hv : dot v_A i_B = dot (fun e => coboundary G phi_A e - dPhi_A e) i_B :=
    finSum_congr (fun e => by rw [h_faraday_A e])
  calc dot v_A i_B + dot dPhi_A i_B
    _ = (dot (coboundary G phi_A) i_B - dot dPhi_A i_B) + dot dPhi_A i_B := by
        rw [hv, dot_sub_left]
    _ = dot (coboundary G phi_A) i_B := sub_add_cancel _ _
    _ = dot phi_A (divergence G i_B) := discrete_green_gauss G phi_A i_B
    _ = 0 := dot_zero_right phi_A (divergence G i_B) h_kcl_B

/-- **Theorem 27.2 (`emergent_cross_state_lorentz_skew_identity`)**:
    Discrete Lorentz Quasi-Power Skew-Orthogonality between any two full Faraday states
    `(phi_A, v_A, dPhi_A, i_A)` and `(phi_B, v_B, dPhi_B, i_B)` with arbitrary nodal boundary injections:
    `(dot v_A i_B + dot dPhi_A i_B) - (dot v_B i_A + dot dPhi_B i_A) =
       dot phi_A (divergence G i_B) - dot phi_B (divergence G i_A)`,
    collapsing identically to `(dot v_A i_B - dot v_B i_A) + (dot dPhi_A i_B - dot dPhi_B i_A) = 0`
    whenever both currents satisfy interior KCL. -/
theorem emergent_cross_state_lorentz_skew_identity {V E : Nat}
    (G : CircuitGraph V E) (phi_A phi_B : Fin V → F)
    (v_A dPhi_A i_A v_B dPhi_B i_B : Fin E → F)
    (h_faraday_A : ∀ e : Fin E, v_A e = coboundary G phi_A e - dPhi_A e)
    (h_faraday_B : ∀ e : Fin E, v_B e = coboundary G phi_B e - dPhi_B e) :
    ((dot v_A i_B + dot dPhi_A i_B) - (dot v_B i_A + dot dPhi_B i_A) =
       dot phi_A (divergence G i_B) - dot phi_B (divergence G i_A)) ∧
    ((∀ w : Fin V, divergence G i_A w = 0) →
     (∀ w : Fin V, divergence G i_B w = 0) →
     (dot v_A i_B - dot v_B i_A) + (dot dPhi_A i_B - dot dPhi_B i_A) = 0) := by
  have hA : dot v_A i_B + dot dPhi_A i_B = dot phi_A (divergence G i_B) := by
    have hvA : dot v_A i_B = dot (fun e => coboundary G phi_A e - dPhi_A e) i_B :=
      finSum_congr (fun e => by rw [h_faraday_A e])
    rw [hvA, dot_sub_left, sub_add_cancel, discrete_green_gauss]
  have hB : dot v_B i_A + dot dPhi_B i_A = dot phi_B (divergence G i_A) := by
    have hvB : dot v_B i_A = dot (fun e => coboundary G phi_B e - dPhi_B e) i_A :=
      finSum_congr (fun e => by rw [h_faraday_B e])
    rw [hvB, dot_sub_left, sub_add_cancel, discrete_green_gauss]
  refine ⟨by rw [hA, hB], ?_⟩
  intro h_kcl_A h_kcl_B
  have hA0 : dot v_A i_B + dot dPhi_A i_B = 0 :=
    emergent_cross_state_faraday_tellegen G phi_A v_A dPhi_A i_B h_faraday_A h_kcl_B
  have hB0 : dot v_B i_A + dot dPhi_B i_A = 0 :=
    emergent_cross_state_faraday_tellegen G phi_B v_B dPhi_B i_A h_faraday_B h_kcl_A
  calc (dot v_A i_B - dot v_B i_A) + (dot dPhi_A i_B - dot dPhi_B i_A)
    _ = (dot v_A i_B + dot dPhi_A i_B) - (dot v_B i_A + dot dPhi_B i_A) :=
        sub_add_sub_comm _ _ _ _
    _ = 0 - 0 := by rw [hA0, hB0]
    _ = 0 := sub_self 0

/-! ### 27.3 Emergent Rayleigh-Carson Port & Nodal Reciprocity -/

/-- **Theorem 27.3 (`emergent_rayleigh_carson_reciprocity`)**:
    Two independent port-current experiments `(phi_A, i_ohm_A, iS_A)` and `(phi_B, i_ohm_B, iS_B)`
    on a conductance network (`i_ohm_X e = G_e e * coboundary G phi_X e`,
    `∀ w, divergence G (fun e => i_ohm_X e - iS_X e) w = 0`) automatically satisfy exact port reciprocity
    `dot (coboundary G phi_A) iS_B = dot (coboundary G phi_B) iS_A` — proved purely from
    `discrete_green_gauss` and multiplication commutativity (zero reciprocity axioms assumed). -/
theorem emergent_rayleigh_carson_reciprocity {V E : Nat}
    (G : CircuitGraph V E) (G_e : Fin E → F)
    (phi_A phi_B : Fin V → F)
    (i_ohm_A iS_A i_ohm_B iS_B : Fin E → F)
    (h_ohm_A : ∀ e : Fin E, i_ohm_A e = G_e e * coboundary G phi_A e)
    (h_kcl_A : ∀ w : Fin V, divergence G (fun e => i_ohm_A e - iS_A e) w = 0)
    (h_ohm_B : ∀ e : Fin E, i_ohm_B e = G_e e * coboundary G phi_B e)
    (h_kcl_B : ∀ w : Fin V, divergence G (fun e => i_ohm_B e - iS_B e) w = 0) :
    dot (coboundary G phi_A) iS_B = dot (coboundary G phi_B) iS_A := by
  have h_port_B : dot (coboundary G phi_A) i_ohm_B = dot (coboundary G phi_A) iS_B := by
    apply sub_eq_zero_iff.mp
    rw [← m24_dot_sub_right, discrete_green_gauss]
    exact dot_zero_right phi_A _ h_kcl_B
  have h_port_A : dot (coboundary G phi_B) i_ohm_A = dot (coboundary G phi_B) iS_A := by
    apply sub_eq_zero_iff.mp
    rw [← m24_dot_sub_right, discrete_green_gauss]
    exact dot_zero_right phi_B _ h_kcl_A
  have h_symm : dot (coboundary G phi_A) i_ohm_B = dot (coboundary G phi_B) i_ohm_A := by
    unfold dot
    apply finSum_congr
    intro e
    rw [h_ohm_B e, h_ohm_A e]
    calc coboundary G phi_A e * (G_e e * coboundary G phi_B e)
      _ = (coboundary G phi_A e * G_e e) * coboundary G phi_B e :=
          (mul_assoc (coboundary G phi_A e) (G_e e) (coboundary G phi_B e)).symm
      _ = coboundary G phi_B e * (coboundary G phi_A e * G_e e) :=
          mul_comm (coboundary G phi_A e * G_e e) (coboundary G phi_B e)
      _ = coboundary G phi_B e * (G_e e * coboundary G phi_A e) := by
          rw [mul_comm (coboundary G phi_A e) (G_e e)]
  exact h_port_B.symm.trans (h_symm.trans h_port_A)

/-- **Theorem 27.4 (`emergent_nodal_greens_reciprocity`)**:
    Multi-terminal nodal Green's-function reciprocity (`Z_ab = Z_ba`): for any two nodal current
    injection profiles `J_A, J_B : Fin V → F` driving a conductance network (`divergence G i_ohm_X w = J_X w`),
    `dot phi_A J_B = dot phi_B J_A` without inverting or assuming symmetry of a Laplacian matrix. -/
theorem emergent_nodal_greens_reciprocity {V E : Nat}
    (G : CircuitGraph V E) (G_e : Fin E → F)
    (phi_A phi_B J_A J_B : Fin V → F)
    (i_ohm_A i_ohm_B : Fin E → F)
    (h_ohm_A : ∀ e : Fin E, i_ohm_A e = G_e e * coboundary G phi_A e)
    (h_div_A : ∀ w : Fin V, divergence G i_ohm_A w = J_A w)
    (h_ohm_B : ∀ e : Fin E, i_ohm_B e = G_e e * coboundary G phi_B e)
    (h_div_B : ∀ w : Fin V, divergence G i_ohm_B w = J_B w) :
    dot phi_A J_B = dot phi_B J_A := by
  have hA : dot phi_A J_B = dot (coboundary G phi_A) i_ohm_B := by
    calc dot phi_A J_B
      _ = dot phi_A (divergence G i_ohm_B) :=
          finSum_congr (fun w => by rw [h_div_B w])
      _ = dot (coboundary G phi_A) i_ohm_B := (discrete_green_gauss G phi_A i_ohm_B).symm
  have hB : dot phi_B J_A = dot (coboundary G phi_B) i_ohm_A := by
    calc dot phi_B J_A
      _ = dot phi_B (divergence G i_ohm_A) :=
          finSum_congr (fun w => by rw [h_div_A w])
      _ = dot (coboundary G phi_B) i_ohm_A := (discrete_green_gauss G phi_B i_ohm_A).symm
  rw [hA, hB]
  unfold dot
  apply finSum_congr
  intro e
  rw [h_ohm_B e, h_ohm_A e]
  calc coboundary G phi_A e * (G_e e * coboundary G phi_B e)
    _ = (coboundary G phi_A e * G_e e) * coboundary G phi_B e :=
        (mul_assoc (coboundary G phi_A e) (G_e e) (coboundary G phi_B e)).symm
    _ = coboundary G phi_B e * (coboundary G phi_A e * G_e e) :=
        mul_comm (coboundary G phi_A e * G_e e) (coboundary G phi_B e)
    _ = coboundary G phi_B e * (G_e e * coboundary G phi_A e) := by
        rw [mul_comm (coboundary G phi_A e) (G_e e)]

/-! ### 27.4 Emergent Thomson (Lord Kelvin) Minimum Joule Dissipation & Rayleigh Monotonicity -/

private theorem m24_sq_diff_expand (a b : F) :
    sq b - sq a = sq (b - a) + (a * (b - a) + a * (b - a)) := by
  have h_exp : sq b = (sq (b - a) + (a * (b - a) + a * (b - a))) + sq a := by
    calc sq b
      _ = ((b - a) + a) * ((b - a) + a) := by
          unfold sq
          rw [sub_add_cancel b a]
      _ = (b - a) * ((b - a) + a) + a * ((b - a) + a) := add_mul (b - a) a ((b - a) + a)
      _ = ((b - a) * (b - a) + (b - a) * a) + (a * (b - a) + a * a) := by
          rw [mul_add (b - a) (b - a) a, mul_add a (b - a) a]
      _ = ((b - a) * (b - a) + a * (b - a)) + (a * (b - a) + a * a) := by
          rw [mul_comm (b - a) a]
      _ = (((b - a) * (b - a) + a * (b - a)) + a * (b - a)) + a * a :=
          (add_assoc ((b - a) * (b - a) + a * (b - a)) (a * (b - a)) (a * a)).symm
      _ = (sq (b - a) + (a * (b - a) + a * (b - a))) + sq a := by
          unfold sq
          rw [add_assoc ((b - a) * (b - a)) (a * (b - a)) (a * (b - a))]
  rw [h_exp, add_sub_cancel]

private theorem m24_weighted_sq_diff (w a b : F) :
    w * sq b - w * sq a =
      w * sq (b - a) + ((w * a) * (b - a) + (w * a) * (b - a)) := by
  calc w * sq b - w * sq a
    _ = w * (sq b - sq a) := (mul_sub w (sq b) (sq a)).symm
    _ = w * (sq (b - a) + (a * (b - a) + a * (b - a))) := by rw [m24_sq_diff_expand a b]
    _ = w * sq (b - a) + w * (a * (b - a) + a * (b - a)) := mul_add w _ _
    _ = w * sq (b - a) + (w * (a * (b - a)) + w * (a * (b - a))) := by rw [mul_add w _ _]
    _ = w * sq (b - a) + ((w * a) * (b - a) + (w * a) * (b - a)) := by
        rw [← mul_assoc w a (b - a)]

/-- Sign-free Pythagorean dissipation identity underlying Thomson's principle (valid for any `R : Fin E → F`). -/
theorem m24_thomson_pythagorean_identity {V E : Nat}
    (G : CircuitGraph V E) (R i_true i_trial : Fin E → F) (phi : Fin V → F)
    (h_ohm : ∀ e : Fin E, R e * i_true e = coboundary G phi e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w) :
    finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e)) =
      finSum E (fun e => R e * sq (i_trial e - i_true e)) := by
  have h_orth : dot (coboundary G phi) (fun e => i_trial e - i_true e) = 0 := by
    rw [discrete_green_gauss]
    apply dot_zero_right
    intro w
    rw [divergence_sub, h_div_eq w, sub_self]
  calc finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e))
    _ = finSum E (fun e => R e * sq (i_trial e) - R e * sq (i_true e)) :=
        (finSum_sub E _ _).symm
    _ = finSum E (fun e =>
          R e * sq (i_trial e - i_true e) +
          (coboundary G phi e * (i_trial e - i_true e) +
           coboundary G phi e * (i_trial e - i_true e))) := by
        apply finSum_congr
        intro e
        rw [m24_weighted_sq_diff (R e) (i_true e) (i_trial e), h_ohm e]
    _ = finSum E (fun e => R e * sq (i_trial e - i_true e)) +
        (dot (coboundary G phi) (fun e => i_trial e - i_true e) +
         dot (coboundary G phi) (fun e => i_trial e - i_true e)) := by
        rw [finSum_add, finSum_add]
        rfl
    _ = finSum E (fun e => R e * sq (i_trial e - i_true e)) := by
        rw [h_orth, add_zero, add_zero]

/-- **Theorem 27.5 (`emergent_thomson_minimum_joule_dissipation`)**:
    Lord Kelvin / Thomson's Minimum-Heat Principle emerges algebraically from Ohm's law and
    `discrete_green_gauss` alone (zero assumed variational principles):
    1. Exact Pythagorean dissipation identity:
       `P(i_trial) - P(i_true) = ∑_e R_e (i_trial e - i_true e)^2`,
    2. Unconditional global minimum `P(i_true) ≤ P(i_trial)` whenever `∀ e, 0 ≤ R e`,
    3. Strict uniqueness `P(i_true) < P(i_trial)` whenever `0 < R e0` and `i_trial e0 ≠ i_true e0`. -/
theorem emergent_thomson_minimum_joule_dissipation {V E : Nat}
    (G : CircuitGraph V E) (R i_true i_trial : Fin E → F) (phi : Fin V → F)
    (h_ohm : ∀ e : Fin E, R e * i_true e = coboundary G phi e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e) :
    (finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e)) =
       finSum E (fun e => R e * sq (i_trial e - i_true e))) ∧
    (finSum E (fun e => R e * sq (i_true e)) ≤ finSum E (fun e => R e * sq (i_trial e))) ∧
    (∀ e0 : Fin E, (0 : F) < R e0 → i_trial e0 ≠ i_true e0 →
       finSum E (fun e => R e * sq (i_true e)) < finSum E (fun e => R e * sq (i_trial e))) := by
  have h_pyth := m24_thomson_pythagorean_identity G R i_true i_trial phi h_ohm h_div_eq
  have h_term_nn : ∀ e : Fin E, (0 : F) ≤ R e * sq (i_trial e - i_true e) :=
    fun e => mul_nonneg (hR_nonneg e) (sq_nonneg (i_trial e - i_true e))
  have h_le :
      finSum E (fun e => R e * sq (i_true e)) ≤ finSum E (fun e => R e * sq (i_trial e)) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_pyth]
    exact finSum_nonneg E _ h_term_nn
  have h_strict :
      ∀ e0 : Fin E, (0 : F) < R e0 → i_trial e0 ≠ i_true e0 →
        finSum E (fun e => R e * sq (i_true e)) < finSum E (fun e => R e * sq (i_trial e)) := by
    intro e0 hR0 hne
    apply lt_of_sub_pos
    rw [h_pyth]
    have hdiff_ne : i_trial e0 - i_true e0 ≠ 0 :=
      fun h0 => hne (sub_eq_zero_iff.mp h0)
    have hpos0 : (0 : F) < R e0 * sq (i_trial e0 - i_true e0) :=
      OrderedField.mul_pos hR0 (sq_pos_of_ne_zero hdiff_ne)
    exact finSum_pos_of_pos_at E _ h_term_nn e0 hpos0
  exact ⟨h_pyth, h_le, h_strict⟩

/-- **Theorem 27.6 (`emergent_thomson_current_uniqueness`)**:
    Constructive uniqueness of Ohmic current distribution (zero `Classical.choice`):
    on a strictly resistive network (`∀ e, 0 < R e`), any trial flow with matching boundary divergence
    and equal Joule dissipation coincides with `i_true` on every edge. -/
theorem emergent_thomson_current_uniqueness {V E : Nat}
    (G : CircuitGraph V E) (R i_true i_trial : Fin E → F) (phi : Fin V → F)
    (h_ohm : ∀ e : Fin E, R e * i_true e = coboundary G phi e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w)
    (hR_pos : ∀ e : Fin E, (0 : F) < R e)
    (h_eq_power :
      finSum E (fun e => R e * sq (i_trial e)) = finSum E (fun e => R e * sq (i_true e))) :
    ∀ e : Fin E, i_trial e = i_true e := by
  have h_thom := emergent_thomson_minimum_joule_dissipation G R i_true i_trial phi
    h_ohm h_div_eq (fun e => le_of_lt (hR_pos e))
  intro e
  cases OrderedField.lt_trichotomy (i_trial e) (i_true e) with
  | inl hlt =>
    have hne : i_trial e ≠ i_true e := fun h => OrderedField.lt_irrefl _ (h ▸ hlt)
    have h_p_lt := h_thom.2.2 e (hR_pos e) hne
    rw [h_eq_power] at h_p_lt
    exact False.elim (OrderedField.lt_irrefl _ h_p_lt)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have h_p_lt := h_thom.2.2 e (hR_pos e) (ne_of_gt hgt)
      rw [h_eq_power] at h_p_lt
      exact False.elim (OrderedField.lt_irrefl _ h_p_lt)

/-- **Theorem 27.7 (`emergent_rayleigh_monotonicity_exact_gap`)**:
    Exact Variational Decomposition of Rayleigh's Resistance Monotonicity Law:
    `∑_e R_B(e) i_B(e)^2 - ∑_e R_A(e) i_A(e)^2 = ∑_e (R_B(e) - R_A(e)) i_B(e)^2 + ∑_e R_A(e) (i_B(e) - i_A(e))^2`,
    splitting the power increment into direct local resistance increase plus Thomson current-redistribution cost. -/
theorem emergent_rayleigh_monotonicity_exact_gap {V E : Nat}
    (G : CircuitGraph V E) (R_A R_B i_A i_B : Fin E → F) (phi_A : Fin V → F)
    (h_ohm_A : ∀ e : Fin E, R_A e * i_A e = coboundary G phi_A e)
    (h_div_eq : ∀ w : Fin V, divergence G i_B w = divergence G i_A w) :
    finSum E (fun e => R_B e * sq (i_B e)) - finSum E (fun e => R_A e * sq (i_A e)) =
      finSum E (fun e => (R_B e - R_A e) * sq (i_B e)) +
      finSum E (fun e => R_A e * sq (i_B e - i_A e)) := by
  have h_pyth := m24_thomson_pythagorean_identity G R_A i_A i_B phi_A h_ohm_A h_div_eq
  have h_direct :
      finSum E (fun e => R_B e * sq (i_B e)) - finSum E (fun e => R_A e * sq (i_B e)) =
        finSum E (fun e => (R_B e - R_A e) * sq (i_B e)) := by
    rw [← finSum_sub]
    exact finSum_congr (fun e => (sub_mul (R_B e) (R_A e) (sq (i_B e))).symm)
  calc finSum E (fun e => R_B e * sq (i_B e)) - finSum E (fun e => R_A e * sq (i_A e))
    _ = (finSum E (fun e => R_B e * sq (i_B e)) - finSum E (fun e => R_A e * sq (i_B e))) +
        (finSum E (fun e => R_A e * sq (i_B e)) - finSum E (fun e => R_A e * sq (i_A e))) :=
        (sub_add_sub_cancel _ _ _).symm
    _ = finSum E (fun e => (R_B e - R_A e) * sq (i_B e)) +
        finSum E (fun e => R_A e * sq (i_B e - i_A e)) := by
        rw [h_direct, h_pyth]

/-- **Theorem 27.8 (`emergent_rayleigh_resistance_monotonicity`)**:
    Rayleigh's Resistance Monotonicity Law! If network B has edge resistances `∀ e, R_A e ≤ R_B e`
    (`0 ≤ R_A e`), `R_A e * i_A e = coboundary G phi_A e`, and `∀ w, divergence G i_B w = divergence G i_A w`,
    then `finSum E (fun e => R_A e * sq (i_A e)) ≤ finSum E (fun e => R_B e * sq (i_B e))`:
    increasing edge resistances or cutting branches never decreases dissipated power or driving-point resistance. -/
theorem emergent_rayleigh_resistance_monotonicity {V E : Nat}
    (G : CircuitGraph V E) (R_A R_B i_A i_B : Fin E → F) (phi_A : Fin V → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R_A e)
    (hR_mono : ∀ e : Fin E, R_A e ≤ R_B e)
    (h_ohm_A : ∀ e : Fin E, R_A e * i_A e = coboundary G phi_A e)
    (h_div_eq : ∀ w : Fin V, divergence G i_B w = divergence G i_A w) :
    finSum E (fun e => R_A e * sq (i_A e)) ≤ finSum E (fun e => R_B e * sq (i_B e)) := by
  apply hyst_sub_nonneg_iff.mp
  rw [emergent_rayleigh_monotonicity_exact_gap G R_A R_B i_A i_B phi_A h_ohm_A h_div_eq]
  apply add_nonneg
  · exact finSum_nonneg E _ (fun e =>
      mul_nonneg (hyst_sub_nonneg_iff.mpr (hR_mono e)) (sq_nonneg (i_B e)))
  · exact finSum_nonneg E _ (fun e =>
      mul_nonneg (hR_nonneg e) (sq_nonneg (i_B e - i_A e)))

/-! ### 27.5 Emergent Dirichlet Minimum Co-Energy, Dual Conductance Monotonicity, & Prager-Synge Hypercircle -/

/-- **Theorem 27.9 (`emergent_dirichlet_minimum_coenergy`)**:
    Dirichlet's Dual Potential Minimum Co-Energy Principle over trial node potentials `phi_trial`
    clamped at active boundary nodes (`∀ w, (phi_trial w - phi_true w) * divergence G i_true w = 0`,
    which holds automatically at every interior KCL node `divergence G i_true w = 0` and every clamped
    terminal `phi_trial w = phi_true w`):
    1. Exact Pythagorean co-energy identity:
       `∑_e G_e (d⁰ φ_trial)^2 - ∑_e G_e (d⁰ φ_true)^2 = ∑_e G_e (d⁰ φ_trial - d⁰ φ_true)^2`,
    2. Unconditional minimum `E_co(φ_true) ≤ E_co(φ_trial)` whenever `∀ e, 0 ≤ G_e e`,
    3. Strict uniqueness `E_co(φ_true) < E_co(φ_trial)` whenever `0 < G_e e0` and
       `coboundary G phi_trial e0 ≠ coboundary G phi_true e0`. -/
theorem emergent_dirichlet_minimum_coenergy {V E : Nat}
    (G : CircuitGraph V E) (G_e i_true : Fin E → F) (phi_true phi_trial : Fin V → F)
    (h_ohm : ∀ e : Fin E, i_true e = G_e e * coboundary G phi_true e)
    (h_bc : ∀ w : Fin V, (phi_trial w - phi_true w) * divergence G i_true w = 0)
    (hG_nonneg : ∀ e : Fin E, (0 : F) ≤ G_e e) :
    (finSum E (fun e => G_e e * sq (coboundary G phi_trial e)) -
       finSum E (fun e => G_e e * sq (coboundary G phi_true e)) =
         finSum E (fun e => G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e))) ∧
    (finSum E (fun e => G_e e * sq (coboundary G phi_true e)) ≤
       finSum E (fun e => G_e e * sq (coboundary G phi_trial e))) ∧
    (∀ e0 : Fin E, (0 : F) < G_e e0 →
       coboundary G phi_trial e0 ≠ coboundary G phi_true e0 →
       finSum E (fun e => G_e e * sq (coboundary G phi_true e)) <
         finSum E (fun e => G_e e * sq (coboundary G phi_trial e))) := by
  have h_orth :
      dot i_true (fun e => coboundary G phi_trial e - coboundary G phi_true e) = 0 := by
    calc dot i_true (fun e => coboundary G phi_trial e - coboundary G phi_true e)
      _ = dot (fun e => coboundary G phi_trial e - coboundary G phi_true e) i_true :=
          m24_dot_comm _ _
      _ = dot (coboundary G (fun w => phi_trial w - phi_true w)) i_true :=
          finSum_congr (fun e => by rw [coboundary_sub])
      _ = dot (fun w => phi_trial w - phi_true w) (divergence G i_true) :=
          discrete_green_gauss G (fun w => phi_trial w - phi_true w) i_true
      _ = finSum V (fun _ => (0 : F)) := finSum_congr h_bc
      _ = 0 := finSum_zero V
  have h_pyth :
      finSum E (fun e => G_e e * sq (coboundary G phi_trial e)) -
        finSum E (fun e => G_e e * sq (coboundary G phi_true e)) =
          finSum E (fun e =>
            G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e)) := by
    calc finSum E (fun e => G_e e * sq (coboundary G phi_trial e)) -
           finSum E (fun e => G_e e * sq (coboundary G phi_true e))
      _ = finSum E (fun e =>
            G_e e * sq (coboundary G phi_trial e) -
            G_e e * sq (coboundary G phi_true e)) := (finSum_sub E _ _).symm
      _ = finSum E (fun e =>
            G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e) +
            (i_true e * (coboundary G phi_trial e - coboundary G phi_true e) +
             i_true e * (coboundary G phi_trial e - coboundary G phi_true e))) := by
          apply finSum_congr
          intro e
          rw [m24_weighted_sq_diff (G_e e) (coboundary G phi_true e) (coboundary G phi_trial e),
              ← h_ohm e]
      _ = finSum E (fun e =>
            G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e)) +
          (dot i_true (fun e => coboundary G phi_trial e - coboundary G phi_true e) +
           dot i_true (fun e => coboundary G phi_trial e - coboundary G phi_true e)) := by
          rw [finSum_add, finSum_add]
          rfl
      _ = finSum E (fun e =>
            G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e)) := by
          rw [h_orth, add_zero, add_zero]
  have h_term_nn :
      ∀ e : Fin E,
        (0 : F) ≤ G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e) :=
    fun e => mul_nonneg (hG_nonneg e) (sq_nonneg _)
  have h_le :
      finSum E (fun e => G_e e * sq (coboundary G phi_true e)) ≤
        finSum E (fun e => G_e e * sq (coboundary G phi_trial e)) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_pyth]
    exact finSum_nonneg E _ h_term_nn
  have h_strict :
      ∀ e0 : Fin E, (0 : F) < G_e e0 →
        coboundary G phi_trial e0 ≠ coboundary G phi_true e0 →
        finSum E (fun e => G_e e * sq (coboundary G phi_true e)) <
          finSum E (fun e => G_e e * sq (coboundary G phi_trial e)) := by
    intro e0 hG0 hne
    apply lt_of_sub_pos
    rw [h_pyth]
    have hdiff_ne : coboundary G phi_trial e0 - coboundary G phi_true e0 ≠ 0 :=
      fun h0 => hne (sub_eq_zero_iff.mp h0)
    exact finSum_pos_of_pos_at E _ h_term_nn e0
      (OrderedField.mul_pos hG0 (sq_pos_of_ne_zero hdiff_ne))
  exact ⟨h_pyth, h_le, h_strict⟩

/-- **Theorem 27.10 (`emergent_dirichlet_conductance_monotonicity`)**:
    Dual Rayleigh-Dirichlet Conductance Monotonicity Law: under clamped Dirichlet terminal potentials
    (`∀ w, (phi_B w - phi_A w) * divergence G i_A w = 0`), increasing branch conductances (`0 ≤ G_A e ≤ G_B e`,
    e.g., widening conductors or shorting nodes) never decreases total co-energy / effective port conductance:
    `finSum E (fun e => G_A e * sq (coboundary G phi_A e)) ≤ finSum E (fun e => G_B e * sq (coboundary G phi_B e))`. -/
theorem emergent_dirichlet_conductance_monotonicity {V E : Nat}
    (G : CircuitGraph V E) (G_A G_B i_A : Fin E → F) (phi_A phi_B : Fin V → F)
    (hG_nonneg : ∀ e : Fin E, (0 : F) ≤ G_A e)
    (hG_mono : ∀ e : Fin E, G_A e ≤ G_B e)
    (h_ohm_A : ∀ e : Fin E, i_A e = G_A e * coboundary G phi_A e)
    (h_bc : ∀ w : Fin V, (phi_B w - phi_A w) * divergence G i_A w = 0) :
    finSum E (fun e => G_A e * sq (coboundary G phi_A e)) ≤
      finSum E (fun e => G_B e * sq (coboundary G phi_B e)) := by
  have h_dir := (emergent_dirichlet_minimum_coenergy G G_A i_A phi_A phi_B h_ohm_A h_bc hG_nonneg).2.1
  have h_pointwise :
      finSum E (fun e => G_A e * sq (coboundary G phi_B e)) ≤
        finSum E (fun e => G_B e * sq (coboundary G phi_B e)) := by
    apply hyst_sub_nonneg_iff.mp
    rw [← finSum_sub]
    have h_eq :
        finSum E (fun e => G_B e * sq (coboundary G phi_B e) - G_A e * sq (coboundary G phi_B e)) =
          finSum E (fun e => (G_B e - G_A e) * sq (coboundary G phi_B e)) :=
      finSum_congr (fun e => (sub_mul (G_B e) (G_A e) _).symm)
    rw [h_eq]
    exact finSum_nonneg E _ (fun e =>
      mul_nonneg (hyst_sub_nonneg_iff.mpr (hG_mono e)) (sq_nonneg _))
  exact hyst_le_trans h_dir h_pointwise

private theorem m24_sq_add_expand (a b : F) :
    sq (a + b) = (sq a + sq b) + (a * b + a * b) := by
  unfold sq
  calc (a + b) * (a + b)
    _ = a * (a + b) + b * (a + b) := add_mul a b (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [mul_add a a b, mul_add b a b]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = (a * a + b * b) + (a * b + a * b) := by
        rw [add_comm (a * b) (b * b), add_add_add_comm]

private theorem m24_sq_sub_expand (x y : F) :
    sq (x - y) = (sq x + sq y) - (x * y + x * y) := by
  unfold sq
  calc (x - y) * (x - y)
    _ = (x + (-y)) * (x + (-y)) := by rw [sub_eq_add_neg]
    _ = x * (x + (-y)) + (-y) * (x + (-y)) := add_mul x (-y) (x + (-y))
    _ = (x * x + x * (-y)) + ((-y) * x + (-y) * (-y)) := by
        rw [mul_add x x (-y), mul_add (-y) x (-y)]
    _ = (x * x + (-(x * y))) + ((-(x * y)) + y * y) := by
        rw [mul_neg x y, neg_mul y x, mul_comm y x, neg_mul_neg y y]
    _ = (x * x + y * y) + ((-(x * y)) + (-(x * y))) := by
        rw [add_comm (-(x * y)) (y * y), add_add_add_comm]
    _ = (x * x + y * y) - (x * y + x * y) := by
        rw [← neg_add, ← sub_eq_add_neg]

theorem m24_hypercircle_pointwise {r g : F} (hrg : r * g = 1) (di dv : F) :
    r * sq (di - g * dv) = (r * sq di + g * sq dv) - (dv * di + dv * di) := by
  have h_g_sq : r * sq (g * dv) = g * sq dv := by
    unfold sq
    calc r * ((g * dv) * (g * dv))
      _ = r * ((g * g) * (dv * dv)) := by rw [mul_mul_mul_comm g dv g dv]
      _ = (r * (g * g)) * (dv * dv) := (mul_assoc r (g * g) (dv * dv)).symm
      _ = ((r * g) * g) * (dv * dv) := by rw [← mul_assoc r g g]
      _ = g * (dv * dv) := by rw [hrg, one_mul]
  have h_cross : r * (di * (g * dv)) = dv * di := by
    calc r * (di * (g * dv))
      _ = r * ((g * dv) * di) := by rw [mul_comm di (g * dv)]
      _ = r * (g * (dv * di)) := by rw [mul_assoc g dv di]
      _ = (r * g) * (dv * di) := (mul_assoc r g (dv * di)).symm
      _ = dv * di := by rw [hrg, one_mul]
  calc r * sq (di - g * dv)
    _ = r * ((sq di + sq (g * dv)) - (di * (g * dv) + di * (g * dv))) := by
        rw [m24_sq_sub_expand]
    _ = r * (sq di + sq (g * dv)) - r * (di * (g * dv) + di * (g * dv)) := mul_sub _ _ _
    _ = (r * sq di + r * sq (g * dv)) - (r * (di * (g * dv)) + r * (di * (g * dv))) := by
        rw [mul_add, mul_add]
    _ = (r * sq di + g * sq dv) - (dv * di + dv * di) := by
        rw [h_g_sq, h_cross]

/-- **Theorem 27.11 (`emergent_prager_synge_hypercircle`)**:
    Prager-Synge Primal-Dual Hypercircle Identity on Circuits!
    For ANY unconstrained trial potential `phi_trial : Fin V → F` and ANY KCL-compatible trial current
    `i_trial : Fin E → F` (`∀ w, divergence G i_trial w = divergence G i_true w`) on a reciprocal
    conductance/resistance network (`R e * G_e e = 1`, `i_true e = G_e e * coboundary G phi_true e`),
    the observable constitutive Ohm's-law residual splits by exact Pythagoras orthogonality into the sum
    of the unknown primal current error energy and dual voltage error co-energy:
    `∑_e R_e (i_trial e - G_e e * d⁰ φ_trial e)^2 = ∑_e R_e (i_trial e - i_true e)^2 + ∑_e G_e (d⁰ φ_trial e - d⁰ φ_true e)^2`. -/
theorem emergent_prager_synge_hypercircle {V E : Nat}
    (G : CircuitGraph V E) (R G_e i_true i_trial : Fin E → F)
    (phi_true phi_trial : Fin V → F)
    (h_inv : ∀ e : Fin E, R e * G_e e = 1)
    (h_ohm : ∀ e : Fin E, i_true e = G_e e * coboundary G phi_true e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w) :
    finSum E (fun e => R e * sq (i_trial e - G_e e * coboundary G phi_trial e)) =
      finSum E (fun e => R e * sq (i_trial e - i_true e)) +
      finSum E (fun e => G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e)) := by
  have h_orth :
      dot (fun e => coboundary G phi_trial e - coboundary G phi_true e)
          (fun e => i_trial e - i_true e) = 0 := by
    calc dot (fun e => coboundary G phi_trial e - coboundary G phi_true e)
             (fun e => i_trial e - i_true e)
      _ = dot (coboundary G (fun w => phi_trial w - phi_true w))
              (fun e => i_trial e - i_true e) :=
          finSum_congr (fun e => by rw [coboundary_sub])
      _ = dot (fun w => phi_trial w - phi_true w)
              (divergence G (fun e => i_trial e - i_true e)) :=
          discrete_green_gauss G _ _
      _ = 0 := by
          apply dot_zero_right
          intro w
          rw [divergence_sub, h_div_eq w, sub_self]
  have h_res :
      ∀ e : Fin E,
        i_trial e - G_e e * coboundary G phi_trial e =
          (i_trial e - i_true e) - G_e e * (coboundary G phi_trial e - coboundary G phi_true e) := by
    intro e
    rw [mul_sub (G_e e) (coboundary G phi_trial e) (coboundary G phi_true e), ← h_ohm e]
    calc i_trial e - G_e e * coboundary G phi_trial e
      _ = (i_trial e - i_true e) + (i_true e - G_e e * coboundary G phi_trial e) :=
          (sub_add_sub_cancel _ _ _).symm
      _ = (i_trial e - i_true e) - (G_e e * coboundary G phi_trial e - i_true e) := by
          rw [sub_eq_add_neg (i_trial e - i_true e) (G_e e * coboundary G phi_trial e - i_true e),
              neg_sub]
  calc finSum E (fun e => R e * sq (i_trial e - G_e e * coboundary G phi_trial e))
    _ = finSum E (fun e =>
          (R e * sq (i_trial e - i_true e) +
           G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e)) -
          ((coboundary G phi_trial e - coboundary G phi_true e) * (i_trial e - i_true e) +
           (coboundary G phi_trial e - coboundary G phi_true e) * (i_trial e - i_true e))) := by
        apply finSum_congr
        intro e
        rw [h_res e]
        exact m24_hypercircle_pointwise (h_inv e)
          (i_trial e - i_true e) (coboundary G phi_trial e - coboundary G phi_true e)
    _ = (finSum E (fun e => R e * sq (i_trial e - i_true e)) +
         finSum E (fun e => G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e))) -
        (dot (fun e => coboundary G phi_trial e - coboundary G phi_true e)
             (fun e => i_trial e - i_true e) +
         dot (fun e => coboundary G phi_trial e - coboundary G phi_true e)
             (fun e => i_trial e - i_true e)) := by
        rw [finSum_sub, finSum_add, finSum_add]
        rfl
    _ = finSum E (fun e => R e * sq (i_trial e - i_true e)) +
        finSum E (fun e => G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e)) := by
        rw [h_orth, add_zero, sub_zero]

/-! ### 27.6 Emergent Jacobi Maximum Power Transfer & 50% Matched-Efficiency Trade-Off -/

theorem m24_four_mul_mul (a b : F) :
    (4 * a) * b = (a * b + a * b) + (a * b + a * b) := by
  show (((1 + 1) + (1 + 1)) * a) * b = (a * b + a * b) + (a * b + a * b)
  rw [add_mul (1 + 1) (1 + 1) a, add_mul 1 1 a, one_mul,
      add_mul (a + a) (a + a) b, add_mul a a b]

private theorem m24_four_ab_identity (a b : F) :
    sq (a + b) - (4 * a) * b = sq (b - a) := by
  have h_sum : sq (b - a) + (4 * a) * b = sq (a + b) := by
    calc sq (b - a) + (4 * a) * b
      _ = ((sq b + sq a) - (b * a + b * a)) + ((a * b + a * b) + (a * b + a * b)) := by
          rw [m24_sq_sub_expand b a, m24_four_mul_mul a b]
      _ = ((sq a + sq b) - (a * b + a * b)) + ((a * b + a * b) + (a * b + a * b)) := by
          rw [add_comm (sq b) (sq a), mul_comm b a]
      _ = (((sq a + sq b) - (a * b + a * b)) + (a * b + a * b)) + (a * b + a * b) :=
          (add_assoc _ _ _).symm
      _ = (sq a + sq b) + (a * b + a * b) := by rw [sub_add_cancel]
      _ = sq (a + b) := (m24_sq_add_expand a b).symm
  rw [← h_sum, add_sub_cancel]

/-- **Theorem 27.12 (`emergent_jacobi_maximum_power_transfer`)**:
    Jacobi's Maximum Power Transfer & Exact Reflection-Mismatch Identity!
    For a Thevenin source `v_L = V_oc - R_s * i_L` driving load `v_L = R_L * i_L`
    (`0 < R_s`, `0 ≤ R_L`):
    1. Unique load current: `i_L = V_oc / (R_s + R_L)`,
    2. Exact reflection-mismatch identity:
       `sq V_oc / (4 * R_s) - v_L * i_L = (sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L))`,
    3. Unconditional maximum power bound: `v_L * i_L ≤ sq V_oc / (4 * R_s)`,
    4. Strict sub-optimality on impedance mismatch: `V_oc ≠ 0 ∧ R_L ≠ R_s → v_L * i_L < sq V_oc / (4 * R_s)`,
    5. Exact peak attainment at conjugate/resistive match: `R_L = R_s → v_L * i_L = sq V_oc / (4 * R_s)`. -/
theorem emergent_jacobi_maximum_power_transfer
    {V_oc R_s R_L v_L i_L : F}
    (hRs : (0 : F) < R_s)
    (hRL : (0 : F) ≤ R_L)
    (h_thev : v_L = V_oc - R_s * i_L)
    (h_load : v_L = R_L * i_L) :
    (i_L = V_oc / (R_s + R_L)) ∧
    (sq V_oc / (4 * R_s) - v_L * i_L =
       (sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L))) ∧
    (v_L * i_L ≤ sq V_oc / (4 * R_s)) ∧
    ((V_oc ≠ 0 ∧ R_L ≠ R_s) → v_L * i_L < sq V_oc / (4 * R_s)) ∧
    (R_L = R_s → v_L * i_L = sq V_oc / (4 * R_s)) := by
  have hsum_pos : (0 : F) < R_s + R_L := add_pos_of_pos_of_nonneg hRs hRL
  have hsum_ne : R_s + R_L ≠ 0 := ne_of_gt hsum_pos
  have h_mul_i : (R_s + R_L) * i_L = V_oc := by
    calc (R_s + R_L) * i_L
      _ = R_s * i_L + R_L * i_L := add_mul R_s R_L i_L
      _ = (V_oc - R_s * i_L) + R_s * i_L := by
          rw [← h_load, h_thev, add_comm (R_s * i_L) (V_oc - R_s * i_L)]
      _ = V_oc := sub_add_cancel V_oc (R_s * i_L)
  have hi_eq : i_L = V_oc / (R_s + R_L) :=
    (eq_div_iff_mul_eq hsum_ne).mpr h_mul_i
  have h4Rs_pos : (0 : F) < 4 * R_s := OrderedField.mul_pos four_pos hRs
  have h4Rs_ne : 4 * R_s ≠ 0 := ne_of_gt h4Rs_pos
  have hsq_sum_pos : (0 : F) < sq (R_s + R_L) := sq_pos_of_ne_zero hsum_ne
  have hD_pos : (0 : F) < (4 * R_s) * sq (R_s + R_L) :=
    OrderedField.mul_pos h4Rs_pos hsq_sum_pos
  have hD_ne : (4 * R_s) * sq (R_s + R_L) ≠ 0 := ne_of_gt hD_pos
  have h_sq_Voc : sq i_L * sq (R_s + R_L) = sq V_oc := by
    unfold sq
    calc (i_L * i_L) * ((R_s + R_L) * (R_s + R_L))
      _ = (i_L * (R_s + R_L)) * (i_L * (R_s + R_L)) :=
          mul_mul_mul_comm i_L i_L (R_s + R_L) (R_s + R_L)
      _ = V_oc * V_oc := by rw [mul_comm i_L (R_s + R_L), h_mul_i]
  have h_ident :
      sq V_oc / (4 * R_s) - v_L * i_L =
        (sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L)) := by
    apply eq_of_mul_right_cancel hD_ne
    have h_rhs :
        ((sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L))) *
          ((4 * R_s) * sq (R_s + R_L)) =
          sq V_oc * sq (R_L - R_s) :=
      div_mul_cancel _ hD_ne
    have h_term1 :
        (sq V_oc / (4 * R_s)) * ((4 * R_s) * sq (R_s + R_L)) =
          sq V_oc * sq (R_s + R_L) := by
      rw [← mul_assoc (sq V_oc / (4 * R_s)) (4 * R_s) (sq (R_s + R_L)),
          div_mul_cancel (sq V_oc) h4Rs_ne]
    have h_term2 :
        (v_L * i_L) * ((4 * R_s) * sq (R_s + R_L)) =
          sq V_oc * ((4 * R_s) * R_L) := by
      have hv_i : v_L * i_L = R_L * sq i_L := by
        unfold sq
        rw [h_load, mul_assoc]
      calc (v_L * i_L) * ((4 * R_s) * sq (R_s + R_L))
        _ = (R_L * sq i_L) * ((4 * R_s) * sq (R_s + R_L)) := by rw [hv_i]
        _ = (R_L * (4 * R_s)) * (sq i_L * sq (R_s + R_L)) :=
            mul_mul_mul_comm R_L (sq i_L) (4 * R_s) (sq (R_s + R_L))
        _ = (R_L * (4 * R_s)) * sq V_oc := by rw [h_sq_Voc]
        _ = sq V_oc * ((4 * R_s) * R_L) := by
            rw [mul_comm (R_L * (4 * R_s)) (sq V_oc), mul_comm R_L (4 * R_s)]
    calc (sq V_oc / (4 * R_s) - v_L * i_L) * ((4 * R_s) * sq (R_s + R_L))
      _ = (sq V_oc / (4 * R_s)) * ((4 * R_s) * sq (R_s + R_L)) -
          (v_L * i_L) * ((4 * R_s) * sq (R_s + R_L)) := sub_mul _ _ _
      _ = sq V_oc * sq (R_s + R_L) - sq V_oc * ((4 * R_s) * R_L) := by
          rw [h_term1, h_term2]
      _ = sq V_oc * (sq (R_s + R_L) - (4 * R_s) * R_L) := (mul_sub _ _ _).symm
      _ = sq V_oc * sq (R_L - R_s) := by rw [m24_four_ab_identity R_s R_L]
      _ = ((sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L))) *
            ((4 * R_s) * sq (R_s + R_L)) := h_rhs.symm
  have h_le : v_L * i_L ≤ sq V_oc / (4 * R_s) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_ident, div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (sq_nonneg V_oc) (sq_nonneg (R_L - R_s)))
      (le_of_lt (inv_pos hD_pos))
  have h_lt : (V_oc ≠ 0 ∧ R_L ≠ R_s) → v_L * i_L < sq V_oc / (4 * R_s) := by
    intro hne
    apply lt_of_sub_pos
    rw [h_ident]
    have hdiff_ne : R_L - R_s ≠ 0 := fun h0 => hne.2 (sub_eq_zero_iff.mp h0)
    have hnum_pos : (0 : F) < sq V_oc * sq (R_L - R_s) :=
      OrderedField.mul_pos (sq_pos_of_ne_zero hne.1) (sq_pos_of_ne_zero hdiff_ne)
    exact div_pos hnum_pos hD_pos
  have h_match : R_L = R_s → v_L * i_L = sq V_oc / (4 * R_s) := by
    intro h_eq
    apply Eq.symm
    apply sub_eq_zero_iff.mp
    rw [h_ident, h_eq, sub_self]
    unfold sq
    rw [mul_zero, mul_zero, div_eq_mul_inv, zero_mul]
  exact ⟨hi_eq, h_ident, h_le, h_lt, h_match⟩

/-- **Theorem 27.13 (`emergent_jacobi_efficiency_fifty_percent_law`)**:
    Jacobi's Power-vs-Efficiency Dilemma:
    1. Exact source power split: `V_oc * i_L = R_s * sq i_L + v_L * i_L` (internal Joule loss + load power),
    2. At maximum power transfer (`R_L = R_s`), internal source loss equals delivered load power
       (`R_s * sq i_L = v_L * i_L`, i.e., `V_oc * i_L = 2 * (v_L * i_L)`, exact 50% efficiency),
    3. For any active source (`V_oc ≠ 0`), load power strictly exceeds internal source loss (> 50% efficiency)
       if and only if `R_s < R_L` (light loading, which by Theorem 27.12 strictly sacrifices peak power!). -/
theorem emergent_jacobi_efficiency_fifty_percent_law
    {V_oc R_s R_L v_L i_L : F}
    (hRs : (0 : F) < R_s)
    (hRL : (0 : F) ≤ R_L)
    (h_thev : v_L = V_oc - R_s * i_L)
    (h_load : v_L = R_L * i_L) :
    (V_oc * i_L = R_s * sq i_L + v_L * i_L) ∧
    (R_L = R_s → V_oc * i_L = 2 * (v_L * i_L)) ∧
    (V_oc ≠ 0 → (R_s * sq i_L < v_L * i_L ↔ R_s < R_L)) := by
  have h_split : V_oc * i_L = R_s * sq i_L + v_L * i_L := by
    have hVoc : V_oc = v_L + R_s * i_L := by
      rw [h_thev, sub_add_cancel]
    calc V_oc * i_L
      _ = (v_L + R_s * i_L) * i_L := by rw [hVoc]
      _ = v_L * i_L + (R_s * i_L) * i_L := add_mul v_L (R_s * i_L) i_L
      _ = R_s * sq i_L + v_L * i_L := by
          unfold sq
          rw [mul_assoc R_s i_L i_L, add_comm (v_L * i_L) (R_s * (i_L * i_L))]
  have hv_i : v_L * i_L = R_L * sq i_L := by
    unfold sq
    rw [h_load, mul_assoc]
  have h_fifty : R_L = R_s → V_oc * i_L = 2 * (v_L * i_L) := by
    intro h_eq
    rw [h_split, hv_i, h_eq]
    show R_s * sq i_L + R_s * sq i_L = (1 + 1) * (R_s * sq i_L)
    rw [add_mul, one_mul]
  have h_eff : V_oc ≠ 0 → (R_s * sq i_L < v_L * i_L ↔ R_s < R_L) := by
    intro hVoc_ne
    have hi_eq := (emergent_jacobi_maximum_power_transfer hRs hRL h_thev h_load).1
    have hsum_ne : R_s + R_L ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hRs hRL)
    have hi_ne : i_L ≠ 0 := by
      intro hi0
      have hmul : (R_s + R_L) * i_L = V_oc :=
        (eq_div_iff_mul_eq hsum_ne).mp hi_eq
      rw [hi0, mul_zero] at hmul
      exact hVoc_ne hmul.symm
    have hsq_pos : (0 : F) < sq i_L := sq_pos_of_ne_zero hi_ne
    rw [hv_i]
    constructor
    · intro hlt
      have hdiff : (0 : F) < (R_L - R_s) * sq i_L := by
        rw [sub_mul]
        exact sub_pos_of_lt hlt
      have hinv_pos : (0 : F) < inv (sq i_L) := inv_pos hsq_pos
      have hm := OrderedField.mul_pos hdiff hinv_pos
      rw [mul_assoc, mul_inv_cancel (ne_of_gt hsq_pos), mul_one] at hm
      exact lt_of_sub_pos hm
    · intro hlt
      exact mul_lt_mul_of_pos_right hlt hsq_pos
  exact ⟨h_split, h_fifty, h_eff⟩

end VariationalReciprocityAndRayleighModule
