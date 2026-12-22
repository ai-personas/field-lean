/-! ## Module 15: Ferromagnetic Hysteresis, Barkhausen Dry-Friction Play Operator, & Closed-Cycle Loop Area -/

section FerromagneticHysteresisModule

variable {F : Type u} [OrderedField F]

/-- Decidable maximum over `OrderedField F` (constructive via `[DecidableRel]`, zero `Classical.choice`). -/
def maxF [DecidableRel (fun a b : F => a < b)] (a b : F) : F :=
  if a < b then b else a

/-- Decidable minimum over `OrderedField F` (constructive via `[DecidableRel]`, zero `Classical.choice`). -/
def minF [DecidableRel (fun a b : F => a < b)] (a b : F) : F :=
  if b < a then b else a

/-- Decidable absolute value over `OrderedField F` (constructive via `[DecidableRel]`, zero `Classical.choice`). -/
def absF [DecidableRel (fun a b : F => a < b)] (a : F) : F :=
  if a < 0 then -a else a

/-- Operational dry-friction Barkhausen domain-wall pinning **Play Operator**:
    `z₁ = max(i₁ - I_c, min(i₁ + I_c, z₀))`. -/
def playStep [DecidableRel (fun a b : F => a < b)] (Ic i1 z0 : F) : F :=
  maxF (i1 - Ic) (minF (i1 + Ic) z0)

theorem hyst_sub_nonneg_iff {a b : F} : (0 : F) ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    cases (le_iff_lt_or_eq 0 (b - a)).mp h with
    | inl hlt => exact le_of_lt (lt_of_sub_pos hlt)
    | inr heq =>
      have hba : b = a := sub_eq_zero_iff.mp heq.symm
      rw [hba]
      exact le_refl a
  · intro h
    cases (le_iff_lt_or_eq a b).mp h with
    | inl hlt => exact le_of_lt (sub_pos_of_lt hlt)
    | inr heq =>
      rw [heq, sub_self]
      exact le_refl 0

theorem hyst_le_trans {a b c : F} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  apply hyst_sub_nonneg_iff.mp
  rw [← sub_add_sub_cancel c b a]
  exact add_nonneg (hyst_sub_nonneg_iff.mpr hbc) (hyst_sub_nonneg_iff.mpr hab)

theorem hyst_le_antisymm {a b : F} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inr heq => exact heq
  | inl hab_lt =>
    cases (le_iff_lt_or_eq b a).mp hba with
    | inr heq => exact heq.symm
    | inl hba_lt =>
      exact False.elim (OrderedField.lt_irrefl a (OrderedField.lt_trans hab_lt hba_lt))

theorem hyst_not_lt_iff_le {a b : F} : ¬ (a < b) ↔ b ≤ a := by
  constructor
  · intro hnot
    cases OrderedField.lt_trichotomy a b with
    | inl hlt => exact False.elim (hnot hlt)
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [heq]
        exact le_refl b
      | inr hgt => exact le_of_lt hgt
  · intro hle hlt
    cases (le_iff_lt_or_eq b a).mp hle with
    | inl hgt => exact OrderedField.lt_irrefl a (OrderedField.lt_trans hlt hgt)
    | inr heq =>
      rw [heq] at hlt
      exact OrderedField.lt_irrefl a hlt

theorem hyst_add_le_add {a b c d : F} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  apply hyst_sub_nonneg_iff.mp
  rw [← sub_add_sub_comm b a d c]
  exact add_nonneg (hyst_sub_nonneg_iff.mpr hab) (hyst_sub_nonneg_iff.mpr hcd)

theorem hyst_neg_le_neg {a b : F} (hab : a ≤ b) : -b ≤ -a := by
  apply hyst_sub_nonneg_iff.mp
  have hid : (-a) - (-b) = b - a := by
    rw [sub_eq_add_neg (-a) (-b), neg_neg, add_comm (-a) b, ← sub_eq_add_neg]
  rw [hid]
  exact hyst_sub_nonneg_iff.mpr hab

theorem hyst_le_maxF_left [DecidableRel (fun a b : F => a < b)] (a b : F) : a ≤ maxF a b := by
  unfold maxF
  by_cases h : a < b
  · rw [if_pos h]
    exact le_of_lt h
  · rw [if_neg h]
    exact le_refl a

theorem hyst_le_maxF_right [DecidableRel (fun a b : F => a < b)] (a b : F) : b ≤ maxF a b := by
  unfold maxF
  by_cases h : a < b
  · rw [if_pos h]
    exact le_refl b
  · rw [if_neg h]
    exact hyst_not_lt_iff_le.mp h

theorem hyst_maxF_le [DecidableRel (fun a b : F => a < b)] {a b c : F}
    (ha : a ≤ c) (hb : b ≤ c) : maxF a b ≤ c := by
  unfold maxF
  by_cases h : a < b
  · rw [if_pos h]
    exact hb
  · rw [if_neg h]
    exact ha

theorem hyst_minF_le_left [DecidableRel (fun a b : F => a < b)] (a b : F) : minF a b ≤ a := by
  unfold minF
  by_cases h : b < a
  · rw [if_pos h]
    exact le_of_lt h
  · rw [if_neg h]
    exact le_refl a

theorem hyst_minF_le_right [DecidableRel (fun a b : F => a < b)] (a b : F) : minF a b ≤ b := by
  unfold minF
  by_cases h : b < a
  · rw [if_pos h]
    exact le_refl b
  · rw [if_neg h]
    exact hyst_not_lt_iff_le.mp h

theorem hyst_le_minF [DecidableRel (fun a b : F => a < b)] {c a b : F}
    (ha : c ≤ a) (hb : c ≤ b) : c ≤ minF a b := by
  unfold minF
  by_cases h : b < a
  · rw [if_pos h]
    exact hb
  · rw [if_neg h]
    exact ha

theorem absF_of_nonneg [DecidableRel (fun a b : F => a < b)] {x : F} (hx : (0 : F) ≤ x) :
    absF x = x := by
  unfold absF
  rw [if_neg (hyst_not_lt_iff_le.mpr hx)]

theorem absF_of_nonpos [DecidableRel (fun a b : F => a < b)] {x : F} (hx : x ≤ 0) :
    absF x = -x := by
  unfold absF
  by_cases h : x < 0
  · rw [if_pos h]
  · rw [if_neg h]
    have hx0 : x = 0 := hyst_le_antisymm hx (hyst_not_lt_iff_le.mp h)
    rw [hx0, neg_zero]

theorem absF_nonneg [DecidableRel (fun a b : F => a < b)] (x : F) : (0 : F) ≤ absF x := by
  unfold absF
  by_cases h : x < 0
  · rw [if_pos h]
    exact le_of_lt (neg_pos_of_neg h)
  · rw [if_neg h]
    exact hyst_not_lt_iff_le.mp h

theorem absF_pos_of_ne_zero [DecidableRel (fun a b : F => a < b)] {x : F} (hx : x ≠ 0) :
    (0 : F) < absF x := by
  unfold absF
  by_cases h : x < 0
  · rw [if_pos h]
    exact neg_pos_of_neg h
  · rw [if_neg h]
    cases (le_iff_lt_or_eq 0 x).mp (hyst_not_lt_iff_le.mp h) with
    | inl hgt => exact hgt
    | inr heq => exact False.elim (hx heq.symm)

theorem absF_symm_sub [DecidableRel (fun a b : F => a < b)] (a b : F) :
    absF (a - b) = absF (b - a) := by
  cases OrderedField.lt_trichotomy (a - b) 0 with
  | inl hlt =>
    have hpos : (0 : F) < b - a := by
      rw [← neg_sub a b]
      exact neg_pos_of_neg hlt
    rw [absF_of_nonpos (le_of_lt hlt), absF_of_nonneg (le_of_lt hpos), neg_sub]
  | inr hrest =>
    cases hrest with
    | inl heq =>
      have hab : a = b := sub_eq_zero_iff.mp heq
      rw [hab]
    | inr hgt =>
      have hnonpos : b - a ≤ 0 := by
        have hn : -(b - a) = a - b := neg_sub b a
        have hnn : (0 : F) ≤ -(b - a) := by
          rw [hn]
          exact le_of_lt hgt
        exact nonpos_of_neg_nonneg hnn
      rw [absF_of_nonneg (le_of_lt hgt), absF_of_nonpos hnonpos, neg_sub]

theorem absF_le_iff [DecidableRel (fun a b : F => a < b)] (x c : F) :
    absF x ≤ c ↔ (-c ≤ x ∧ x ≤ c) := by
  constructor
  · intro h
    unfold absF at h
    by_cases hlt : x < 0
    · rw [if_pos hlt] at h
      have h_low : -c ≤ x := by
        have hn := hyst_neg_le_neg h
        rw [neg_neg] at hn
        exact hn
      have h_nx_pos : (0 : F) ≤ -x := le_of_lt (neg_pos_of_neg hlt)
      have h_c_nn : (0 : F) ≤ c := hyst_le_trans h_nx_pos h
      have h_up : x ≤ c := hyst_le_trans (le_of_lt hlt) h_c_nn
      exact ⟨h_low, h_up⟩
    · rw [if_neg hlt] at h
      have hx_nn : (0 : F) ≤ x := hyst_not_lt_iff_le.mp hlt
      have hc_nn : (0 : F) ≤ c := hyst_le_trans hx_nn h
      have h_nc_np : -c ≤ 0 := by
        have hn := hyst_neg_le_neg hc_nn
        rw [neg_zero] at hn
        exact hn
      exact ⟨hyst_le_trans h_nc_np hx_nn, h⟩
  · intro h
    unfold absF
    by_cases hlt : x < 0
    · rw [if_pos hlt]
      have hn := hyst_neg_le_neg h.1
      rw [neg_neg] at hn
      exact hn
    · rw [if_neg hlt]
      exact h.2

/-- **Theorem 15.1 (`playStep_pinning_bound`)**:
    For `0 ≤ Ic`, `z₁ = playStep Ic i₁ z₀` satisfies the Barkhausen defect-pinning threshold
    `-Ic ≤ i₁ - z₁ ∧ i₁ - z₁ ≤ Ic` (and equivalently `absF (i₁ - z₁) ≤ Ic`). -/
theorem playStep_pinning_bound [DecidableRel (fun a b : F => a < b)]
    {Ic : F} (hIc : (0 : F) ≤ Ic) (i1 z0 : F) :
    -Ic ≤ i1 - playStep Ic i1 z0 ∧ i1 - playStep Ic i1 z0 ≤ Ic := by
  have h_neg_le : -Ic ≤ Ic := by
    have hn : -Ic ≤ 0 := by
      have h1 := hyst_neg_le_neg hIc
      rw [neg_zero] at h1
      exact h1
    exact hyst_le_trans hn hIc
  have h_band : i1 - Ic ≤ i1 + Ic := by
    rw [sub_eq_add_neg]
    exact hyst_add_le_add (le_refl i1) h_neg_le
  have hz1_low : i1 - Ic ≤ playStep Ic i1 z0 := by
    unfold playStep
    exact hyst_le_maxF_left (i1 - Ic) (minF (i1 + Ic) z0)
  have hz1_high : playStep Ic i1 z0 ≤ i1 + Ic := by
    unfold playStep
    exact hyst_maxF_le h_band (hyst_minF_le_left (i1 + Ic) z0)
  refine ⟨?_, ?_⟩
  · apply hyst_sub_nonneg_iff.mp
    have hid : (i1 - playStep Ic i1 z0) - (-Ic) = (i1 + Ic) - playStep Ic i1 z0 := by
      rw [sub_eq_add_neg (i1 - playStep Ic i1 z0) (-Ic), neg_neg,
          sub_eq_add_neg i1 (playStep Ic i1 z0),
          add_assoc i1 (-playStep Ic i1 z0) Ic,
          add_comm (-playStep Ic i1 z0) Ic,
          ← add_assoc i1 Ic (-playStep Ic i1 z0),
          ← sub_eq_add_neg (i1 + Ic) (playStep Ic i1 z0)]
    rw [hid]
    exact hyst_sub_nonneg_iff.mpr hz1_high
  · apply hyst_sub_nonneg_iff.mp
    have hid : Ic - (i1 - playStep Ic i1 z0) = playStep Ic i1 z0 - (i1 - Ic) := by
      rw [sub_eq_add_neg Ic (i1 - playStep Ic i1 z0), neg_sub,
          add_comm Ic (playStep Ic i1 z0 - i1),
          sub_eq_add_neg (playStep Ic i1 z0) i1,
          add_assoc (playStep Ic i1 z0) (-i1) Ic,
          add_comm (-i1) Ic, ← sub_eq_add_neg Ic i1, ← neg_sub i1 Ic,
          ← sub_eq_add_neg (playStep Ic i1 z0) (i1 - Ic)]
    rw [hid]
    exact hyst_sub_nonneg_iff.mpr hz1_low

theorem playStep_pinning_abs_bound [DecidableRel (fun a b : F => a < b)]
    {Ic : F} (hIc : (0 : F) ≤ Ic) (i1 z0 : F) :
    absF (i1 - playStep Ic i1 z0) ≤ Ic :=
  (absF_le_iff (i1 - playStep Ic i1 z0) Ic).mpr (playStep_pinning_bound hIc i1 z0)

/-- **Theorem 15.2 (`playStep_mono_current`)**:
    For `0 ≤ Ic` and fixed initial pinned coordinate `z₀`, the Play operator is monotone
    non-decreasing in driving current and its pinning band is well-ordered:
    `i_a ≤ i_b → playStep Ic i_a z₀ ≤ playStep Ic i_b z₀ ∧ i_a - Ic ≤ i_a + Ic`. -/
theorem playStep_mono_current [DecidableRel (fun a b : F => a < b)]
    {Ic : F} (hIc : (0 : F) ≤ Ic) (z0 : F) {i_a i_b : F} (hab : i_a ≤ i_b) :
    playStep Ic i_a z0 ≤ playStep Ic i_b z0 ∧ i_a - Ic ≤ i_a + Ic := by
  have h_band : i_a - Ic ≤ i_a + Ic := by
    apply hyst_sub_nonneg_iff.mp
    have h_diff : (i_a + Ic) - (i_a - Ic) = Ic + Ic := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
          add_add_add_comm i_a Ic (-i_a) Ic, add_neg_cancel, zero_add]
    rw [h_diff]
    have h0 : (0 : F) + (0 : F) = (0 : F) := zero_add 0
    rw [← h0]
    exact hyst_add_le_add hIc hIc
  refine ⟨?_, h_band⟩
  unfold playStep
  have h_low : i_a - Ic ≤ i_b - Ic := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact hyst_add_le_add hab (le_refl (-Ic))
  have h_high : i_a + Ic ≤ i_b + Ic :=
    hyst_add_le_add hab (le_refl Ic)
  have h_min : minF (i_a + Ic) z0 ≤ minF (i_b + Ic) z0 :=
    hyst_le_minF
      (hyst_le_trans (hyst_minF_le_left (i_a + Ic) z0) h_high)
      (hyst_minF_le_right (i_a + Ic) z0)
  exact hyst_maxF_le
    (hyst_le_trans h_low (hyst_le_maxF_left (i_b - Ic) (minF (i_b + Ic) z0)))
    (hyst_le_trans h_min (hyst_le_maxF_right (i_b - Ic) (minF (i_b + Ic) z0)))

/-- Total hysteretic inductor flux linkage `Φ_hyst(i₁; z₀) = Φ_rev(i₁) + L_p * playStep(I_c, i₁, z₀)`. -/
def phiHyst [DecidableRel (fun a b : F => a < b)]
    (Phi_rev : F → F) (Lp Ic : F) (z0 i1 : F) : F :=
  Phi_rev i1 + Lp * playStep Ic i1 z0

/-- **Theorem 15.3 (`phiHyst_strict_mono`)**:
    When `Phi_rev` is strictly monotone (`∀ a b, a < b → Phi_rev a < Phi_rev b`), `0 ≤ Lp`, and
    `0 ≤ Ic`, total hysteretic flux `phiHyst` is strictly monotone in `i₁`, guaranteeing a
    non-vanishing flux denominator `phiHyst i₁ - phiHyst i₀ ≠ 0` whenever `i₁ ≠ i₀`! -/
theorem phiHyst_strict_mono [DecidableRel (fun a b : F => a < b)]
    {Phi_rev : F → F} {Lp Ic : F}
    (h_mono : ∀ a b : F, a < b → Phi_rev a < Phi_rev b)
    (hLp : (0 : F) ≤ Lp) (hIc : (0 : F) ≤ Ic)
    (z0 : F) {i_a i_b : F} (hab : i_a < i_b) :
    phiHyst Phi_rev Lp Ic z0 i_a < phiHyst Phi_rev Lp Ic z0 i_b := by
  apply lt_of_sub_pos
  unfold phiHyst
  have h_split :
      (Phi_rev i_b + Lp * playStep Ic i_b z0) - (Phi_rev i_a + Lp * playStep Ic i_a z0) =
        (Phi_rev i_b - Phi_rev i_a) + Lp * (playStep Ic i_b z0 - playStep Ic i_a z0) := by
    rw [← sub_add_sub_comm, ← mul_sub]
  rw [h_split]
  have h_rev_pos : (0 : F) < Phi_rev i_b - Phi_rev i_a :=
    sub_pos_of_lt (h_mono i_a i_b hab)
  have h_play_nn : (0 : F) ≤ playStep Ic i_b z0 - playStep Ic i_a z0 :=
    hyst_sub_nonneg_iff.mpr (playStep_mono_current hIc z0 (le_of_lt hab)).1
  exact add_pos_of_pos_of_nonneg h_rev_pos (mul_nonneg hLp h_play_nn)

/-- **Theorem 15.4 (`playStep_coulomb_slip_identity`)**:
    Exact rate-independent variational-inequality / Coulomb dry-friction identity:
    for `0 ≤ Ic` and `z₁ = playStep Ic i₁ z₀`,
    `(i₁ - z₁) * (z₁ - z₀) = Ic * absF (z₁ - z₀)` across all 3 physical regimes
    (sticking `z₁ = z₀`, positive slip `z₁ = i₁ - Ic`, and negative slip `z₁ = i₁ + Ic`)! -/
theorem playStep_coulomb_slip_identity [DecidableRel (fun a b : F => a < b)]
    {Ic : F} (hIc : (0 : F) ≤ Ic) (i1 z0 : F) :
    (i1 - playStep Ic i1 z0) * (playStep Ic i1 z0 - z0) =
      Ic * absF (playStep Ic i1 z0 - z0) := by
  unfold playStep minF
  by_cases h_upper : z0 < i1 + Ic
  · rw [if_pos h_upper]
    unfold maxF
    by_cases h_lower : i1 - Ic < z0
    · -- Case 1: Sticking (`i1 - Ic < z0 < i1 + Ic`, so `z1 = z0`)
      rw [if_pos h_lower, sub_self, mul_zero, absF_of_nonneg (le_refl 0), mul_zero]
    · -- Case 2: Positive slip (`z0 ≤ i1 - Ic`, so `z1 = i1 - Ic`)
      rw [if_neg h_lower]
      have hz_le : z0 ≤ i1 - Ic := hyst_not_lt_iff_le.mp h_lower
      have h_dz_nn : (0 : F) ≤ (i1 - Ic) - z0 := hyst_sub_nonneg_iff.mpr hz_le
      have h_diff_i : i1 - (i1 - Ic) = Ic := by
        rw [sub_eq_add_neg i1 (i1 - Ic), neg_sub,
            add_comm i1 (Ic - i1), sub_add_cancel]
      rw [h_diff_i, absF_of_nonneg h_dz_nn]
  · -- Case 3: Negative slip (`i1 + Ic ≤ z0`, so `minF = i1 + Ic` and `z1 = i1 + Ic`)
    rw [if_neg h_upper]
    have h_neg_le : -Ic ≤ Ic := by
      have hn : -Ic ≤ 0 := by
        have h1 := hyst_neg_le_neg hIc
        rw [neg_zero] at h1
        exact h1
      exact hyst_le_trans hn hIc
    have h_band : i1 - Ic ≤ i1 + Ic := by
      rw [sub_eq_add_neg]
      exact hyst_add_le_add (le_refl i1) h_neg_le
    have h_max_eq : maxF (i1 - Ic) (i1 + Ic) = i1 + Ic := by
      unfold maxF
      by_cases h_lt : i1 - Ic < i1 + Ic
      · rw [if_pos h_lt]
      · rw [if_neg h_lt]
        exact hyst_le_antisymm h_band (hyst_not_lt_iff_le.mp h_lt)
    rw [h_max_eq]
    have h_up_le : i1 + Ic ≤ z0 := hyst_not_lt_iff_le.mp h_upper
    have h_dz_np : (i1 + Ic) - z0 ≤ 0 := by
      have h_nn : (0 : F) ≤ z0 - (i1 + Ic) := hyst_sub_nonneg_iff.mpr h_up_le
      rw [← neg_sub (i1 + Ic) z0] at h_nn
      exact nonpos_of_neg_nonneg h_nn
    have h_diff_i : i1 - (i1 + Ic) = -Ic := by
      rw [sub_eq_add_neg i1 (i1 + Ic), neg_add,
          ← add_assoc i1 (-i1) (-Ic), add_neg_cancel, zero_add]
    rw [h_diff_i, absF_of_nonpos h_dz_np, neg_mul, mul_neg]

theorem barkhausen_dissipation_nonneg [DecidableRel (fun a b : F => a < b)]
    {Lp Ic : F} (hLp : (0 : F) ≤ Lp) (hIc : (0 : F) ≤ Ic) (z0 z1 : F) :
    (0 : F) ≤ Lp * (Ic * absF (z1 - z0)) :=
  mul_nonneg hLp (mul_nonneg hIc (absF_nonneg (z1 - z0)))

theorem barkhausen_dissipation_pos [DecidableRel (fun a b : F => a < b)]
    {Lp Ic i1 z0 : F} (hLp : (0 : F) < Lp) (hIc : (0 : F) < Ic)
    (h_jump : playStep Ic i1 z0 ≠ z0) :
    (0 : F) < Lp * (Ic * absF (playStep Ic i1 z0 - z0)) := by
  have h_sub_ne : playStep Ic i1 z0 - z0 ≠ 0 :=
    fun h0 => h_jump (sub_eq_zero_iff.mp h0)
  exact OrderedField.mul_pos hLp (OrderedField.mul_pos hIc (absF_pos_of_ne_zero h_sub_ne))

/-- **Theorem 15.5 (`barkhausen_dissipation_nonneg_and_pos`)**:
    Barkhausen domain-wall pinning heat `L_p * (I_c * |z₁ - z₀|)` is unconditionally non-negative
    for `0 ≤ Lp, 0 ≤ Ic`, and strictly positive whenever `0 < Lp`, `0 < Ic`, and a Barkhausen
    domain-wall jump occurs (`playStep Ic i₁ z₀ ≠ z₀`). -/
theorem barkhausen_dissipation_nonneg_and_pos [DecidableRel (fun a b : F => a < b)] :
    (∀ {Lp Ic : F}, (0 : F) ≤ Lp → (0 : F) ≤ Ic → ∀ z0 z1 : F,
      (0 : F) ≤ Lp * (Ic * absF (z1 - z0))) ∧
    (∀ {Lp Ic i1 z0 : F}, (0 : F) < Lp → (0 : F) < Ic → playStep Ic i1 z0 ≠ z0 →
      (0 : F) < Lp * (Ic * absF (playStep Ic i1 z0 - z0))) :=
  ⟨fun hLp hIc z0 z1 => barkhausen_dissipation_nonneg hLp hIc z0 z1,
   fun hLp hIc h_jump => barkhausen_dissipation_pos hLp hIc h_jump⟩

/-- Reversible domain + core magnetic stored energy `U_hyst(i, z) = U_rev(i) + (1/2) L_p z²`. -/
def uHyst (U_rev : F → F) (Lp : F) (i z : F) : F :=
  U_rev i + (Lp * sq z) / 2

/-- Irreversible Barkhausen domain-wall pinning heat `Q_Barkhausen(z₀, z₁) = L_p * (I_c * |z₁ - z₀|)`. -/
def qBarkhausen [DecidableRel (fun a b : F => a < b)] (Lp Ic z0 z1 : F) : F :=
  Lp * (Ic * absF (z1 - z0))

/-- Effective hysteretic secant current `iBarHyst` over `[DecidableEq F]` for a step from `(i₀, z₀)`
    to `(i₁, z₁ = playStep Ic i₁ z₀)`. -/
def iBarHyst [DecidableRel (fun a b : F => a < b)] [DecidableEq F]
    (Phi_rev U_rev : F → F) (Lp Ic z0 i0 i1 : F) : F :=
  let z1 := playStep Ic i1 z0
  if i1 = i0 then i0
  else
    (((U_rev i1 - U_rev i0) + ((Lp * sq z1) / 2 - (Lp * sq z0) / 2)) + qBarkhausen Lp Ic z0 z1) /
      (phiHyst Phi_rev Lp Ic z0 i1 - (Phi_rev i0 + Lp * z0))

/-- **Theorem 15.6a (`playStep_sticking_at_init`)**:
    Whenever the initial state `(i₀, z₀)` lies within the pinned defect threshold
    (`-Ic ≤ i₀ - z₀ ∧ i₀ - z₀ ≤ Ic`), evaluating `playStep` at `i₀` leaves `z₀` stationary:
    `playStep Ic i₀ z₀ = z₀`. -/
theorem playStep_sticking_at_init [DecidableRel (fun a b : F => a < b)]
    {Ic i0 z0 : F} (h_pin : -Ic ≤ i0 - z0 ∧ i0 - z0 ≤ Ic) :
    playStep Ic i0 z0 = z0 := by
  have hz_up : z0 ≤ i0 + Ic := by
    apply hyst_sub_nonneg_iff.mp
    have hid : (i0 + Ic) - z0 = (i0 - z0) - (-Ic) := by
      rw [sub_eq_add_neg (i0 - z0) (-Ic), neg_neg,
          sub_eq_add_neg i0 z0,
          add_assoc i0 (-z0) Ic, add_comm (-z0) Ic,
          ← add_assoc i0 Ic (-z0), ← sub_eq_add_neg (i0 + Ic) z0]
    rw [hid]
    exact hyst_sub_nonneg_iff.mpr h_pin.1
  have hz_low : i0 - Ic ≤ z0 := by
    apply hyst_sub_nonneg_iff.mp
    have hid : z0 - (i0 - Ic) = Ic - (i0 - z0) := by
      rw [sub_eq_add_neg Ic (i0 - z0), neg_sub,
          add_comm Ic (z0 - i0), sub_eq_add_neg z0 i0,
          add_assoc z0 (-i0) Ic, add_comm (-i0) Ic,
          ← sub_eq_add_neg Ic i0, ← neg_sub i0 Ic,
          ← sub_eq_add_neg z0 (i0 - Ic)]
    rw [hid]
    exact hyst_sub_nonneg_iff.mpr h_pin.2
  unfold playStep
  have h_min_eq : minF (i0 + Ic) z0 = z0 := by
    unfold minF
    by_cases hlt : z0 < i0 + Ic
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      exact (hyst_le_antisymm hz_up (hyst_not_lt_iff_le.mp hlt)).symm
  rw [h_min_eq]
  unfold maxF
  by_cases hlt : i0 - Ic < z0
  · rw [if_pos hlt]
  · rw [if_neg hlt]
    exact hyst_le_antisymm hz_low (hyst_not_lt_iff_le.mp hlt)

/-- **Theorem 15.6b (`hysteretic_inductor_step_work_identity`)**:
    Given `NonlinearIndLaw Phi_rev U_rev i_rev_bar` with strictly monotone `Phi_rev`, `0 ≤ Lp`,
    `0 ≤ Ic`, and pinned initial state `-Ic ≤ i₀ - z₀ ∧ i₀ - z₀ ≤ Ic`, for every target current
    `i₁ : F` (with `z₁ = playStep Ic i₁ z₀`), the magnetic step work decomposes identically into
    reversible stored-energy change plus non-negative Barkhausen domain-wall pinning heat:
    `iBarHyst i₀ i₁ * ((Phi_rev i₁ + Lp * z₁) - (Phi_rev i₀ + Lp * z₀)) =`
    `(uHyst U_rev Lp i₁ z₁ - uHyst U_rev Lp i₀ z₀) + qBarkhausen Lp Ic z₀ z₁`! -/
theorem hysteretic_inductor_step_work_identity
    [DecidableRel (fun a b : F => a < b)] [DecidableEq F]
    {Phi_rev U_rev : F → F} {i_rev_bar : F → F → F} {Lp Ic i0 z0 : F}
    (h_rev : NonlinearIndLaw Phi_rev U_rev i_rev_bar)
    (h_mono : ∀ a b : F, a < b → Phi_rev a < Phi_rev b)
    (hLp : (0 : F) ≤ Lp) (hIc : (0 : F) ≤ Ic)
    (h_pin0 : -Ic ≤ i0 - z0 ∧ i0 - z0 ≤ Ic) (i1 : F) :
    let z1 := playStep Ic i1 z0
    iBarHyst Phi_rev U_rev Lp Ic z0 i0 i1 *
      ((Phi_rev i1 + Lp * z1) - (Phi_rev i0 + Lp * z0)) =
      (uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1 := by
  intro z1
  have hu_diff :
      uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0 =
        (U_rev i1 - U_rev i0) + ((Lp * sq z1) / 2 - (Lp * sq z0) / 2) := by
    unfold uHyst
    exact (sub_add_sub_comm (U_rev i1) (U_rev i0) ((Lp * sq z1) / 2) ((Lp * sq z0) / 2)).symm
  rw [hu_diff]
  unfold iBarHyst
  by_cases h_eq : i1 = i0
  · rw [if_pos h_eq]
    have hz10 : z1 = z0 := by
      show playStep Ic i1 z0 = z0
      rw [h_eq]
      exact playStep_sticking_at_init h_pin0
    have h_rev0 : U_rev i1 - U_rev i0 = 0 := by
      rw [← h_rev.secant_eq i0 i1, h_eq, sub_self, mul_zero]
    rw [h_rev0, hz10, h_eq, sub_self, mul_zero, sub_self, add_zero, zero_add]
    unfold qBarkhausen
    rw [sub_self, absF_of_nonneg (le_refl 0), mul_zero, mul_zero]
  · rw [if_neg h_eq]
    have h_phi0 : Phi_rev i0 + Lp * z0 = phiHyst Phi_rev Lp Ic z0 i0 := by
      unfold phiHyst
      rw [playStep_sticking_at_init h_pin0]
    have h_phi1 : Phi_rev i1 + Lp * z1 = phiHyst Phi_rev Lp Ic z0 i1 := rfl
    have h_denom_ne :
        phiHyst Phi_rev Lp Ic z0 i1 - (Phi_rev i0 + Lp * z0) ≠ 0 := by
      rw [h_phi0]
      cases OrderedField.lt_trichotomy i0 i1 with
      | inl hlt =>
        exact ne_of_gt (sub_pos_of_lt (phiHyst_strict_mono h_mono hLp hIc z0 hlt))
      | inr hrest =>
        cases hrest with
        | inl heq => exact False.elim (h_eq heq.symm)
        | inr hgt =>
          intro hzero
          have hlt_phi := phiHyst_strict_mono h_mono hLp hIc z0 hgt
          have heq_phi := sub_eq_zero_iff.mp hzero
          rw [heq_phi] at hlt_phi
          exact OrderedField.lt_irrefl _ hlt_phi
    rw [h_phi1]
    exact div_mul_cancel _ h_denom_ne

/-- Variational secant-midpoint decomposition of hysteretic magnetic step work via Theorem 15.4:
    `(uHyst i₁ z₁ - uHyst i₀ z₀) + qBarkhausen z₀ z₁ =`
    `i_rev_bar i₀ i₁ * (Phi_rev i₁ - Phi_rev i₀) + ((i₁ - z₁) + (z₁ + z₀) / 2) * (Lp * (z₁ - z₀))`. -/
theorem hysteretic_step_work_variational_decomp [DecidableRel (fun a b : F => a < b)]
    {Phi_rev U_rev : F → F} {i_rev_bar : F → F → F} {Lp Ic : F}
    (h_rev : NonlinearIndLaw Phi_rev U_rev i_rev_bar)
    (hIc : (0 : F) ≤ Ic) (i0 z0 i1 : F) :
    let z1 := playStep Ic i1 z0
    (uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1 =
      i_rev_bar i0 i1 * (Phi_rev i1 - Phi_rev i0) +
        ((i1 - z1) + (z1 + z0) / 2) * (Lp * (z1 - z0)) := by
  intro z1
  have hu_diff :
      uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0 =
        (U_rev i1 - U_rev i0) + ((Lp * sq z1) / 2 - (Lp * sq z0) / 2) := by
    unfold uHyst
    exact (sub_add_sub_comm (U_rev i1) (U_rev i0) ((Lp * sq z1) / 2) ((Lp * sq z0) / 2)).symm
  rw [hu_diff]
  unfold qBarkhausen
  rw [← h_rev.secant_eq i0 i1,
      midpoint_quadratic_diff Lp z1 z0,
      ← playStep_coulomb_slip_identity hIc i1 z0]
  have h_pin_term :
      (Lp * (z1 - z0) * ((z1 + z0) / 2)) + Lp * ((i1 - z1) * (z1 - z0)) =
        ((i1 - z1) + (z1 + z0) / 2) * (Lp * (z1 - z0)) := by
    calc (Lp * (z1 - z0) * ((z1 + z0) / 2)) + Lp * ((i1 - z1) * (z1 - z0))
      _ = ((z1 + z0) / 2) * (Lp * (z1 - z0)) + (i1 - z1) * (Lp * (z1 - z0)) := by
          rw [mul_comm (Lp * (z1 - z0)) ((z1 + z0) / 2),
              ← mul_assoc Lp (i1 - z1) (z1 - z0),
              mul_comm Lp (i1 - z1),
              mul_assoc (i1 - z1) Lp (z1 - z0)]
      _ = ((i1 - z1) + (z1 + z0) / 2) * (Lp * (z1 - z0)) := by
          rw [add_comm (((z1 + z0) / 2) * _) ((i1 - z1) * _), ← add_mul]
  rw [add_assoc (i_rev_bar i0 i1 * (Phi_rev i1 - Phi_rev i0)), h_pin_term]

/-- **Theorem 15.7 (`hysteresis_closed_cycle_area_pos`)**:
    Over any 2-step closed cycle `(i₀, z₀) → (i₁, z₁) → (i₀, z₀)` returning to `(i₀, z₀)` where
    at least one Barkhausen domain-wall jump occurred (`z₁ ≠ z₀`, `0 < Lp`, `0 < Ic`):
    1. Net reversible magnetic energy change vanishes identically
       (`uHyst i₀ z₀ - uHyst i₀ z₀ = 0` and
        `(uHyst i₁ z₁ - uHyst i₀ z₀) + (uHyst i₀ z₀ - uHyst i₁ z₁) = 0`), and
    2. Net closed-cycle magnetic work / B-H loop area is strictly positive:
       `0 < qBarkhausen Lp Ic z₀ z₁ + qBarkhausen Lp Ic z₁ z₀`! -/
theorem hysteresis_closed_cycle_area_pos [DecidableRel (fun a b : F => a < b)]
    (U_rev : F → F) {Lp Ic : F} (hLp : (0 : F) < Lp) (hIc : (0 : F) < Ic)
    (i0 z0 i1 z1 : F) (h_jump : z1 ≠ z0) :
    (uHyst U_rev Lp i0 z0 - uHyst U_rev Lp i0 z0 = 0 ∧
     (uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) +
       (uHyst U_rev Lp i0 z0 - uHyst U_rev Lp i1 z1) = 0) ∧
    (0 : F) < qBarkhausen Lp Ic z0 z1 + qBarkhausen Lp Ic z1 z0 := by
  refine ⟨⟨sub_self _, ?_⟩, ?_⟩
  · rw [sub_add_sub_cancel, sub_self]
  · unfold qBarkhausen
    have h_dz_ne : z1 - z0 ≠ 0 := fun h0 => h_jump (sub_eq_zero_iff.mp h0)
    have h_q1 : (0 : F) < Lp * (Ic * absF (z1 - z0)) :=
      OrderedField.mul_pos hLp (OrderedField.mul_pos hIc (absF_pos_of_ne_zero h_dz_ne))
    have h_q2 : (0 : F) < Lp * (Ic * absF (z0 - z1)) := by
      rw [absF_symm_sub z0 z1]
      exact h_q1
    exact add_pos h_q1 h_q2

/-- Exact 2-step closed-loop magnetic work theorem combining Theorems 15.1, 15.6, and 15.7:
    over `(i₀, z₀) → (i₁, z₁ = playStep Ic i₁ z₀) → (i₀, z₀ = playStep Ic i₀ z₁)` with `z₁ ≠ z₀`,
    total magnetic work `W₁ + W₂` equals `qBarkhausen Lp Ic z₀ z₁ + qBarkhausen Lp Ic z₁ z₀ > 0`! -/
theorem hysteresis_two_step_closed_cycle_work_pos
    [DecidableRel (fun a b : F => a < b)] [DecidableEq F]
    {Phi_rev U_rev : F → F} {i_rev_bar : F → F → F} {Lp Ic i0 z0 i1 : F}
    (h_rev : NonlinearIndLaw Phi_rev U_rev i_rev_bar)
    (h_mono : ∀ a b : F, a < b → Phi_rev a < Phi_rev b)
    (hLp : (0 : F) < Lp) (hIc : (0 : F) < Ic)
    (h_pin0 : -Ic ≤ i0 - z0 ∧ i0 - z0 ≤ Ic)
    (h_return : playStep Ic i0 (playStep Ic i1 z0) = z0)
    (h_jump : playStep Ic i1 z0 ≠ z0) :
    let z1 := playStep Ic i1 z0
    let W1 := iBarHyst Phi_rev U_rev Lp Ic z0 i0 i1 *
                ((Phi_rev i1 + Lp * z1) - (Phi_rev i0 + Lp * z0))
    let W2 := iBarHyst Phi_rev U_rev Lp Ic z1 i1 i0 *
                ((Phi_rev i0 + Lp * z0) - (Phi_rev i1 + Lp * z1))
    W1 + W2 = qBarkhausen Lp Ic z0 z1 + qBarkhausen Lp Ic z1 z0 ∧
    (0 : F) < W1 + W2 := by
  intro z1 W1 W2
  have hW1 : W1 = (uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1 :=
    hysteretic_inductor_step_work_identity h_rev h_mono (le_of_lt hLp) (le_of_lt hIc) h_pin0 i1
  have h_pin1 : -Ic ≤ i1 - z1 ∧ i1 - z1 ≤ Ic :=
    playStep_pinning_bound (le_of_lt hIc) i1 z0
  have hW2_raw :=
    hysteretic_inductor_step_work_identity h_rev h_mono (le_of_lt hLp) (le_of_lt hIc) h_pin1 i0
  dsimp only at hW2_raw
  rw [h_return] at hW2_raw
  have hW2 : W2 = (uHyst U_rev Lp i0 z0 - uHyst U_rev Lp i1 z1) + qBarkhausen Lp Ic z1 z0 :=
    hW2_raw
  have h_cyc := hysteresis_closed_cycle_area_pos U_rev hLp hIc i0 z0 i1 z1 h_jump
  have h_sum : W1 + W2 = qBarkhausen Lp Ic z0 z1 + qBarkhausen Lp Ic z1 z0 := by
    rw [hW1, hW2, add_add_add_comm, h_cyc.1.2, zero_add]
  refine ⟨h_sum, ?_⟩
  rw [h_sum]
  exact h_cyc.2

/-- N-step generalization of Theorem 15.7: over any `N + 1`-step closed trajectory
    `(i(0), z(0)) → … → (i(N+1), z(N+1)) = (i(0), z(0))` containing at least one Barkhausen jump
    `z(k₀ + 1) ≠ z(k₀)` (`k₀ : Fin (N + 1)`), net reversible energy change is `0` and cumulative
    closed-cycle Barkhausen B-H loop dissipation is strictly positive! -/
theorem hysteresis_n_step_closed_cycle_area_pos [DecidableRel (fun a b : F => a < b)]
    (U_rev : F → F) {Lp Ic : F} (hLp : (0 : F) < Lp) (hIc : (0 : F) < Ic)
    {N : Nat} (i_traj z_traj : Nat → F)
    (h_closed_i : i_traj (N + 1) = i_traj 0)
    (h_closed_z : z_traj (N + 1) = z_traj 0)
    (k0 : Fin (N + 1)) (h_jump : z_traj (k0.val + 1) ≠ z_traj k0.val) :
    uHyst U_rev Lp (i_traj (N + 1)) (z_traj (N + 1)) -
      uHyst U_rev Lp (i_traj 0) (z_traj 0) = 0 ∧
    (0 : F) < finSum (N + 1) (fun k => qBarkhausen Lp Ic (z_traj k.val) (z_traj (k.val + 1))) := by
  refine ⟨?_, ?_⟩
  · rw [h_closed_i, h_closed_z, sub_self]
  · exact finSum_pos_of_pos_at (N + 1)
      (fun k => qBarkhausen Lp Ic (z_traj k.val) (z_traj (k.val + 1)))
      (fun k => barkhausen_dissipation_nonneg (le_of_lt hLp) (le_of_lt hIc) _ _)
      k0
      (OrderedField.mul_pos hLp
        (OrderedField.mul_pos hIc
          (absF_pos_of_ne_zero (fun h0 => h_jump (sub_eq_zero_iff.mp h0)))))

end FerromagneticHysteresisModule


section ExtraFrontierOrdHelpers
variable {F : Type u} [OrderedField F]
theorem add_sub_assoc (a b c : F) : a + (b - c) = (a + b) - c := by
  rw [sub_eq_add_neg b c, ← add_assoc a b (-c), ← sub_eq_add_neg (a + b) c]

abbrev mul_mul_mul_comm_ord := @mul_mul_mul_comm

theorem four_term_expand_ord (a b c d : F) :
    (a + b) * (c + d) = (a * c + a * d) + (b * c + b * d) := by
  rw [add_mul, mul_add, mul_add]
end ExtraFrontierOrdHelpers
