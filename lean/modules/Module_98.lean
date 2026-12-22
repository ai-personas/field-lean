/-! ## Module 98: Exact Discrete Hodge–Helmholtz `G`-Weighted Graph Cohomology, Cut-Space / Cycle-Space Orthogonality, & Ronald Foster's Universal Topological Effective-Resistance Sum Theorem (`∑ G_e R_eff(e) = V - 1`) (`Init`-Only, Zero `Classical.choice`) -/

section HodgeHelmholtzGraphCohomologyCutspaceCyclespaceAndFosterTraceIdentityModule

variable {F : Type u} [OrderedField F]

/-! ### Part 1: Natural-Number Field Embedding, Fraction Algebra, & Constructive Finite-Sum Positivity -/

/-- Canonical embedding of natural numbers `n : Nat` into any `OrderedField F`:
    `m98_natToF 0 = 0` and `m98_natToF (n + 1) = m98_natToF n + 1`. -/
def m98_natToF : Nat → F
  | 0 => 0
  | n + 1 => m98_natToF n + 1

/-- **Theorem 98.1 (`m98_natToF_add`)**: Homomorphism of `m98_natToF` over natural addition `a + b`. -/
theorem m98_natToF_add (a : Nat) : ∀ (b : Nat),
    m98_natToF (a + b) = (m98_natToF a : F) + m98_natToF b
  | 0 => (add_zero (m98_natToF a)).symm
  | b + 1 => by
    show m98_natToF (a + b) + 1 = m98_natToF a + (m98_natToF b + 1)
    rw [m98_natToF_add a b, add_assoc]

/-- **Theorem 98.2 (`m98_natToF_mul`)**: Homomorphism of `m98_natToF` over natural multiplication `a * b`. -/
theorem m98_natToF_mul (a : Nat) : ∀ (b : Nat),
    m98_natToF (a * b) = (m98_natToF a : F) * m98_natToF b
  | 0 => (mul_zero (m98_natToF a)).symm
  | b + 1 => by
    show m98_natToF (a * b + a) = m98_natToF a * (m98_natToF b + 1)
    rw [m98_natToF_add (a * b) a, m98_natToF_mul a b, mul_add, mul_one]

/-- **Theorem 98.3 (`m98_natToF_pos_of_succ`)**: Strictly positive field embedding `0 < m98_natToF (n + 1)`. -/
theorem m98_natToF_pos_of_succ : ∀ (n : Nat), (0 : F) < m98_natToF (n + 1)
  | 0 => by
    show (0 : F) < 0 + 1
    rw [zero_add]
    exact OrderedField.zero_lt_one
  | n + 1 => add_pos (m98_natToF_pos_of_succ n) OrderedField.zero_lt_one

/-- **Theorem 98.4 (`m98_natToF_succ_sub_one`)**: Predecessor identity `m98_natToF (n + 1) - 1 = m98_natToF n`. -/
theorem m98_natToF_succ_sub_one (n : Nat) :
    (m98_natToF (n + 1) : F) - 1 = m98_natToF n :=
  add_sub_cancel (m98_natToF n) 1

/-- **Theorem 98.5 (`m98_finSum_const_one`)**: Summing `(1 : F)` over `Fin n` equals `m98_natToF n`. -/
theorem m98_finSum_const_one : ∀ (n : Nat),
    finSum n (fun _ => (1 : F)) = m98_natToF n
  | 0 => rfl
  | n + 1 => by
    show finSum n (fun _ => (1 : F)) + 1 = m98_natToF n + 1
    rw [m98_finSum_const_one n]

/-- **Theorem 98.6 (`m98_finSum_const`)**: Summing constant `c` over `Fin n` equals `m98_natToF n * c`. -/
theorem m98_finSum_const : ∀ (n : Nat) (c : F),
    finSum n (fun _ => c) = m98_natToF n * c
  | 0, c => (zero_mul c).symm
  | n + 1, c => by
    show finSum n (fun _ => c) + c = (m98_natToF n + 1) * c
    rw [m98_finSum_const n c, add_mul, one_mul]

/-- **Theorem 98.7 (`m98_finSum_mul_right`)**: Right-distributivity of scalar multiplication across `finSum n`. -/
private theorem m98_finSum_mul_right : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f * c = finSum n (fun i => f i * c)
  | 0, _, c => zero_mul c
  | n + 1, f, c => by
    show (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) * c =
         finSum n (fun i => f (castSuccFin i) * c) + f (lastFin n) * c
    rw [add_mul, m98_finSum_mul_right n]

/-- **Theorem 98.8 (`m98_ite_one_mul`)**: Constructive zero-axiom Kronecker left-indicator collapse
    `(if p then 1 else 0) * x = if p then x else 0` and `(-(if p then 1 else 0)) * x = if p then -x else 0`. -/
theorem m98_ite_one_mul (p : Prop) [inst : Decidable p] (x : F) :
    ((if p then (1 : F) else 0) * x = (if p then x else 0)) ∧
    ((-(if p then (1 : F) else 0)) * x = (if p then -x else 0)) := by
  cases inst with
  | isFalse _ =>
    refine ⟨zero_mul x, ?_⟩
    show (-(0 : F)) * x = 0
    rw [neg_zero, zero_mul]
  | isTrue _ =>
    refine ⟨one_mul x, ?_⟩
    show (-(1 : F)) * x = -x
    rw [neg_mul, one_mul]

/-- **Theorem 98.9 (`m98_finSum_eq_zero_of_nonneg`)**:
    Constructive zero-sum vanishing lemma: if `∀ i, 0 ≤ f i` and `finSum n f = 0`, then `∀ i, f i = 0`
    (zero `Classical.choice`). -/
private theorem m98_finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → F}
    (hf : ∀ i : Fin n, (0 : F) ≤ f i) (hsum : finSum n f = 0) :
    ∀ i : Fin n, f i = 0 := by
  intro i
  cases (le_iff_lt_or_eq 0 (f i)).mp (hf i) with
  | inl hpos =>
    have hsum_pos : (0 : F) < finSum n f := finSum_pos_of_pos_at n f hf i hpos
    rw [hsum] at hsum_pos
    exact False.elim (OrderedField.lt_irrefl 0 hsum_pos)
  | inr heq => exact heq.symm

/-- **Theorem 98.10 (`m98_one_div_div`)**: Reciprocal quotient identity `1 / (a / b) = b / a` for `a ≠ 0, b ≠ 0`. -/
private theorem m98_one_div_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : F) / (a / b) = b / a := by
  have hinv_b : inv b ≠ 0 := by
    intro h0
    have h1 : (1 : F) = 0 := by rw [← inv_mul_cancel hb, h0, zero_mul]
    exact ne_of_gt OrderedField.zero_lt_one h1
  have hab_ne : a / b ≠ 0 := by
    rw [div_eq_mul_inv]
    exact mul_ne_zero ha hinv_b
  apply eq_of_mul_right_cancel hab_ne
  rw [div_mul_cancel 1 hab_ne]
  apply eq_of_mul_right_cancel hb
  rw [one_mul, mul_assoc (b / a) (a / b) b, div_mul_cancel a hb, div_mul_cancel b ha]

/-- **Theorem 98.11 (`m98_div_cancel_common_right`)**: Common-factor cancellation `(a * k) / (b * k) = a / b`. -/
private theorem m98_div_cancel_common_right (a : F) {b k : F} (hb : b ≠ 0) (hk : k ≠ 0) :
    (a * k) / (b * k) = a / b := by
  have hbk : b * k ≠ 0 := mul_ne_zero hb hk
  apply eq_of_mul_right_cancel hbk
  rw [div_mul_cancel (a * k) hbk, ← mul_assoc (a / b) b k, div_mul_cancel a hb]


/-! ### Part 2: Cut-Space (`im d⁰`), Cycle-Space (`ker ∂₁`), & Universal Tellegen Orthogonality -/

/-- Cut-space 1-coboundary predicate (`v ∈ im d⁰`): `v = coboundary G phi` for some `phi : Fin V → F`. -/
def m98_isCutSpaceVector {V E : Nat} (G : CircuitGraph V E) (v : Fin E → F) : Prop :=
  ∃ phi : Fin V → F, ∀ e : Fin E, v e = coboundary G phi e

/-- Cycle-space 1-cycle circulation predicate (`j ∈ ker ∂₁`): `∀ w, divergence G j w = 0`. -/
def m98_isCycleCirculation {V E : Nat} (G : CircuitGraph V E) (j : Fin E → F) : Prop :=
  ∀ w : Fin V, divergence G j w = 0

/-- **Theorem 98.12 (`m98_coboundary_add`)**: Linearity of coboundary `d⁰(phi + psi) = d⁰ phi + d⁰ psi`. -/
theorem m98_coboundary_add {V E : Nat} (G : CircuitGraph V E)
    (phi psi : Fin V → F) (e : Fin E) :
    coboundary G (fun w => phi w + psi w) e = coboundary G phi e + coboundary G psi e := by
  unfold coboundary
  exact (sub_add_sub_comm (phi (G.src e)) (phi (G.dst e)) (psi (G.src e)) (psi (G.dst e))).symm

/-- **Theorem 98.13 (`m98_coboundary_sub`)**: Difference linearity `d⁰(phi - psi) = d⁰ phi - d⁰ psi`. -/
private theorem m98_coboundary_sub {V E : Nat} (G : CircuitGraph V E)
    (phi psi : Fin V → F) (e : Fin E) :
    coboundary G (fun w => phi w - psi w) e = coboundary G phi e - coboundary G psi e := by
  unfold coboundary
  have h_lhs :
      (phi (G.src e) - psi (G.src e)) - (phi (G.dst e) - psi (G.dst e)) =
      (phi (G.src e) + (-phi (G.dst e))) + ((-psi (G.src e)) + psi (G.dst e)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    exact add_add_add_comm _ _ _ _
  have h_rhs :
      (phi (G.src e) - phi (G.dst e)) - (psi (G.src e) - psi (G.dst e)) =
      (phi (G.src e) + (-phi (G.dst e))) + ((-psi (G.src e)) + psi (G.dst e)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 98.14 (`m98_coboundary_const_zero`)**: Constant datum potential lies in `ker d⁰`. -/
theorem m98_coboundary_const_zero {V E : Nat} (G : CircuitGraph V E) (c : F) (e : Fin E) :
    coboundary G (fun _ => c) e = 0 :=
  sub_self c

/-- **Theorem 98.15 (`m98_divergence_add`)**: Additivity of discrete divergence `∂₁(i + j) = ∂₁ i + ∂₁ j`. -/
private theorem m98_divergence_add {V E : Nat} (G : CircuitGraph V E)
    (i j : Fin E → F) (w : Fin V) :
    divergence G (fun e => i e + j e) w = divergence G i w + divergence G j w := by
  have h_ite_add : ∀ (p : Prop) [inst : Decidable p] (a b : F),
      (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
    intro p inst a b
    cases inst with
    | isFalse _ => exact (add_zero 0).symm
    | isTrue _ => rfl
  unfold divergence
  rw [← finSum_add]
  apply finSum_congr
  intro e
  rw [h_ite_add (G.src e = w) (i e) (j e), h_ite_add (G.dst e = w) (i e) (j e)]
  exact (sub_add_sub_comm _ _ _ _).symm

/-- **Theorem 98.16 (`m98_divergence_sub`)**: Difference linearity `∂₁(i - j) = ∂₁ i - ∂₁ j`. -/
private theorem m98_divergence_sub {V E : Nat} (G : CircuitGraph V E)
    (i j : Fin E → F) (w : Fin V) :
    divergence G (fun e => i e - j e) w = divergence G i w - divergence G j w := by
  have h_ite_sub : ∀ (p : Prop) [inst : Decidable p] (a b : F),
      (if p then a - b else 0) = (if p then a else 0) - (if p then b else 0) := by
    intro p inst a b
    cases inst with
    | isFalse _ => exact (sub_zero 0).symm
    | isTrue _ => rfl
  unfold divergence
  rw [← finSum_sub]
  apply finSum_congr
  intro e
  rw [h_ite_sub (G.src e = w) (i e) (j e), h_ite_sub (G.dst e = w) (i e) (j e)]
  have h_lhs :
      ((if G.src e = w then i e else 0) - (if G.src e = w then j e else 0)) -
      ((if G.dst e = w then i e else 0) - (if G.dst e = w then j e else 0)) =
      ((if G.src e = w then i e else 0) + (-(if G.dst e = w then i e else 0))) +
      ((-(if G.src e = w then j e else 0)) + (if G.dst e = w then j e else 0)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    exact add_add_add_comm _ _ _ _
  have h_rhs :
      ((if G.src e = w then i e else 0) - (if G.dst e = w then i e else 0)) -
      ((if G.src e = w then j e else 0) - (if G.dst e = w then j e else 0)) =
      ((if G.src e = w then i e else 0) + (-(if G.dst e = w then i e else 0))) +
      ((-(if G.src e = w then j e else 0)) + (if G.dst e = w then j e else 0)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
  exact h_lhs.trans h_rhs.symm

/-- **Flagship Theorem 98.17 (`invented_m98_cutspace_cyclespace_universal_tellegen_orthogonality`)**:
    **Universal Cut-Space / Cycle-Space Cohomological Orthogonality (`im d⁰ ⊥ ker ∂₁`)**:
    On ANY directed graph `G : CircuitGraph V E` over ANY `OrderedField F`, every cut-space
    coboundary vector `v = coboundary G phi` is strictly orthogonal (`dot v j = 0`) to every
    cycle-space circulation `j` (`∀ w, divergence G j w = 0`), completely independent of
    branch constitutive laws! -/
theorem invented_m98_cutspace_cyclespace_universal_tellegen_orthogonality
    {V E : Nat} (G : CircuitGraph V E) (phi : Fin V → F) (v j : Fin E → F)
    (hv_cut : ∀ e : Fin E, v e = coboundary G phi e)
    (hj_cyc : ∀ w : Fin V, divergence G j w = 0) :
    dot v j = 0 := by
  calc dot v j
    _ = dot (coboundary G phi) j := finSum_congr (fun e => by rw [hv_cut e])
    _ = dot phi (divergence G j) := discrete_green_gauss G phi j
    _ = 0 := dot_zero_right phi (divergence G j) hj_cyc

/-- **Flagship Theorem 98.18 (`invented_m98_tellegens_quasi_power_multi_topology_invariance`)**:
    **Generalized Cross-Time / Cross-Constitutive Tellegen Quasi-Power Theorem**:
    If Network `A` (nonlinear/time-varying at state `t_A`) and Network `B` (different components,
    shifted time `t_B`, or adjoint sensitivity network) share ONLY the same directed `CircuitGraph V E`,
    then `dot (v_A t_A) (i_B t_B) = 0`, `dot (v_B t_B) (i_A t_A) = 0`, and
    `dot (v_A - v_B) (i_A - i_B) = dot v_A i_A + dot v_B i_B` hold identically! -/
theorem invented_m98_tellegens_quasi_power_multi_topology_invariance
    {Tau_A Tau_B : Type u} {V E : Nat} (G : CircuitGraph V E)
    (phi_A : Tau_A → Fin V → F) (v_A i_A : Tau_A → Fin E → F)
    (phi_B : Tau_B → Fin V → F) (v_B i_B : Tau_B → Fin E → F)
    (t_A : Tau_A) (t_B : Tau_B)
    (h_kvl_A : ∀ e : Fin E, v_A t_A e = coboundary G (phi_A t_A) e)
    (h_kcl_A : ∀ w : Fin V, divergence G (i_A t_A) w = 0)
    (h_kvl_B : ∀ e : Fin E, v_B t_B e = coboundary G (phi_B t_B) e)
    (h_kcl_B : ∀ w : Fin V, divergence G (i_B t_B) w = 0) :
    dot (v_A t_A) (i_B t_B) = 0 ∧
    dot (v_B t_B) (i_A t_A) = 0 ∧
    dot (fun e => v_A t_A e - v_B t_B e) (fun e => i_A t_A e - i_B t_B e) =
      dot (v_A t_A) (i_A t_A) + dot (v_B t_B) (i_B t_B) := by
  have hAB : dot (v_A t_A) (i_B t_B) = 0 :=
    invented_m98_cutspace_cyclespace_universal_tellegen_orthogonality
      G (phi_A t_A) (v_A t_A) (i_B t_B) h_kvl_A h_kcl_B
  have hBA : dot (v_B t_B) (i_A t_A) = 0 :=
    invented_m98_cutspace_cyclespace_universal_tellegen_orthogonality
      G (phi_B t_B) (v_B t_B) (i_A t_A) h_kvl_B h_kcl_A
  refine ⟨hAB, hBA, ?_⟩
  unfold dot
  have h_expand :
      finSum E (fun e => (v_A t_A e - v_B t_B e) * (i_A t_A e - i_B t_B e)) =
      (finSum E (fun e => v_A t_A e * i_A t_A e) - finSum E (fun e => v_B t_B e * i_A t_A e)) -
      (finSum E (fun e => v_A t_A e * i_B t_B e) - finSum E (fun e => v_B t_B e * i_B t_B e)) := by
    calc finSum E (fun e => (v_A t_A e - v_B t_B e) * (i_A t_A e - i_B t_B e))
      _ = finSum E (fun e =>
            (v_A t_A e * i_A t_A e - v_B t_B e * i_A t_A e) -
            (v_A t_A e * i_B t_B e - v_B t_B e * i_B t_B e)) :=
          finSum_congr (fun e => by rw [mul_sub, sub_mul, sub_mul])
      _ = (finSum E (fun e => v_A t_A e * i_A t_A e) - finSum E (fun e => v_B t_B e * i_A t_A e)) -
          (finSum E (fun e => v_A t_A e * i_B t_B e) - finSum E (fun e => v_B t_B e * i_B t_B e)) := by
          rw [finSum_sub, finSum_sub, finSum_sub]
  rw [h_expand]
  unfold dot at hAB hBA
  rw [hAB, hBA, sub_zero, sub_eq_add_neg 0, zero_add, sub_eq_add_neg, neg_neg]


/-! ### Part 3: `G`-Weighted Discrete Hodge–Helmholtz Cohomology & Dual Thomson–Dirichlet Saddle Equality -/

/-- Conductance-weighted 1-cochain inner product `⟨x, y⟩_g = ∑_{e < E} g_e · (x_e · y_e)`. -/
def m98_weightedInner {E : Nat} (g x y : Fin E → F) : F :=
  finSum E (fun e => g e * (x e * y e))

/-- Conductance-weighted 1-cochain quadratic energy norm squared `‖x‖_g^2 = ⟨x, x⟩_g`. -/
def m98_weightedNormSq {E : Nat} (g x : Fin E → F) : F :=
  m98_weightedInner g x x

/-- Ohmic constitutive branch current `i_ohm(e) = g_e · coboundary G phi e`. -/
def m98_ohmicCurrent {V E : Nat} (g : Fin E → F) (G : CircuitGraph V E)
    (phi : Fin V → F) (e : Fin E) : F :=
  g e * coboundary G phi e

/-- Dual Thomson resistance-weighted current dissipation `∑_{e < E} sq (i e) / g e`. -/
def m98_thomsonDissipation {E : Nat} (g i : Fin E → F) : F :=
  finSum E (fun e => sq (i e) / g e)

/-- **Theorem 98.19 (`m98_weightedInner_comm`)**: Symmetry `⟨x, y⟩_g = ⟨y, x⟩_g`. -/
theorem m98_weightedInner_comm {E : Nat} (g x y : Fin E → F) :
    m98_weightedInner g x y = m98_weightedInner g y x :=
  finSum_congr (fun e => by rw [mul_comm (x e) (y e)])

/-- **Theorem 98.20 (`m98_weightedInner_eq_dot_flux`)**: Metric-duality `⟨x, y⟩_g = dot x (g · y)`. -/
theorem m98_weightedInner_eq_dot_flux {E : Nat} (g x y : Fin E → F) :
    m98_weightedInner g x y = dot x (fun e => g e * y e) := by
  unfold m98_weightedInner dot
  apply finSum_congr
  intro e
  rw [← mul_assoc (g e) (x e) (y e), mul_comm (g e) (x e), mul_assoc (x e) (g e) (y e)]

/-- **Theorem 98.21 (`m98_sq_eq_zero_iff`)**: Constructive `sq x = 0 ↔ x = 0` (zero `Classical.choice`). -/
private theorem m98_sq_eq_zero_iff (x : F) : sq x = 0 ↔ x = 0 := by
  constructor
  · intro hsq
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt =>
      have hne : x ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
      have hpos : (0 : F) < sq x := sq_pos_of_ne_zero hne
      rw [hsq] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hpos : (0 : F) < sq x := sq_pos_of_ne_zero (ne_of_gt hgt)
        rw [hsq] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
  · intro hx
    unfold sq
    rw [hx, mul_zero]

/-- **Theorem 98.22 (`m98_weightedNormSq_nonneg_and_zero_iff`)**:
    Positive-definiteness of `‖x‖_g^2` when `∀ e, 0 < g e`: `0 ≤ ‖x‖_g^2` and `‖x‖_g^2 = 0 ↔ ∀ e, x e = 0`. -/
theorem m98_weightedNormSq_nonneg_and_zero_iff {E : Nat} {g : Fin E → F}
    (hg : ∀ e : Fin E, (0 : F) < g e) (x : Fin E → F) :
    (0 : F) ≤ m98_weightedNormSq g x ∧
    (m98_weightedNormSq g x = 0 ↔ ∀ e : Fin E, x e = 0) := by
  have hterm_nn : ∀ e : Fin E, (0 : F) ≤ g e * (x e * x e) :=
    fun e => mul_nonneg (le_of_lt (hg e)) (sq_nonneg (x e))
  refine ⟨finSum_nonneg E _ hterm_nn, ?_⟩
  constructor
  · intro hzero e
    have hge_zero : g e * (x e * x e) = 0 := m98_finSum_eq_zero_of_nonneg hterm_nn hzero e
    have hsq_zero : sq (x e) = 0 := by
      unfold sq
      apply eq_of_mul_right_cancel (ne_of_gt (hg e))
      rw [zero_mul, mul_comm (x e * x e) (g e)]
      exact hge_zero
    exact (m98_sq_eq_zero_iff (x e)).mp hsq_zero
  · intro hx0
    unfold m98_weightedNormSq m98_weightedInner
    calc finSum E (fun e => g e * (x e * x e))
      _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [hx0 e, mul_zero, mul_zero])
      _ = 0 := finSum_zero E

/-- **Theorem 98.23 (`m98_weightedNormSq_add_pythagorean`)**:
    Exact `G`-Weighted Pythagorean Identity: `⟨u, w⟩_g = 0 → ‖u + w‖_g^2 = ‖u‖_g^2 + ‖w‖_g^2`. -/
theorem m98_weightedNormSq_add_pythagorean {E : Nat} (g u w : Fin E → F)
    (horth : m98_weightedInner g u w = 0) :
    m98_weightedNormSq g (fun e => u e + w e) =
      m98_weightedNormSq g u + m98_weightedNormSq g w := by
  unfold m98_weightedNormSq m98_weightedInner
  have h_pt : ∀ e : Fin E,
      g e * ((u e + w e) * (u e + w e)) =
      (g e * (u e * u e) + g e * (w e * w e)) +
      (g e * (u e * w e) + g e * (u e * w e)) := by
    intro e
    have h_sq : (u e + w e) * (u e + w e) =
        (u e * u e + w e * w e) + (u e * w e + u e * w e) := by
      rw [mul_add, add_mul, add_mul, mul_comm (w e) (u e),
          add_comm (u e * w e) (w e * w e),
          add_add_add_comm (u e * u e) (u e * w e) (w e * w e) (u e * w e)]
    rw [h_sq, mul_add, mul_add, mul_add]
  calc finSum E (fun e => g e * ((u e + w e) * (u e + w e)))
    _ = finSum E (fun e =>
          (g e * (u e * u e) + g e * (w e * w e)) +
          (g e * (u e * w e) + g e * (u e * w e))) := finSum_congr h_pt
    _ = (finSum E (fun e => g e * (u e * u e)) + finSum E (fun e => g e * (w e * w e))) +
        (m98_weightedInner g u w + m98_weightedInner g u w) := by
        unfold m98_weightedInner
        rw [finSum_add, finSum_add, finSum_add]
    _ = finSum E (fun e => g e * (u e * u e)) + finSum E (fun e => g e * (w e * w e)) := by
        rw [horth, add_zero, add_zero]

/-- **Flagship Theorem 98.24 (`invented_m98_weighted_hodge_helmholtz_unique_orthogonal_decomposition`)**:
    **Exact Discrete `G`-Weighted Hodge–Helmholtz Orthogonal Decomposition & Uniqueness Theorem**:
    Given positive branch conductances `g : Fin E → F` (`∀ e, 0 < g e`), whenever an arbitrary
    branch field `x : Fin E → F` decomposes as `x e = coboundary G phi e + r_cyc e` where
    `∀ w, divergence G (fun e => g e * r_cyc e) w = 0`:
    1. **Weighted Orthogonality**: `⟨coboundary G phi, r_cyc⟩_g = 0`,
    2. **Exact Hodge Pythagorean Energy Identity**: `‖x‖_g^2 = ‖coboundary G phi‖_g^2 + ‖r_cyc‖_g^2`, AND
    3. **Strict Uniqueness of Both Components**: Any two such decompositions `(phi_1, r_1)` and
       `(phi_2, r_2)` satisfy `∀ e, coboundary G phi_1 e = coboundary G phi_2 e` AND `∀ e, r_1 e = r_2 e`! -/
theorem invented_m98_weighted_hodge_helmholtz_unique_orthogonal_decomposition
    {V E : Nat} (G : CircuitGraph V E) {g : Fin E → F}
    (hg : ∀ e : Fin E, (0 : F) < g e)
    (x : Fin E → F) (phi : Fin V → F) (r_cyc : Fin E → F)
    (h_decomp : ∀ e : Fin E, x e = coboundary G phi e + r_cyc e)
    (h_div_zero : ∀ w : Fin V, divergence G (fun e => g e * r_cyc e) w = 0) :
    m98_weightedInner g (coboundary G phi) r_cyc = 0 ∧
    (m98_weightedNormSq g x =
      m98_weightedNormSq g (coboundary G phi) + m98_weightedNormSq g r_cyc) ∧
    (∀ (phi_1 phi_2 : Fin V → F) (r_1 r_2 : Fin E → F),
      (∀ e : Fin E, x e = coboundary G phi_1 e + r_1 e) →
      (∀ w : Fin V, divergence G (fun e => g e * r_1 e) w = 0) →
      (∀ e : Fin E, x e = coboundary G phi_2 e + r_2 e) →
      (∀ w : Fin V, divergence G (fun e => g e * r_2 e) w = 0) →
      (∀ e : Fin E, coboundary G phi_1 e = coboundary G phi_2 e) ∧
      (∀ e : Fin E, r_1 e = r_2 e)) := by
  have h_orth : m98_weightedInner g (coboundary G phi) r_cyc = 0 := by
    rw [m98_weightedInner_eq_dot_flux]
    exact invented_m98_cutspace_cyclespace_universal_tellegen_orthogonality
      G phi (coboundary G phi) (fun e => g e * r_cyc e) (fun _ => rfl) h_div_zero
  have h_x_eq : m98_weightedNormSq g x =
      m98_weightedNormSq g (fun e => coboundary G phi e + r_cyc e) :=
    finSum_congr (fun e => by rw [h_decomp e])
  have h_pyth : m98_weightedNormSq g x =
      m98_weightedNormSq g (coboundary G phi) + m98_weightedNormSq g r_cyc := by
    rw [h_x_eq]
    exact m98_weightedNormSq_add_pythagorean g (coboundary G phi) r_cyc h_orth
  refine ⟨h_orth, h_pyth, ?_⟩
  intro phi_1 phi_2 r_1 r_2 hd1 hdiv1 hd2 hdiv2
  let dphi : Fin V → F := fun w => phi_1 w - phi_2 w
  let dr : Fin E → F := fun e => r_1 e - r_2 e
  have h_zero_sum : ∀ e : Fin E, coboundary G dphi e + dr e = 0 := by
    intro e
    have heq : coboundary G phi_1 e + r_1 e = coboundary G phi_2 e + r_2 e :=
      (hd1 e).symm.trans (hd2 e)
    calc coboundary G dphi e + dr e
      _ = (coboundary G phi_1 e - coboundary G phi_2 e) + (r_1 e - r_2 e) := by
          rw [m98_coboundary_sub]
      _ = (coboundary G phi_1 e + r_1 e) - (coboundary G phi_2 e + r_2 e) :=
          sub_add_sub_comm _ _ _ _
      _ = 0 := sub_eq_zero_iff.mpr heq
  have h_dr_div : ∀ w : Fin V, divergence G (fun e => g e * dr e) w = 0 := by
    intro w
    have h_flux_sub :
        divergence G (fun e => g e * dr e) w =
        divergence G (fun e => g e * r_1 e - g e * r_2 e) w :=
      finSum_congr (fun e => by
        show (if G.src e = w then g e * (r_1 e - r_2 e) else 0) -
             (if G.dst e = w then g e * (r_1 e - r_2 e) else 0) =
             (if G.src e = w then g e * r_1 e - g e * r_2 e else 0) -
             (if G.dst e = w then g e * r_1 e - g e * r_2 e else 0)
        rw [mul_sub])
    rw [h_flux_sub, m98_divergence_sub, hdiv1 w, hdiv2 w, sub_self]
  have h_orth_d : m98_weightedInner g (coboundary G dphi) dr = 0 := by
    rw [m98_weightedInner_eq_dot_flux]
    exact invented_m98_cutspace_cyclespace_universal_tellegen_orthogonality
      G dphi (coboundary G dphi) (fun e => g e * dr e) (fun _ => rfl) h_dr_div
  have h_norm_sum_zero :
      m98_weightedNormSq g (coboundary G dphi) + m98_weightedNormSq g dr = 0 := by
    rw [← m98_weightedNormSq_add_pythagorean g (coboundary G dphi) dr h_orth_d]
    exact ((m98_weightedNormSq_nonneg_and_zero_iff hg _).2).mpr h_zero_sum
  have h_nn1 := (m98_weightedNormSq_nonneg_and_zero_iff hg (coboundary G dphi)).1
  have h_nn2 := (m98_weightedNormSq_nonneg_and_zero_iff hg dr).1
  have h_sub_eq : (0 : F) - m98_weightedNormSq g (coboundary G dphi) = m98_weightedNormSq g dr := by
    rw [← h_norm_sum_zero, add_comm, add_sub_cancel]
  have h_n1_zero : m98_weightedNormSq g (coboundary G dphi) = 0 := by
    apply hyst_le_antisymm _ h_nn1
    apply hyst_sub_nonneg_iff.mp
    rw [h_sub_eq]
    exact h_nn2
  have h_n2_zero : m98_weightedNormSq g dr = 0 := by
    rw [h_n1_zero, zero_add] at h_norm_sum_zero
    exact h_norm_sum_zero
  have hdphi_zero := ((m98_weightedNormSq_nonneg_and_zero_iff hg (coboundary G dphi)).2).mp h_n1_zero
  have hdr_zero := ((m98_weightedNormSq_nonneg_and_zero_iff hg dr).2).mp h_n2_zero
  refine ⟨fun e => ?_, fun e => sub_eq_zero_iff.mp (hdr_zero e)⟩
  have hsub := hdphi_zero e
  rw [m98_coboundary_sub] at hsub
  exact sub_eq_zero_iff.mp hsub

/-- **Flagship Theorem 98.25 (`invented_m98_dual_thomson_dirichlet_variational_saddle_equality`)**:
    **Simultaneous Dual Dirichlet Potential Principle, Thomson Current Principle, & Zero Duality Gap**:
    From the Hodge Pythagorean identity on `G : CircuitGraph V E` with `∀ e, 0 < g e`:
    1. **Dirichlet Potential Principle**: Among all `psi` matching boundary conditions (`isBdry v = true → psi v = phi v`),
       nodal equilibrium `phi` uniquely minimizes `‖coboundary G psi‖_g^2`,
    2. **Thomson Current Principle**: Among all KCL-satisfying current flows `i` matching source injections `I_ext`,
       ohmic current `i_ohm e = g e * coboundary G phi e` uniquely minimizes `∑_e sq (i e) / g e`, AND
    3. **Zero Duality Gap**: At equilibrium, Dirichlet minimum potential power equals Thomson minimum
       current dissipation (and terminal port power `dot phi I_ext`) identically! -/
theorem invented_m98_dual_thomson_dirichlet_variational_saddle_equality
    {V E : Nat} (G : CircuitGraph V E) {g : Fin E → F}
    (hg : ∀ e : Fin E, (0 : F) < g e)
    (isBdry : Fin V → Bool) (phi : Fin V → F) (I_ext : Fin V → F)
    (h_kcl_eq : ∀ v : Fin V, divergence G (m98_ohmicCurrent g G phi) v = I_ext v)
    (h_int_zero : ∀ v : Fin V, isBdry v = false → I_ext v = 0) :
    (∀ psi : Fin V → F,
      (∀ v : Fin V, isBdry v = true → psi v = phi v) →
      m98_weightedNormSq g (coboundary G phi) ≤ m98_weightedNormSq g (coboundary G psi) ∧
      (m98_weightedNormSq g (coboundary G psi) = m98_weightedNormSq g (coboundary G phi) ↔
        ∀ e : Fin E, coboundary G psi e = coboundary G phi e)) ∧
    (∀ i : Fin E → F,
      (∀ v : Fin V, divergence G i v = I_ext v) →
      m98_thomsonDissipation g (m98_ohmicCurrent g G phi) ≤ m98_thomsonDissipation g i ∧
      (m98_thomsonDissipation g i = m98_thomsonDissipation g (m98_ohmicCurrent g G phi) ↔
        ∀ e : Fin E, i e = m98_ohmicCurrent g G phi e)) ∧
    (m98_weightedNormSq g (coboundary G phi) =
      m98_thomsonDissipation g (m98_ohmicCurrent g G phi) ∧
     m98_weightedNormSq g (coboundary G phi) = dot phi I_ext) := by
  have hg_inv_pos : ∀ e : Fin E, (0 : F) < inv (g e) := fun e => inv_pos (hg e)
  refine ⟨?_, ?_, ?_⟩
  · intro psi h_bdry
    let dpsi : Fin V → F := fun v => psi v - phi v
    have h_orth : m98_weightedInner g (coboundary G phi) (coboundary G dpsi) = 0 := by
      rw [m98_weightedInner_comm, m98_weightedInner_eq_dot_flux]
      show dot (coboundary G dpsi) (m98_ohmicCurrent g G phi) = 0
      rw [discrete_green_gauss G dpsi (m98_ohmicCurrent g G phi)]
      unfold dot
      calc finSum V (fun v => dpsi v * divergence G (m98_ohmicCurrent g G phi) v)
        _ = finSum V (fun _ => (0 : F)) := by
            apply finSum_congr
            intro v
            rw [h_kcl_eq v]
            cases hbv : isBdry v with
            | false => rw [h_int_zero v hbv, mul_zero]
            | true =>
              show (psi v - phi v) * I_ext v = 0
              rw [h_bdry v hbv, sub_self, zero_mul]
        _ = 0 := finSum_zero V
    have h_split :
        m98_weightedNormSq g (coboundary G psi) =
        m98_weightedNormSq g (coboundary G phi) + m98_weightedNormSq g (coboundary G dpsi) := by
      have h_congr :
          m98_weightedNormSq g (coboundary G psi) =
          m98_weightedNormSq g (fun e => coboundary G phi e + coboundary G dpsi e) :=
        finSum_congr (fun e => by
          have he : coboundary G psi e = coboundary G phi e + coboundary G dpsi e := by
            show coboundary G psi e = coboundary G phi e + coboundary G (fun v => psi v - phi v) e
            rw [m98_coboundary_sub, add_comm (coboundary G phi e), sub_add_cancel]
          rw [he])
      rw [h_congr]
      exact m98_weightedNormSq_add_pythagorean g (coboundary G phi) (coboundary G dpsi) h_orth
    have h_le : m98_weightedNormSq g (coboundary G phi) ≤ m98_weightedNormSq g (coboundary G psi) := by
      apply hyst_sub_nonneg_iff.mp
      rw [h_split, add_comm (m98_weightedNormSq g (coboundary G phi)) _, add_sub_cancel]
      exact (m98_weightedNormSq_nonneg_and_zero_iff hg (coboundary G dpsi)).1
    refine ⟨h_le, ?_⟩
    constructor
    · intro heq e
      have h_rem_zero : m98_weightedNormSq g (coboundary G dpsi) = 0 := by
        apply add_left_cancel (a := m98_weightedNormSq g (coboundary G phi))
        rw [add_zero, ← h_split, heq]
      have hd0 := ((m98_weightedNormSq_nonneg_and_zero_iff hg (coboundary G dpsi)).2).mp h_rem_zero e
      rw [m98_coboundary_sub] at hd0
      exact sub_eq_zero_iff.mp hd0
    · intro heq_e
      exact finSum_congr (fun e => by rw [heq_e e])
  · intro i h_kcl_i
    let j_cyc : Fin E → F := fun e => i e - m98_ohmicCurrent g G phi e
    have h_thom_eq : ∀ x : Fin E → F,
        m98_thomsonDissipation g x = m98_weightedNormSq (fun e => inv (g e)) x := by
      intro x
      unfold m98_thomsonDissipation m98_weightedNormSq m98_weightedInner sq
      exact finSum_congr (fun e => by rw [div_eq_mul_inv, mul_comm (x e * x e) (inv (g e))])
    have h_j_div : ∀ v : Fin V, divergence G j_cyc v = 0 := by
      intro v
      show divergence G (fun e => i e - m98_ohmicCurrent g G phi e) v = 0
      rw [m98_divergence_sub, h_kcl_i v, h_kcl_eq v, sub_self]
    have h_orth_i :
        m98_weightedInner (fun e => inv (g e)) (m98_ohmicCurrent g G phi) j_cyc = 0 := by
      unfold m98_weightedInner m98_ohmicCurrent
      have h_simp :
          finSum E (fun e => inv (g e) * ((g e * coboundary G phi e) * j_cyc e)) =
          dot (coboundary G phi) j_cyc := by
        unfold dot
        apply finSum_congr
        intro e
        have hge_ne : g e ≠ 0 := ne_of_gt (hg e)
        rw [mul_assoc (g e) (coboundary G phi e) (j_cyc e),
            ← mul_assoc (inv (g e)) (g e) _, inv_mul_cancel hge_ne, one_mul]
      rw [h_simp]
      exact invented_m98_cutspace_cyclespace_universal_tellegen_orthogonality
        G phi (coboundary G phi) j_cyc (fun _ => rfl) h_j_div
    have h_split_i :
        m98_thomsonDissipation g i =
        m98_thomsonDissipation g (m98_ohmicCurrent g G phi) + m98_thomsonDissipation g j_cyc := by
      rw [h_thom_eq i, h_thom_eq (m98_ohmicCurrent g G phi), h_thom_eq j_cyc]
      have h_ic :
          m98_weightedNormSq (fun e => inv (g e)) i =
          m98_weightedNormSq (fun e => inv (g e))
            (fun e => m98_ohmicCurrent g G phi e + j_cyc e) :=
        finSum_congr (fun e => by
          have he : i e = m98_ohmicCurrent g G phi e + j_cyc e := by
            show i e = m98_ohmicCurrent g G phi e + (i e - m98_ohmicCurrent g G phi e)
            rw [add_comm, sub_add_cancel]
          rw [he])
      rw [h_ic]
      exact m98_weightedNormSq_add_pythagorean
        (fun e => inv (g e)) (m98_ohmicCurrent g G phi) j_cyc h_orth_i
    have h_j_nn : (0 : F) ≤ m98_thomsonDissipation g j_cyc := by
      rw [h_thom_eq j_cyc]
      exact (m98_weightedNormSq_nonneg_and_zero_iff hg_inv_pos j_cyc).1
    have h_le_i : m98_thomsonDissipation g (m98_ohmicCurrent g G phi) ≤ m98_thomsonDissipation g i := by
      apply hyst_sub_nonneg_iff.mp
      rw [h_split_i, add_comm (m98_thomsonDissipation g (m98_ohmicCurrent g G phi)) _, add_sub_cancel]
      exact h_j_nn
    refine ⟨h_le_i, ?_⟩
    constructor
    · intro heq_i e
      have h_rem_zero : m98_weightedNormSq (fun e => inv (g e)) j_cyc = 0 := by
        rw [← h_thom_eq j_cyc]
        apply add_left_cancel (a := m98_thomsonDissipation g (m98_ohmicCurrent g G phi))
        rw [add_zero, ← h_split_i, heq_i]
      have hj0 := ((m98_weightedNormSq_nonneg_and_zero_iff hg_inv_pos j_cyc).2).mp h_rem_zero e
      exact sub_eq_zero_iff.mp hj0
    · intro heq_e
      exact finSum_congr (fun e => by rw [heq_e e])
  · refine ⟨?_, ?_⟩
    · unfold m98_weightedNormSq m98_weightedInner m98_thomsonDissipation m98_ohmicCurrent sq
      apply finSum_congr
      intro e
      have hge_ne : g e ≠ 0 := ne_of_gt (hg e)
      have h_num :
          (g e * coboundary G phi e) * (g e * coboundary G phi e) =
          (g e * (coboundary G phi e * coboundary G phi e)) * g e := by
        rw [mul_mul_mul_comm (g e) (coboundary G phi e) (g e) (coboundary G phi e),
            mul_comm (g e * g e) (coboundary G phi e * coboundary G phi e),
            ← mul_assoc (coboundary G phi e * coboundary G phi e) (g e) (g e),
            mul_comm (coboundary G phi e * coboundary G phi e) (g e)]
      rw [h_num, mul_div_cancel_right _ hge_ne]
    · unfold m98_weightedNormSq
      rw [m98_weightedInner_eq_dot_flux]
      show dot (coboundary G phi) (m98_ohmicCurrent g G phi) = dot phi I_ext
      rw [discrete_green_gauss G phi (m98_ohmicCurrent g G phi)]
      exact finSum_congr (fun v => by rw [h_kcl_eq v])


/-! ### Part 4: Ronald M. Foster's (1949) Universal Topological Sum Theorem (`∑ G_e R_eff(e) = V - 1`) -/

/-- Reduced incidence matrix `B : Fin E → Fin n → F` of `CircuitGraph (n + 1) E` grounded at `lastFin n`. -/
def m98_reducedIncidence {n E : Nat} (G : CircuitGraph (n + 1) E)
    (e : Fin E) (i : Fin n) : F :=
  (if G.src e = castSuccFin i then (1 : F) else 0) -
  (if G.dst e = castSuccFin i then (1 : F) else 0)

/-- Grounded `n × n` node-conductance Laplacian `L_red i j = ∑_{e < E} g_e · B_{e, i} · B_{e, j}`. -/
def m98_groundedLaplacian {n E : Nat} (B : Fin E → Fin n → F) (g : Fin E → F)
    (i j : Fin n) : F :=
  finSum E (fun e => g e * B e i * B e j)

/-- Two-point effective resistance `R_eff(e) = ∑_i B_{e, i} · (∑_j R_green_{i, j} · B_{e, j})`. -/
def m98_effectiveResistance {n E : Nat} (B : Fin E → Fin n → F)
    (R_green : Fin n → Fin n → F) (e : Fin E) : F :=
  finSum n (fun i => B e i * finSum n (fun j => R_green i j * B e j))

/-- Dimensionless effective-resistance edge leverage score `p_e = g_e · R_eff(e)`. -/
def m98_edgeLeverageScore (g_e R_eff_e : F) : F :=
  g_e * R_eff_e

/-- **Theorem 98.26 (`m98_reducedIncidence_coboundary_grounded`)**:
    With datum gauge `phi (lastFin n) = 0`, `B · phi_red = coboundary G phi` identically. -/
theorem m98_reducedIncidence_coboundary_grounded {n E : Nat}
    (G : CircuitGraph (n + 1) E) (phi : Fin (n + 1) → F)
    (h_datum : phi (lastFin n) = 0) (e : Fin E) :
    finSum n (fun i => m98_reducedIncidence G e i * phi (castSuccFin i)) =
      coboundary G phi e := by
  have h_extract : ∀ w : Fin (n + 1),
      finSum n (fun i => (if w = castSuccFin i then (1 : F) else 0) * phi (castSuccFin i)) =
      phi w := by
    intro w
    have h_mul :
        finSum n (fun i => (if w = castSuccFin i then (1 : F) else 0) * phi (castSuccFin i)) =
        finSum n (fun i => if w = castSuccFin i then phi (castSuccFin i) else 0) :=
      finSum_congr (fun i => (m98_ite_one_mul (w = castSuccFin i) (phi (castSuccFin i))).1)
    rw [h_mul]
    cases lt_or_eq_of_lt_succ w.isLt with
    | inl hlt =>
      let w0 : Fin n := ⟨w.val, hlt⟩
      have hw : w = castSuccFin w0 := fin_eq_of_val_eq rfl
      have h_idx :
          finSum n (fun i => if w = castSuccFin i then phi (castSuccFin i) else 0) =
          finSum n (fun i => if w0 = i then phi (castSuccFin i) else 0) := by
        apply finSum_congr
        intro i
        cases (inferInstance : Decidable (w0 = i)) with
        | isTrue hwi =>
          rw [if_pos (hw.trans (congrArg castSuccFin hwi)), if_pos hwi]
        | isFalse hwi =>
          have hne : w ≠ castSuccFin i := by
            intro hc
            have hval : w0.val = i.val := congrArg (Fin.val (n := n + 1)) (hw.symm.trans hc)
            exact hwi (fin_eq_of_val_eq hval)
          rw [if_neg hne, if_neg hwi]
      rw [h_idx, finSum_ite_eq n w0, ← hw]
    | inr heq =>
      have hw : w = lastFin n := fin_eq_of_val_eq heq
      calc finSum n (fun i => if w = castSuccFin i then phi (castSuccFin i) else 0)
        _ = finSum n (fun _ => (0 : F)) := by
            apply finSum_congr
            intro i
            have hne : w ≠ castSuccFin i := fun hi =>
              nat_ne_of_lt i.isLt (heq.symm.trans (congrArg Fin.val hi)).symm
            exact if_neg hne
        _ = 0 := finSum_zero n
        _ = phi w := by rw [hw, h_datum]
  unfold m98_reducedIncidence coboundary
  calc finSum n (fun i =>
        ((if G.src e = castSuccFin i then (1 : F) else 0) -
         (if G.dst e = castSuccFin i then (1 : F) else 0)) * phi (castSuccFin i))
    _ = finSum n (fun i =>
        (if G.src e = castSuccFin i then (1 : F) else 0) * phi (castSuccFin i) -
        (if G.dst e = castSuccFin i then (1 : F) else 0) * phi (castSuccFin i)) :=
        finSum_congr (fun _ => sub_mul _ _ _)
    _ = finSum n (fun i => (if G.src e = castSuccFin i then (1 : F) else 0) * phi (castSuccFin i)) -
        finSum n (fun i => (if G.dst e = castSuccFin i then (1 : F) else 0) * phi (castSuccFin i)) :=
        finSum_sub n _ _
    _ = phi (G.src e) - phi (G.dst e) := by rw [h_extract (G.src e), h_extract (G.dst e)]

/-- **Theorem 98.27 (`m98_groundedLaplacian_quadratic_form`)**:
    Grounded Laplacian quadratic form equivalence `phi_red^T L_red phi_red = ‖B phi_red‖_g^2`. -/
theorem m98_groundedLaplacian_quadratic_form {n E : Nat}
    (B : Fin E → Fin n → F) (g : Fin E → F) (phi_red : Fin n → F) :
    finSum n (fun i => phi_red i *
      finSum n (fun j => m98_groundedLaplacian B g i j * phi_red j)) =
    m98_weightedNormSq g (fun e => finSum n (fun i => B e i * phi_red i)) := by
  unfold m98_groundedLaplacian m98_weightedNormSq m98_weightedInner
  have h_edge : ∀ e : Fin E,
      g e * (finSum n (fun i => B e i * phi_red i) * finSum n (fun j => B e j * phi_red j)) =
      finSum n (fun i => finSum n (fun j => g e * ((B e i * phi_red i) * (B e j * phi_red j)))) := by
    intro e
    let S : F := finSum n (fun j => B e j * phi_red j)
    calc g e * (finSum n (fun i => B e i * phi_red i) * S)
      _ = g e * finSum n (fun i => (B e i * phi_red i) * S) := by
          rw [m98_finSum_mul_right n (fun i => B e i * phi_red i) S]
      _ = finSum n (fun i => g e * ((B e i * phi_red i) * S)) := mul_finSum n (g e) _
      _ = finSum n (fun i => finSum n (fun j => g e * ((B e i * phi_red i) * (B e j * phi_red j)))) := by
          apply finSum_congr
          intro i
          rw [mul_finSum n (B e i * phi_red i) (fun j => B e j * phi_red j),
              mul_finSum n (g e)]
  calc finSum n (fun i => phi_red i *
        finSum n (fun j => finSum E (fun e => g e * B e i * B e j) * phi_red j))
    _ = finSum n (fun i => finSum n (fun j =>
          finSum E (fun e => g e * ((B e i * phi_red i) * (B e j * phi_red j))))) := by
        apply finSum_congr
        intro i
        rw [mul_finSum]
        apply finSum_congr
        intro j
        rw [m98_finSum_mul_right, mul_finSum]
        apply finSum_congr
        intro e
        rw [mul_assoc (g e) (B e i) (B e j),
            mul_assoc (g e) (B e i * B e j) (phi_red j),
            ← mul_assoc (phi_red i) (g e) _,
            mul_comm (phi_red i) (g e),
            mul_assoc (g e) (phi_red i) _,
            mul_assoc (B e i) (B e j) (phi_red j),
            ← mul_assoc (phi_red i) (B e i) (B e j * phi_red j),
            mul_comm (phi_red i) (B e i)]
    _ = finSum n (fun i => finSum E (fun e =>
          finSum n (fun j => g e * ((B e i * phi_red i) * (B e j * phi_red j))))) :=
        finSum_congr (fun _ => finSum_comm n E _)
    _ = finSum E (fun e => finSum n (fun i =>
          finSum n (fun j => g e * ((B e i * phi_red i) * (B e j * phi_red j))))) :=
        finSum_comm n E _
    _ = finSum E (fun e => g e *
          (finSum n (fun i => B e i * phi_red i) * finSum n (fun j => B e j * phi_red j))) :=
        finSum_congr (fun e => (h_edge e).symm)

/-- **Flagship Theorem 98.28 (`invented_m98_fosters_first_topological_theorem_general_grounded_green_trace`)**:
    **Ronald M. Foster's (1949) Universal Topological Effective-Resistance Sum Theorem**:
    For ANY connected circuit graph with `n` non-datum nodes (`Fin n`, where `n = V - 1`),
    `E` edges, reduced incidence rows `B : Fin E → Fin n → F`, branch conductances `g : Fin E → F`,
    grounded Laplacian `L_red = m98_groundedLaplacian B g`, and Green's resistance inverse
    `R_green : Fin n → Fin n → F` satisfying
    `∀ i k, finSum n (fun j => L_red i j * R_green j k) = (if i = k then 1 else 0)`,
    double-sum Fubini commutation (`finSum_comm`) and Kronecker collapse (`finSum_ite_eq`) prove:
    `finSum E (fun e => g e * m98_effectiveResistance B R_green e) = finSum n (fun _ => (1 : F))`
    (`= n = V - 1`), an **EXACT TOPOLOGICAL CONSTANT** 100% independent of all resistor values `g e`! -/
theorem invented_m98_fosters_first_topological_theorem_general_grounded_green_trace
    {n E : Nat} (B : Fin E → Fin n → F) (g : Fin E → F)
    (R_green : Fin n → Fin n → F)
    (h_green_inv : ∀ i k : Fin n,
      finSum n (fun j => m98_groundedLaplacian B g i j * R_green j k) =
        (if i = k then (1 : F) else 0)) :
    finSum E (fun e => g e * m98_effectiveResistance B R_green e) =
      finSum n (fun _ => (1 : F)) := by
  unfold m98_effectiveResistance
  have h_rearrange : ∀ (e : Fin E) (i j : Fin n),
      g e * (B e i * (R_green i j * B e j)) = ((g e * B e j) * B e i) * R_green i j := by
    intro e i j
    rw [mul_comm (R_green i j) (B e j),
        ← mul_assoc (B e i) (B e j) (R_green i j),
        mul_comm (B e i) (B e j),
        ← mul_assoc (g e) (B e j * B e i) (R_green i j),
        ← mul_assoc (g e) (B e j) (B e i)]
  calc finSum E (fun e => g e * finSum n (fun i => B e i * finSum n (fun j => R_green i j * B e j)))
    _ = finSum E (fun e => finSum n (fun i =>
          finSum n (fun j => ((g e * B e j) * B e i) * R_green i j))) := by
        apply finSum_congr
        intro e
        rw [mul_finSum]
        apply finSum_congr
        intro i
        rw [mul_finSum, mul_finSum]
        exact finSum_congr (fun j => h_rearrange e i j)
    _ = finSum n (fun i => finSum E (fun e =>
          finSum n (fun j => ((g e * B e j) * B e i) * R_green i j))) := finSum_comm E n _
    _ = finSum n (fun i => finSum n (fun j =>
          finSum E (fun e => ((g e * B e j) * B e i) * R_green i j))) :=
        finSum_congr (fun _ => finSum_comm E n _)
    _ = finSum n (fun j => finSum n (fun i =>
          finSum E (fun e => ((g e * B e j) * B e i) * R_green i j))) := finSum_comm n n _
    _ = finSum n (fun j => finSum n (fun i =>
          m98_groundedLaplacian B g j i * R_green i j)) := by
        apply finSum_congr
        intro j
        apply finSum_congr
        intro i
        unfold m98_groundedLaplacian
        exact (m98_finSum_mul_right E (fun e => g e * B e j * B e i) (R_green i j)).symm
    _ = finSum n (fun j => finSum n (fun k =>
          if j = k then finSum n (fun i => m98_groundedLaplacian B g j i * R_green i k) else 0)) :=
        finSum_congr (fun j => (finSum_ite_eq n j
          (fun k => finSum n (fun i => m98_groundedLaplacian B g j i * R_green i k))).symm)
    _ = finSum n (fun j => finSum n (fun k =>
          if j = k then (if j = k then (1 : F) else 0) else 0)) :=
        finSum_congr (fun j => finSum_congr (fun k => by rw [h_green_inv j k]))
    _ = finSum n (fun _ => (1 : F)) := by
        apply finSum_congr
        intro j
        rw [finSum_ite_eq n j (fun k => if j = k then (1 : F) else 0), if_pos rfl]

/-- **Theorem 98.29 (`m98_foster_sum_eq_vertex_minus_one`)**:
    On a connected graph of `V = n + 1` vertices, `∑_{e < E} g_e R_eff(e) = m98_natToF V - 1`. -/
theorem m98_foster_sum_eq_vertex_minus_one
    {n E : Nat} (B : Fin E → Fin n → F) (g : Fin E → F)
    (R_green : Fin n → Fin n → F)
    (h_green_inv : ∀ i k : Fin n,
      finSum n (fun j => m98_groundedLaplacian B g i j * R_green j k) =
        (if i = k then (1 : F) else 0)) :
    finSum E (fun e => g e * m98_effectiveResistance B R_green e) =
      m98_natToF (n + 1) - 1 := by
  rw [invented_m98_fosters_first_topological_theorem_general_grounded_green_trace B g R_green h_green_inv,
      m98_finSum_const_one, m98_natToF_succ_sub_one]


/-! ### Part 5: Explicit `K_3` Triangle Identity, Arbitrary Tree Bridge Unity, Edge Leverage Bounds, & Symmetric Graphs -/

/-- Exact two-terminal effective resistance across branch `g_direct` of the `K_3` triangle
    shunted by series branches `(g_s1, g_s2)`: `1 / (g_direct + (g_s1 * g_s2) / (g_s1 + g_s2))`. -/
def m98_k3EffectiveResistance (g_direct g_s1 g_s2 : F) : F :=
  1 / (g_direct + (g_s1 * g_s2) / (g_s1 + g_s2))

/-- **Theorem 98.30 (`m98_k3_effective_resistance_spanning_tree_ratio`)**:
    Kirchhoff 3-spanning-tree reduction `R_eff = (g_s1 + g_s2) / (g_direct * g_s1 + g_direct * g_s2 + g_s1 * g_s2)`. -/
theorem m98_k3_effective_resistance_spanning_tree_ratio
    {g_direct g_s1 g_s2 : F}
    (hd : (0 : F) < g_direct) (hs1 : (0 : F) < g_s1) (hs2 : (0 : F) < g_s2) :
    m98_k3EffectiveResistance g_direct g_s1 g_s2 =
      (g_s1 + g_s2) / (g_direct * g_s1 + g_direct * g_s2 + g_s1 * g_s2) := by
  unfold m98_k3EffectiveResistance
  have hs12_ne : g_s1 + g_s2 ≠ 0 := ne_of_gt (add_pos hs1 hs2)
  let D : F := g_direct * g_s1 + g_direct * g_s2 + g_s1 * g_s2
  have hD_ne : D ≠ 0 := ne_of_gt
    (add_pos (add_pos (OrderedField.mul_pos hd hs1) (OrderedField.mul_pos hd hs2))
             (OrderedField.mul_pos hs1 hs2))
  have h_denom : g_direct + (g_s1 * g_s2) / (g_s1 + g_s2) = D / (g_s1 + g_s2) := by
    apply eq_of_mul_right_cancel hs12_ne
    rw [add_mul, div_mul_cancel _ hs12_ne, div_mul_cancel _ hs12_ne, mul_add g_direct g_s1 g_s2]
  rw [h_denom]
  exact m98_one_div_div hD_ne hs12_ne

/-- **Flagship Theorem 98.31 (`invented_m98_foster_theorem_arbitrary_conductance_triangle_k3_exact_two`)**:
    **Explicit Zero-Matrix-Inversion Verification of Foster's Theorem on Arbitrary `K_3` (`V = 3, E = 3`)**:
    For ANY three arbitrary positive conductances `g_12, g_23, g_31 > 0`,
    `g_12 * R_eff(1,2) + g_23 * R_eff(2,3) + g_31 * R_eff(3,1) = 2` (`= V - 1`) **IDENTICALLY**! -/
theorem invented_m98_foster_theorem_arbitrary_conductance_triangle_k3_exact_two
    {g_12 g_23 g_31 : F}
    (hg12 : (0 : F) < g_12) (hg23 : (0 : F) < g_23) (hg31 : (0 : F) < g_31) :
    g_12 * m98_k3EffectiveResistance g_12 g_23 g_31 +
    g_23 * m98_k3EffectiveResistance g_23 g_31 g_12 +
    g_31 * m98_k3EffectiveResistance g_31 g_12 g_23 = 2 := by
  let a : F := g_12 * g_23
  let b : F := g_23 * g_31
  let c : F := g_31 * g_12
  let D : F := (a + b) + c
  have hD_ne : D ≠ 0 := ne_of_gt
    (add_pos (add_pos (OrderedField.mul_pos hg12 hg23) (OrderedField.mul_pos hg23 hg31))
             (OrderedField.mul_pos hg31 hg12))
  have hD1 : g_12 * g_23 + g_12 * g_31 + g_23 * g_31 = D := by
    show (a + g_12 * g_31) + b = (a + b) + c
    rw [mul_comm g_12 g_31, add_assoc a c b, add_comm c b, ← add_assoc]
  have hD2 : g_23 * g_31 + g_23 * g_12 + g_31 * g_12 = D := by
    show (b + g_23 * g_12) + c = (a + b) + c
    rw [mul_comm g_23 g_12, add_comm b a]
  have hD3 : g_31 * g_12 + g_31 * g_23 + g_12 * g_23 = D := by
    show (c + g_31 * g_23) + a = (a + b) + c
    rw [mul_comm g_31 g_23, add_comm (c + b) a, add_comm c b, ← add_assoc]
  rw [m98_k3_effective_resistance_spanning_tree_ratio hg12 hg23 hg31,
      m98_k3_effective_resistance_spanning_tree_ratio hg23 hg31 hg12,
      m98_k3_effective_resistance_spanning_tree_ratio hg31 hg12 hg23,
      hD1, hD2, hD3]
  apply eq_of_mul_right_cancel hD_ne
  have h_mul_div : ∀ (x y : F), (x * (y / D)) * D = x * y := by
    intro x y
    rw [mul_assoc x (y / D) D, div_mul_cancel y hD_ne]
  rw [add_mul, add_mul, h_mul_div, h_mul_div, h_mul_div]
  have h_lhs :
      g_12 * (g_23 + g_31) + g_23 * (g_31 + g_12) + g_31 * (g_12 + g_23) =
      ((a + a) + (b + b)) + (c + c) := by
    calc g_12 * (g_23 + g_31) + g_23 * (g_31 + g_12) + g_31 * (g_12 + g_23)
      _ = ((a + c) + (a + b)) + (c + b) := by
          rw [mul_add, mul_add, mul_add, mul_comm g_12 g_31,
              mul_comm g_23 g_12, mul_comm g_31 g_23, add_comm b a]
      _ = ((a + a) + (c + b)) + (c + b) := by rw [add_add_add_comm a c a b]
      _ = (a + a) + ((c + b) + (c + b)) := add_assoc (a + a) (c + b) (c + b)
      _ = (a + a) + ((b + b) + (c + c)) := by
          rw [add_add_add_comm c b c b, add_comm (c + c) (b + b)]
      _ = ((a + a) + (b + b)) + (c + c) := (add_assoc (a + a) (b + b) (c + c)).symm
  have h_rhs : (2 : F) * D = ((a + a) + (b + b)) + (c + c) := by
    calc (2 : F) * D
      _ = ((a + b) + c) + ((a + b) + c) := by
          show ((1 : F) + 1) * D = D + D
          rw [add_mul, one_mul]
      _ = ((a + b) + (a + b)) + (c + c) := add_add_add_comm (a + b) c (a + b) c
      _ = ((a + a) + (b + b)) + (c + c) := by rw [add_add_add_comm a b a b]
  exact h_lhs.trans h_rhs.symm

/-- **Flagship Theorem 98.32 (`invented_m98_foster_theorem_arbitrary_tree_topology_bridge_edge_unity`)**:
    **Arbitrary Tree Topology Cut-Bridge Unity (`R_eff(e) = 1 / g e`, `p_e = 1`) & Foster Sum (`V - 1`)**:
    On ANY tree topology (`V = n + 1`, `E = n = V - 1`, zero cycles, square invertible reduced
    incidence matrix `B` with inverse `B_inv`), `R_green i j = ∑_c B_inv i c * ((1 / g c) * B_inv j c)`
    inverts `L_red`, every edge has exact `R_eff(e) = 1 / g e` and `g e * R_eff(e) = 1`, and
    `∑_{e < n} g e * R_eff(e) = m98_natToF (n + 1) - 1` (`= V - 1`)! -/
theorem invented_m98_foster_theorem_arbitrary_tree_topology_bridge_edge_unity
    {n : Nat} (B B_inv : Fin n → Fin n → F) (g : Fin n → F)
    (hg : ∀ e : Fin n, (0 : F) < g e)
    (h_right_inv : ∀ e c : Fin n,
      finSum n (fun j => B e j * B_inv j c) = (if e = c then (1 : F) else 0))
    (h_left_inv : ∀ k i : Fin n,
      finSum n (fun e => B_inv k e * B e i) = (if k = i then (1 : F) else 0)) :
    let R_green : Fin n → Fin n → F :=
      fun i j => finSum n (fun c => B_inv i c * ((1 / g c) * B_inv j c))
    (∀ i k : Fin n,
      finSum n (fun j => m98_groundedLaplacian B g i j * R_green j k) =
        (if i = k then (1 : F) else 0)) ∧
    (∀ e : Fin n, m98_effectiveResistance B R_green e = 1 / g e) ∧
    (∀ e : Fin n, g e * m98_effectiveResistance B R_green e = 1) ∧
    (finSum n (fun e => g e * m98_effectiveResistance B R_green e) =
      m98_natToF (n + 1) - 1) := by
  dsimp only
  let R_green : Fin n → Fin n → F :=
    fun i j => finSum n (fun c => B_inv i c * ((1 / g c) * B_inv j c))
  have h_inv : ∀ i k : Fin n,
      finSum n (fun j => m98_groundedLaplacian B g i j * R_green j k) =
        (if i = k then (1 : F) else 0) := by
    intro i k
    unfold m98_groundedLaplacian
    calc finSum n (fun j => finSum n (fun e => g e * B e i * B e j) * R_green j k)
      _ = finSum n (fun j => finSum n (fun e => (g e * B e i * B e j) * R_green j k)) :=
          finSum_congr (fun j => m98_finSum_mul_right n _ (R_green j k))
      _ = finSum n (fun e => finSum n (fun j => (g e * B e i * B e j) * R_green j k)) :=
          finSum_comm n n _
      _ = finSum n (fun e => (g e * B e i) * finSum n (fun j => B e j * R_green j k)) := by
          apply finSum_congr
          intro e
          rw [mul_finSum]
          exact finSum_congr (fun j => mul_assoc (g e * B e i) (B e j) (R_green j k))
      _ = finSum n (fun e => (g e * B e i) * ((1 / g e) * B_inv k e)) := by
          apply finSum_congr
          intro e
          have h_inner : finSum n (fun j => B e j * R_green j k) = (1 / g e) * B_inv k e := by
            calc finSum n (fun j => B e j * finSum n (fun c => B_inv j c * ((1 / g c) * B_inv k c)))
              _ = finSum n (fun j => finSum n (fun c => (B e j * B_inv j c) * ((1 / g c) * B_inv k c))) :=
                  finSum_congr (fun j => by
                    rw [mul_finSum]
                    exact finSum_congr (fun c => (mul_assoc (B e j) (B_inv j c) _).symm))
              _ = finSum n (fun c => finSum n (fun j => (B e j * B_inv j c) * ((1 / g c) * B_inv k c))) :=
                  finSum_comm n n _
              _ = finSum n (fun c => (if e = c then (1 : F) else 0) * ((1 / g c) * B_inv k c)) :=
                  finSum_congr (fun c => by rw [← m98_finSum_mul_right, h_right_inv e c])
              _ = finSum n (fun c => if e = c then (1 / g c) * B_inv k c else 0) :=
                  finSum_congr (fun c => (m98_ite_one_mul (e = c) ((1 / g c) * B_inv k c)).1)
              _ = (1 / g e) * B_inv k e := finSum_ite_eq n e _
          rw [h_inner]
      _ = finSum n (fun e => B_inv k e * B e i) := by
          apply finSum_congr
          intro e
          have hge_ne : g e ≠ 0 := ne_of_gt (hg e)
          calc (g e * B e i) * ((1 / g e) * B_inv k e)
            _ = (g e * (1 / g e)) * (B_inv k e * B e i) := by
                rw [mul_mul_mul_comm (g e) (B e i) (1 / g e) (B_inv k e), mul_comm (B e i) (B_inv k e)]
            _ = B_inv k e * B e i := by rw [mul_div_cancel_left 1 hge_ne, one_mul]
      _ = (if i = k then (1 : F) else 0) := by
          rw [h_left_inv k i]
          cases (inferInstance : Decidable (i = k)) with
          | isTrue h => rw [if_pos h.symm, if_pos h]
          | isFalse h =>
            have hki : k ≠ i := fun h' => h h'.symm
            rw [if_neg hki, if_neg h]
  have h_reff : ∀ e : Fin n, m98_effectiveResistance B R_green e = 1 / g e := by
    intro e
    unfold m98_effectiveResistance
    have h_j_sum : ∀ i : Fin n,
        finSum n (fun j => R_green i j * B e j) = B_inv i e * (1 / g e) := by
      intro i
      calc finSum n (fun j => finSum n (fun c => B_inv i c * ((1 / g c) * B_inv j c)) * B e j)
        _ = finSum n (fun j => finSum n (fun c => (B_inv i c * (1 / g c)) * (B e j * B_inv j c))) :=
            finSum_congr (fun j => by
              rw [m98_finSum_mul_right]
              exact finSum_congr (fun c => by
                rw [← mul_assoc (B_inv i c) (1 / g c) (B_inv j c),
                    mul_assoc (B_inv i c * (1 / g c)) (B_inv j c) (B e j),
                    mul_comm (B_inv j c) (B e j)]))
        _ = finSum n (fun c => finSum n (fun j => (B_inv i c * (1 / g c)) * (B e j * B_inv j c))) :=
            finSum_comm n n _
        _ = finSum n (fun c => (B_inv i c * (1 / g c)) * (if e = c then (1 : F) else 0)) :=
            finSum_congr (fun c => by rw [← mul_finSum, h_right_inv e c])
        _ = finSum n (fun c => if e = c then B_inv i c * (1 / g c) else 0) :=
            finSum_congr (fun c => by rw [mul_ite_zero, mul_one (B_inv i c * (1 / g c))])
        _ = B_inv i e * (1 / g e) := finSum_ite_eq n e _
    calc finSum n (fun i => B e i * finSum n (fun j => R_green i j * B e j))
      _ = finSum n (fun i => (B e i * B_inv i e) * (1 / g e)) :=
          finSum_congr (fun i => by rw [h_j_sum i, mul_assoc])
      _ = finSum n (fun i => B e i * B_inv i e) * (1 / g e) :=
          (m98_finSum_mul_right n _ (1 / g e)).symm
      _ = 1 / g e := by rw [h_right_inv e e, if_pos rfl, one_mul]
  have h_unit : ∀ e : Fin n, g e * m98_effectiveResistance B R_green e = 1 :=
    fun e => by rw [h_reff e]; exact mul_div_cancel_left 1 (ne_of_gt (hg e))
  exact ⟨h_inv, h_reff, h_unit, m98_foster_sum_eq_vertex_minus_one B g R_green h_inv⟩

/-- **Theorem 98.33 (`m98_leverage_complement_eq_alt_fraction`)**:
    Norton parallel current-division partition `g_e * (1 / (g_e + G_alt)) + G_alt / (g_e + G_alt) = 1`. -/
theorem m98_leverage_complement_eq_alt_fraction {g_e G_alt : F}
    (hsum_ne : g_e + G_alt ≠ 0) :
    m98_edgeLeverageScore g_e (1 / (g_e + G_alt)) + G_alt / (g_e + G_alt) = 1 := by
  unfold m98_edgeLeverageScore
  apply eq_of_mul_right_cancel hsum_ne
  rw [add_mul, one_mul, mul_assoc g_e (1 / (g_e + G_alt)) (g_e + G_alt),
      div_mul_cancel 1 hsum_ne, mul_one, div_mul_cancel G_alt hsum_ne]

/-- **Flagship Theorem 98.34 (`invented_m98_foster_edge_leverage_score_strict_cycle_bound`)**:
    **Universal Effective-Resistance Edge Leverage Bounds (`0 < p_e ≤ 1`), Cut-Bridge vs. Cycle**:
    For every edge `e` (`0 < g_e`, `0 ≤ G_alt`, `R_eff_e = 1 / (g_e + G_alt)`),
    `p_e = g_e * R_eff_e` satisfies `0 < p_e ≤ 1`, with `p_e = 1 ↔ G_alt = 0` (cut-bridge)
    and `p_e < 1 ↔ 0 < G_alt` (conducting cycle)! -/
theorem invented_m98_foster_edge_leverage_score_strict_cycle_bound
    {g_e G_alt R_eff_e : F}
    (hg : (0 : F) < g_e) (hGalt : (0 : F) ≤ G_alt)
    (hReff : R_eff_e = 1 / (g_e + G_alt)) :
    let p_e := m98_edgeLeverageScore g_e R_eff_e
    ((0 : F) < p_e ∧ p_e ≤ 1) ∧
    (p_e = 1 ↔ G_alt = 0) ∧
    (p_e < 1 ↔ (0 : F) < G_alt) := by
  dsimp only
  rw [hReff]
  have htot_pos : (0 : F) < g_e + G_alt := add_pos_of_pos_of_nonneg hg hGalt
  have htot_ne : g_e + G_alt ≠ 0 := ne_of_gt htot_pos
  have hp_pos : (0 : F) < m98_edgeLeverageScore g_e (1 / (g_e + G_alt)) :=
    OrderedField.mul_pos hg (div_pos OrderedField.zero_lt_one htot_pos)
  have h_comp : (1 : F) - m98_edgeLeverageScore g_e (1 / (g_e + G_alt)) =
      G_alt / (g_e + G_alt) := by
    apply add_left_cancel (a := m98_edgeLeverageScore g_e (1 / (g_e + G_alt)))
    rw [add_comm (m98_edgeLeverageScore g_e (1 / (g_e + G_alt))) (1 - _),
        sub_add_cancel, m98_leverage_complement_eq_alt_fraction htot_ne]
  have h_comp_nn : (0 : F) ≤ G_alt / (g_e + G_alt) := by
    rw [div_eq_mul_inv]
    exact mul_nonneg hGalt (le_of_lt (inv_pos htot_pos))
  have hp_le_one : m98_edgeLeverageScore g_e (1 / (g_e + G_alt)) ≤ 1 := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_comp]
    exact h_comp_nn
  refine ⟨⟨hp_pos, hp_le_one⟩, ?_, ?_⟩
  · constructor
    · intro hp1
      have h_q0 : G_alt / (g_e + G_alt) = 0 := by rw [← h_comp, hp1, sub_self]
      calc G_alt
        _ = (G_alt / (g_e + G_alt)) * (g_e + G_alt) := (div_mul_cancel G_alt htot_ne).symm
        _ = 0 := by rw [h_q0, zero_mul]
    · intro hG0
      unfold m98_edgeLeverageScore
      rw [hG0, add_zero]
      exact mul_div_cancel_left 1 (ne_of_gt hg)
  · constructor
    · intro hlt
      have h_sub_pos : (0 : F) < G_alt / (g_e + G_alt) := by
        rw [← h_comp]
        exact sub_pos_of_lt hlt
      have hm := OrderedField.mul_pos h_sub_pos htot_pos
      rw [div_mul_cancel G_alt htot_ne] at hm
      exact hm
    · intro hGpos
      apply lt_of_sub_pos
      rw [h_comp]
      exact div_pos hGpos htot_pos

/-- Universal Foster closed-form effective resistance `(V - 1) / (E * G_0)` on edge-transitive graphs. -/
def m98_symmetricGraphReff (V E : Nat) (G_0 : F) : F :=
  (m98_natToF V - 1) / (m98_natToF E * G_0)

/-- **Flagship Theorem 98.35 (`invented_m98_symmetric_regular_graph_foster_closed_form_effective_resistance`)**:
    **Edge-Transitive Symmetric Graph Closed-Form Effective-Resistance Corollary of Foster's Theorem**:
    On ANY edge-transitive connected circuit topology of `V = n + 1` vertices and `E = m + 1`
    identical edges (`g_e = G_0 > 0`), **every edge has exact effective resistance
    `R_eff(e0) = (V - 1) / (E * G_0)` WITHOUT solving a single mesh or nodal equation**! -/
theorem invented_m98_symmetric_regular_graph_foster_closed_form_effective_resistance
    {n m : Nat} (B : Fin (m + 1) → Fin n → F) (g : Fin (m + 1) → F)
    (R_green : Fin n → Fin n → F) (G_0 : F)
    (hG0 : (0 : F) < G_0)
    (hg_unif : ∀ e : Fin (m + 1), g e = G_0)
    (h_green_inv : ∀ i k : Fin n,
      finSum n (fun j => m98_groundedLaplacian B g i j * R_green j k) =
        (if i = k then (1 : F) else 0))
    (h_edge_trans : ∀ e1 e2 : Fin (m + 1),
      m98_effectiveResistance B R_green e1 = m98_effectiveResistance B R_green e2) :
    ∀ e0 : Fin (m + 1),
      m98_effectiveResistance B R_green e0 = m98_symmetricGraphReff (n + 1) (m + 1) G_0 := by
  intro e0
  unfold m98_symmetricGraphReff
  have hEG_ne : m98_natToF (m + 1) * G_0 ≠ 0 :=
    ne_of_gt (OrderedField.mul_pos (m98_natToF_pos_of_succ m) hG0)
  have h_foster := m98_foster_sum_eq_vertex_minus_one B g R_green h_green_inv
  have h_unif_sum :
      finSum (m + 1) (fun e => g e * m98_effectiveResistance B R_green e) =
      (m98_natToF (m + 1) * G_0) * m98_effectiveResistance B R_green e0 := by
    calc finSum (m + 1) (fun e => g e * m98_effectiveResistance B R_green e)
      _ = finSum (m + 1) (fun _ => G_0 * m98_effectiveResistance B R_green e0) :=
          finSum_congr (fun e => by rw [hg_unif e, h_edge_trans e e0])
      _ = m98_natToF (m + 1) * (G_0 * m98_effectiveResistance B R_green e0) :=
          m98_finSum_const (m + 1) _
      _ = (m98_natToF (m + 1) * G_0) * m98_effectiveResistance B R_green e0 :=
          (mul_assoc _ _ _).symm
  rw [h_unif_sum] at h_foster
  exact (eq_div_iff_mul_eq hEG_ne).mpr h_foster


/-! ### Part 6: Tree-Cotree Skew Duality, Director–Rohrer Adjoint Sensitivity, & Concrete Rational Witnesses -/

/-- Partitioned Tree-Cotree topological incidence data (`r` spanning-tree twigs, `m` cotree links)
    with fundamental matrix `F_loop : Fin r → Fin m → F` (`d⁰_L = F_loop^T d⁰_T`, `i_T = - F_loop i_L`). -/
structure m98_TreeCotreePartition (F : Type u) (r m : Nat) where
  F_loop : Fin r → Fin m → F

/-- **Theorem 98.36 (`m98_tree_cotree_partitioned_tellegen_orthogonality`)**:
    In Tree-Cotree coordinates, `v_L = F_loop^T v_T` and `i_T = - F_loop i_L` force `dot v_T i_T + dot v_L i_L = 0`. -/
theorem m98_tree_cotree_partitioned_tellegen_orthogonality
    {r m : Nat} (P : m98_TreeCotreePartition F r m)
    (v_T i_T : Fin r → F) (v_L i_L : Fin m → F)
    (h_kvl_link : ∀ l : Fin m, v_L l = finSum r (fun t => P.F_loop t l * v_T t))
    (h_kcl_twig : ∀ t : Fin r, i_T t = -(finSum m (fun l => P.F_loop t l * i_L l))) :
    dot v_T i_T + dot v_L i_L = 0 := by
  unfold dot
  have h1 :
      finSum r (fun t => v_T t * i_T t) =
      -(finSum r (fun t => finSum m (fun l => (P.F_loop t l * v_T t) * i_L l))) := by
    calc finSum r (fun t => v_T t * i_T t)
      _ = finSum r (fun t => -(v_T t * finSum m (fun l => P.F_loop t l * i_L l))) :=
          finSum_congr (fun t => by rw [h_kcl_twig t, mul_neg])
      _ = -(finSum r (fun t => v_T t * finSum m (fun l => P.F_loop t l * i_L l))) :=
          finSum_neg r _
      _ = -(finSum r (fun t => finSum m (fun l => (P.F_loop t l * v_T t) * i_L l))) := by
          apply congrArg Neg.neg
          apply finSum_congr
          intro t
          rw [mul_finSum]
          exact finSum_congr (fun l => by
            rw [← mul_assoc (v_T t) (P.F_loop t l) (i_L l), mul_comm (v_T t) (P.F_loop t l)])
  have h2 :
      finSum m (fun l => v_L l * i_L l) =
      finSum r (fun t => finSum m (fun l => (P.F_loop t l * v_T t) * i_L l)) := by
    calc finSum m (fun l => v_L l * i_L l)
      _ = finSum m (fun l => finSum r (fun t => (P.F_loop t l * v_T t) * i_L l)) :=
          finSum_congr (fun l => by rw [h_kvl_link l, m98_finSum_mul_right])
      _ = finSum r (fun t => finSum m (fun l => (P.F_loop t l * v_T t) * i_L l)) :=
          finSum_comm m r _
  rw [h1, h2, neg_add_cancel]

/-- **Flagship Theorem 98.37 (`invented_m98_tree_cotree_fundamental_loop_and_cutset_skew_duality`)**:
    **Tree-Cotree Fundamental Loop Matrix / Fundamental Cutset Matrix Skew-Duality (`B_loop * Q_cut^T = 0`)**:
    Where twig voltages determine link voltages (`d⁰_L = F_loop^T d⁰_T`) and link currents determine
    twig currents (`i_T = - F_loop i_L`), proves exact KVL loop annihilation, exact KCL cutset
    annihilation, AND exact fundamental loop / fundamental cutset matrix orthogonality
    `B_loop * Q_cut^T = 0` (`I_m * (-F_loop^T) + F_loop^T * I_r = 0`)! -/
theorem invented_m98_tree_cotree_fundamental_loop_and_cutset_skew_duality
    {r m : Nat} (P : m98_TreeCotreePartition F r m)
    (d0_T i_T : Fin r → F) (d0_L i_L : Fin m → F)
    (h_kvl_link : ∀ l : Fin m, d0_L l = finSum r (fun t => P.F_loop t l * d0_T t))
    (h_kcl_twig : ∀ t : Fin r, i_T t = -(finSum m (fun l => P.F_loop t l * i_L l))) :
    (∀ l : Fin m,
      finSum m (fun l' => (-(if l = l' then (1 : F) else 0)) * d0_L l') +
      finSum r (fun t => P.F_loop t l * d0_T t) = 0) ∧
    (∀ t : Fin r,
      finSum m (fun l => P.F_loop t l * i_L l) +
      finSum r (fun t' => (if t = t' then (1 : F) else 0) * i_T t') = 0) ∧
    (∀ (l : Fin m) (t : Fin r),
      finSum m (fun l' => (if l = l' then (1 : F) else 0) * (-(P.F_loop t l'))) +
      finSum r (fun t' => P.F_loop t' l * (if t = t' then (1 : F) else 0)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l
    have hL :
        finSum m (fun l' => (-(if l = l' then (1 : F) else 0)) * d0_L l') = -(d0_L l) := by
      calc finSum m (fun l' => (-(if l = l' then (1 : F) else 0)) * d0_L l')
        _ = finSum m (fun l' => if l = l' then -(d0_L l') else 0) :=
            finSum_congr (fun l' => (m98_ite_one_mul (l = l') (d0_L l')).2)
        _ = -(d0_L l) := finSum_ite_eq m l _
    rw [hL, h_kvl_link l, neg_add_cancel]
  · intro t
    have hT :
        finSum r (fun t' => (if t = t' then (1 : F) else 0) * i_T t') = i_T t := by
      calc finSum r (fun t' => (if t = t' then (1 : F) else 0) * i_T t')
        _ = finSum r (fun t' => if t = t' then i_T t' else 0) :=
            finSum_congr (fun t' => (m98_ite_one_mul (t = t') (i_T t')).1)
        _ = i_T t := finSum_ite_eq r t _
    rw [hT, h_kcl_twig t, add_neg_cancel]
  · intro l t
    have h1 :
        finSum m (fun l' => (if l = l' then (1 : F) else 0) * (-(P.F_loop t l'))) =
        -(P.F_loop t l) := by
      calc finSum m (fun l' => (if l = l' then (1 : F) else 0) * (-(P.F_loop t l')))
        _ = finSum m (fun l' => if l = l' then -(P.F_loop t l') else 0) :=
            finSum_congr (fun l' => (m98_ite_one_mul (l = l') (-(P.F_loop t l'))).1)
        _ = -(P.F_loop t l) := finSum_ite_eq m l _
    have h2 :
        finSum r (fun t' => P.F_loop t' l * (if t = t' then (1 : F) else 0)) =
        P.F_loop t l := by
      calc finSum r (fun t' => P.F_loop t' l * (if t = t' then (1 : F) else 0))
        _ = finSum r (fun t' => if t = t' then P.F_loop t' l else 0) :=
            finSum_congr (fun t' => by rw [mul_ite_zero, mul_one (P.F_loop t' l)])
        _ = P.F_loop t l := finSum_ite_eq r t _
    rw [h1, h2, neg_add_cancel]

/-- Unit differential adjoint port-probe current injection across output port `(p_pos, p_neg)`. -/
def m98_portProbeInjection {V : Nat} (p_pos p_neg : Fin V) (w : Fin V) : F :=
  (if p_neg = w then (1 : F) else 0) - (if p_pos = w then (1 : F) else 0)

/-- **Theorem 98.38 (`m98_portProbeInjection_dot_potential`)**:
    Pairing `dphi` against `m98_portProbeInjection p_pos p_neg` extracts `-(dphi p_pos - dphi p_neg)`. -/
theorem m98_portProbeInjection_dot_potential {V : Nat}
    (dphi : Fin V → F) (p_pos p_neg : Fin V) :
    dot dphi (m98_portProbeInjection p_pos p_neg) = -(dphi p_pos - dphi p_neg) := by
  unfold dot m98_portProbeInjection
  calc finSum V (fun w =>
        dphi w * ((if p_neg = w then (1 : F) else 0) - (if p_pos = w then (1 : F) else 0)))
    _ = finSum V (fun w =>
        (if p_neg = w then dphi w else 0) - (if p_pos = w then dphi w else 0)) :=
        finSum_congr (fun w => by
          rw [mul_sub, mul_ite_zero, mul_ite_zero, mul_one (dphi w)])
    _ = finSum V (fun w => if p_neg = w then dphi w else 0) -
        finSum V (fun w => if p_pos = w then dphi w else 0) := finSum_sub V _ _
    _ = dphi p_neg - dphi p_pos := by
        rw [finSum_ite_eq V p_neg dphi, finSum_ite_eq V p_pos dphi]
    _ = -(dphi p_pos - dphi p_neg) := (neg_sub (dphi p_pos) (dphi p_neg)).symm

/-- **Flagship Theorem 98.39 (`invented_m98_adjoint_network_topological_sensitivity_gradient_theorem`)**:
    **Director–Rohrer (1969) Adjoint Network All-Branch Topological Sensitivity Gradient Theorem**:
    Using cross-network Tellegen orthogonality between nominal network `(v, i)` and ONE single
    adjoint solve `(v_adj, i_adj)` on `G : CircuitGraph V E`, proves both the exact first-order
    all-branch sensitivity gradient `ΔV_port = ∑_e v_adj_e * ΔG_e * v_e` AND the exact all-orders
    finite-perturbation identity `ΔV_port = ∑_e v_adj_e * ΔG_e * v_pert_e` across ALL `E` branches! -/
theorem invented_m98_adjoint_network_topological_sensitivity_gradient_theorem
    {V E : Nat} (G : CircuitGraph V E) (g dg : Fin E → F)
    (I_src : Fin V → F) (p_pos p_neg : Fin V)
    (phi : Fin V → F) (v i : Fin E → F)
    (phi_adj : Fin V → F) (v_adj i_adj : Fin E → F)
    (h_kvl : ∀ e : Fin E, v e = coboundary G phi e)
    (h_kcl : ∀ w : Fin V, divergence G i w = I_src w)
    (h_ohm : ∀ e : Fin E, i e = g e * v e)
    (h_kvl_adj : ∀ e : Fin E, v_adj e = coboundary G phi_adj e)
    (h_kcl_adj : ∀ w : Fin V, divergence G i_adj w = m98_portProbeInjection p_pos p_neg w)
    (h_ohm_adj : ∀ e : Fin E, i_adj e = g e * v_adj e) :
    (∀ (dphi : Fin V → F) (dv di : Fin E → F),
      (∀ e : Fin E, dv e = coboundary G dphi e) →
      (∀ w : Fin V, divergence G di w = 0) →
      (∀ e : Fin E, di e = g e * dv e + dg e * v e) →
      dphi p_pos - dphi p_neg = finSum E (fun e => v_adj e * dg e * v e)) ∧
    (∀ (phi_pert : Fin V → F) (v_pert i_pert : Fin E → F),
      (∀ e : Fin E, v_pert e = coboundary G phi_pert e) →
      (∀ w : Fin V, divergence G i_pert w = I_src w) →
      (∀ e : Fin E, i_pert e = (g e + dg e) * v_pert e) →
      (phi_pert p_pos - phi_pert p_neg) - (phi p_pos - phi p_neg) =
        finSum E (fun e => v_adj e * dg e * v_pert e)) := by
  refine ⟨?_, ?_⟩
  · intro dphi dv di h_dv h_di_div h_di_ohm
    have h_vadj_di : dot v_adj di = 0 :=
      invented_m98_cutspace_cyclespace_universal_tellegen_orthogonality
        G phi_adj v_adj di h_kvl_adj h_di_div
    have h_dv_iadj : dot dv i_adj = -(dphi p_pos - dphi p_neg) := by
      calc dot dv i_adj
        _ = dot (coboundary G dphi) i_adj := finSum_congr (fun e => by rw [h_dv e])
        _ = dot dphi (divergence G i_adj) := discrete_green_gauss G dphi i_adj
        _ = dot dphi (m98_portProbeInjection p_pos p_neg) := finSum_congr (fun w => by rw [h_kcl_adj w])
        _ = -(dphi p_pos - dphi p_neg) := m98_portProbeInjection_dot_potential dphi p_pos p_neg
    have h_diff : dot v_adj di - dot dv i_adj = finSum E (fun e => v_adj e * dg e * v e) := by
      unfold dot
      rw [← finSum_sub]
      apply finSum_congr
      intro e
      rw [h_di_ohm e, h_ohm_adj e, mul_add (v_adj e) (g e * dv e) (dg e * v e)]
      have h_cancel : v_adj e * (g e * dv e) = dv e * (g e * v_adj e) := by
        rw [← mul_assoc (v_adj e) (g e) (dv e),
            ← mul_assoc (dv e) (g e) (v_adj e),
            mul_comm (v_adj e) (g e),
            mul_assoc (g e) (v_adj e) (dv e),
            mul_comm (v_adj e) (dv e),
            ← mul_assoc (g e) (dv e) (v_adj e),
            mul_comm (g e) (dv e)]
      rw [h_cancel, add_comm (dv e * (g e * v_adj e)), add_sub_cancel,
          ← mul_assoc (v_adj e) (dg e) (v e)]
    rw [h_vadj_di, h_dv_iadj, sub_eq_add_neg 0, zero_add, neg_neg] at h_diff
    exact h_diff
  · intro phi_pert v_pert i_pert h_kvl_p h_kcl_p h_ohm_p
    let dphi : Fin V → F := fun w => phi_pert w - phi w
    let dv : Fin E → F := fun e => v_pert e - v e
    let di : Fin E → F := fun e => i_pert e - i e
    have h_dv : ∀ e : Fin E, dv e = coboundary G dphi e := by
      intro e
      show v_pert e - v e = coboundary G (fun w => phi_pert w - phi w) e
      rw [h_kvl_p e, h_kvl e, m98_coboundary_sub]
    have h_di_div : ∀ w : Fin V, divergence G di w = 0 := by
      intro w
      show divergence G (fun e => i_pert e - i e) w = 0
      rw [m98_divergence_sub, h_kcl_p w, h_kcl w, sub_self]
    have h_vadj_di : dot v_adj di = 0 :=
      invented_m98_cutspace_cyclespace_universal_tellegen_orthogonality
        G phi_adj v_adj di h_kvl_adj h_di_div
    have h_dv_iadj : dot dv i_adj = -(dphi p_pos - dphi p_neg) := by
      calc dot dv i_adj
        _ = dot (coboundary G dphi) i_adj := finSum_congr (fun e => by rw [h_dv e])
        _ = dot dphi (divergence G i_adj) := discrete_green_gauss G dphi i_adj
        _ = dot dphi (m98_portProbeInjection p_pos p_neg) := finSum_congr (fun w => by rw [h_kcl_adj w])
        _ = -(dphi p_pos - dphi p_neg) := m98_portProbeInjection_dot_potential dphi p_pos p_neg
    have h_diff : dot v_adj di - dot dv i_adj =
        finSum E (fun e => v_adj e * dg e * v_pert e) := by
      unfold dot
      rw [← finSum_sub]
      apply finSum_congr
      intro e
      show v_adj e * (i_pert e - i e) - (v_pert e - v e) * i_adj e = v_adj e * dg e * v_pert e
      rw [h_ohm_p e, h_ohm e, h_ohm_adj e, add_mul (g e) (dg e) (v_pert e)]
      have h_lin : v_adj e * (g e * v_pert e - g e * v e) = (v_pert e - v e) * (g e * v_adj e) := by
        rw [← mul_sub (g e) (v_pert e) (v e),
            ← mul_assoc (v_adj e) (g e) (v_pert e - v e),
            mul_comm (v_adj e) (g e),
            mul_comm (g e * v_adj e) (v_pert e - v e)]
      have h_split :
          (g e * v_pert e + dg e * v_pert e) - g e * v e =
          (g e * v_pert e - g e * v e) + dg e * v_pert e := by
        rw [sub_eq_add_neg, add_comm (g e * v_pert e) (dg e * v_pert e),
            add_assoc (dg e * v_pert e), add_comm (dg e * v_pert e), ← sub_eq_add_neg]
      rw [h_split, mul_add (v_adj e), h_lin,
          add_comm ((v_pert e - v e) * (g e * v_adj e)), add_sub_cancel,
          ← mul_assoc (v_adj e) (dg e) (v_pert e)]
    rw [h_vadj_di, h_dv_iadj, sub_eq_add_neg 0, zero_add, neg_neg] at h_diff
    have h_port :
        dphi p_pos - dphi p_neg =
        (phi_pert p_pos - phi_pert p_neg) - (phi p_pos - phi p_neg) := by
      have h1 :
          (phi_pert p_pos - phi p_pos) - (phi_pert p_neg - phi p_neg) =
          (phi_pert p_pos + (-phi_pert p_neg)) + ((-phi p_pos) + phi p_neg) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
        exact add_add_add_comm _ _ _ _
      have h2 :
          (phi_pert p_pos - phi_pert p_neg) - (phi p_pos - phi p_neg) =
          (phi_pert p_pos + (-phi_pert p_neg)) + ((-phi p_pos) + phi p_neg) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      exact h1.trans h2.symm
    rw [← h_port]
    exact h_diff

/-- **Flagship Theorem 98.40 (`invented_m98_concrete_platonic_icosahedron_petersen_and_k3_foster_witness`)**:
    **Concrete Rational Witness Suite — Asymmetric `(1, 2, 5)` `K_3` Triangle (`7/17 + 12/17 + 15/17 = 2`),
    Tetrahedron `K_4` (`1/2`), 3D Cube (`7/12`), Petersen Graph (`3/5`), & Platonic Icosahedron (`11/30`)**:
    Certifies over ANY `OrderedField F` that on the `(1, 2, 5)` `K_3` triangle,
    `p_1 = 7/17, p_2 = 12/17, p_3 = 15/17` sum identically to `34/17 = 2`, while unit-conductance
    Tetrahedron `K_4`, 3D Cube, Petersen graph, and Platonic Icosahedron evaluate to
    `1/2`, `7/12`, `3/5`, and `11/30` respectively! -/
theorem invented_m98_concrete_platonic_icosahedron_petersen_and_k3_foster_witness :
    let g1 : F := m98_natToF 1
    let g2 : F := m98_natToF 2
    let g5 : F := m98_natToF 5
    let p1 : F := g1 * m98_k3EffectiveResistance g1 g2 g5
    let p2 : F := g2 * m98_k3EffectiveResistance g2 g5 g1
    let p3 : F := g5 * m98_k3EffectiveResistance g5 g1 g2
    (p1 = m98_natToF 7 / m98_natToF 17) ∧
    (p2 = m98_natToF 12 / m98_natToF 17) ∧
    (p3 = m98_natToF 15 / m98_natToF 17) ∧
    (p1 + p2 + p3 = 2) ∧
    (m98_symmetricGraphReff 4 6 (1 : F) = (1 : F) / 2) ∧
    (m98_symmetricGraphReff 8 12 (1 : F) = m98_natToF 7 / m98_natToF 12) ∧
    (m98_symmetricGraphReff 10 15 (1 : F) = m98_natToF 3 / m98_natToF 5) ∧
    (m98_symmetricGraphReff 12 30 (1 : F) = m98_natToF 11 / m98_natToF 30) := by
  dsimp only
  have hn1 : (m98_natToF 1 : F) = 1 := zero_add 1
  have hn2 : (m98_natToF 2 : F) = 2 := by
    show (0 + 1) + 1 = (1 : F) + 1
    rw [zero_add]
  have hpos1 : (0 : F) < m98_natToF 1 := m98_natToF_pos_of_succ 0
  have hpos2 : (0 : F) < m98_natToF 2 := m98_natToF_pos_of_succ 1
  have hpos3 : (0 : F) < m98_natToF 3 := m98_natToF_pos_of_succ 2
  have hpos5 : (0 : F) < m98_natToF 5 := m98_natToF_pos_of_succ 4
  have h17_1 :
      (m98_natToF 1 : F) * m98_natToF 2 + m98_natToF 1 * m98_natToF 5 +
      m98_natToF 2 * m98_natToF 5 = m98_natToF 17 := by
    rw [← m98_natToF_mul 1 2, ← m98_natToF_mul 1 5, ← m98_natToF_mul 2 5,
        ← m98_natToF_add 2 5, ← m98_natToF_add 7 10]
  have h17_2 :
      (m98_natToF 2 : F) * m98_natToF 5 + m98_natToF 2 * m98_natToF 1 +
      m98_natToF 5 * m98_natToF 1 = m98_natToF 17 := by
    rw [← m98_natToF_mul 2 5, ← m98_natToF_mul 2 1, ← m98_natToF_mul 5 1,
        ← m98_natToF_add 10 2, ← m98_natToF_add 12 5]
  have h17_3 :
      (m98_natToF 5 : F) * m98_natToF 1 + m98_natToF 5 * m98_natToF 2 +
      m98_natToF 1 * m98_natToF 2 = m98_natToF 17 := by
    rw [← m98_natToF_mul 5 1, ← m98_natToF_mul 5 2, ← m98_natToF_mul 1 2,
        ← m98_natToF_add 5 10, ← m98_natToF_add 15 2]
  have h_mul_num : ∀ (a b d : F), a * (b / d) = (a * b) / d := by
    intro a b d
    rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
  have hp1 :
      (m98_natToF 1 : F) * m98_k3EffectiveResistance (m98_natToF 1) (m98_natToF 2) (m98_natToF 5) =
      m98_natToF 7 / m98_natToF 17 := by
    rw [m98_k3_effective_resistance_spanning_tree_ratio hpos1 hpos2 hpos5,
        h17_1, ← m98_natToF_add 2 5, h_mul_num, ← m98_natToF_mul 1 7]
  have hp2 :
      (m98_natToF 2 : F) * m98_k3EffectiveResistance (m98_natToF 2) (m98_natToF 5) (m98_natToF 1) =
      m98_natToF 12 / m98_natToF 17 := by
    rw [m98_k3_effective_resistance_spanning_tree_ratio hpos2 hpos5 hpos1,
        h17_2, ← m98_natToF_add 5 1, h_mul_num, ← m98_natToF_mul 2 6]
  have hp3 :
      (m98_natToF 5 : F) * m98_k3EffectiveResistance (m98_natToF 5) (m98_natToF 1) (m98_natToF 2) =
      m98_natToF 15 / m98_natToF 17 := by
    rw [m98_k3_effective_resistance_spanning_tree_ratio hpos5 hpos1 hpos2,
        h17_3, ← m98_natToF_add 1 2, h_mul_num, ← m98_natToF_mul 5 3]
  have hp_sum :
      (m98_natToF 1 : F) * m98_k3EffectiveResistance (m98_natToF 1) (m98_natToF 2) (m98_natToF 5) +
      m98_natToF 2 * m98_k3EffectiveResistance (m98_natToF 2) (m98_natToF 5) (m98_natToF 1) +
      m98_natToF 5 * m98_k3EffectiveResistance (m98_natToF 5) (m98_natToF 1) (m98_natToF 2) = 2 :=
    invented_m98_foster_theorem_arbitrary_conductance_triangle_k3_exact_two hpos1 hpos2 hpos5
  have hk4 : m98_symmetricGraphReff 4 6 (1 : F) = (1 : F) / 2 := by
    unfold m98_symmetricGraphReff
    rw [m98_natToF_succ_sub_one 3, mul_one]
    have h13 : (m98_natToF 3 : F) = m98_natToF 1 * m98_natToF 3 := m98_natToF_mul 1 3
    have h23 : (m98_natToF 6 : F) = m98_natToF 2 * m98_natToF 3 := m98_natToF_mul 2 3
    rw [h13, h23,
        m98_div_cancel_common_right (m98_natToF 1) (ne_of_gt hpos2) (ne_of_gt hpos3),
        hn1, hn2]
  have hcube : m98_symmetricGraphReff 8 12 (1 : F) = m98_natToF 7 / m98_natToF 12 := by
    unfold m98_symmetricGraphReff
    rw [m98_natToF_succ_sub_one 7, mul_one]
  have hpetersen : m98_symmetricGraphReff 10 15 (1 : F) = m98_natToF 3 / m98_natToF 5 := by
    unfold m98_symmetricGraphReff
    rw [m98_natToF_succ_sub_one 9, mul_one]
    have h9 : (m98_natToF 9 : F) = m98_natToF 3 * m98_natToF 3 := m98_natToF_mul 3 3
    have h15 : (m98_natToF 15 : F) = m98_natToF 5 * m98_natToF 3 := m98_natToF_mul 5 3
    rw [h9, h15]
    exact m98_div_cancel_common_right (m98_natToF 3) (ne_of_gt hpos5) (ne_of_gt hpos3)
  have hicosa : m98_symmetricGraphReff 12 30 (1 : F) = m98_natToF 11 / m98_natToF 30 := by
    unfold m98_symmetricGraphReff
    rw [m98_natToF_succ_sub_one 11, mul_one]
  exact ⟨hp1, hp2, hp3, hp_sum, hk4, hcube, hpetersen, hicosa⟩

end HodgeHelmholtzGraphCohomologyCutspaceCyclespaceAndFosterTraceIdentityModule
