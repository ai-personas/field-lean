import FieldLean.Circuits.GraphHodgeAndSynthesis
import FieldLean.Circuits.IndustrialMagneticsAndBic
import FieldLean.Algebra.HochschildAndMultiSystem
import FieldLean.Analysis.ExponentialHyperbolic
import FieldLean.Analysis.TrigonometryPi
import FieldLean.Analysis.RiemannIntegralFTC

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-! ## Bottom-Up Constructive Derivations of Four Physical Laws (Issue #4 Fix)

Constructively derives from microscopic, combinatorial, and graph-theoretic foundations—with
ZERO smuggled physical-law hypotheses (`h_landauer`, `h_second_law`, `h_carnot_step`, `h_foster`)
and ZERO axioms (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`):
1. **Landauer–Szilard Microscopic Phase-Space Erasure**: injective Liouville reset on
   `Bool × Fin M → Bool × Fin M_out` forces `2 * M ≤ M_out` (and `2^k * M ≤ M_out` for `k` bits),
   deriving `h_landauer` for `invented_ee_szilard_landauer_information_fuel_work_and_erasure_ledger`.
2. **Single-Bath Detailed-Balance Perpetual-Motion No-Go**: Ohmic `CircuitGraph` with passive
   conductances `g ≥ 0` and uniform equilibrium `V_nernst = 0` derives `0 ≤ -(W_elec / T0)` via
   `discrete_green_gauss` (Tellegen adjointness), discharging `h_second_law` of
   `invented_m95_single_equilibrium_salinity_bath_clausius_perpetual_motion_nogo`.
3. **Two-Bath MIM Rectenna Stepwise & Multi-Cycle Carnot Bound**: non-negative irreversibility
   `σ_irr k = G_loss k * sq (V_op k) / T_rect k ≥ 0` and exact energy–entropy flux equations derive
   `h_carnot_step` of `invented_m88_multi_cycle_waste_heat_rectenna_energy_harvest_trajectory`.
4. **Foster Edge-Transitive Effective-Resistance Trace**: exact KCL/KVL solutions on the arbitrary
   `(N + 2)`-vertex complete graph `K_{N+2}` and `(N + 2)`-vertex cycle graph `C_{N+2}` derive
   `E_num * (G_0 * R_eff) = V_num - 1`, discharging `h_foster` of
   `invented_m108_universal_foster_edge_transitive_closed_form_resistance`.
-/

/-! ### Part 0: Zero-Axiom `Nat` and `m88_natCast` Helpers (`Init`-Only) -/

/-- Zero-axiom trichotomy for `Nat` (`a < b ∨ a = b ∨ b < a`). -/
private theorem nat_trichotomy_bu : ∀ (a b : Nat), a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (Nat.zero_lt_succ b)
  | a + 1, 0 => Or.inr (Or.inr (Nat.zero_lt_succ a))
  | a + 1, b + 1 =>
    match nat_trichotomy_bu a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_lt_succ h))

/-- Zero-axiom totality `a ≤ b ∨ b < a` for `Nat`. -/
private theorem nat_le_or_gt_bu (a b : Nat) : a ≤ b ∨ b < a :=
  match nat_trichotomy_bu a b with
  | Or.inl h => Or.inl (Nat.le_of_lt h)
  | Or.inr (Or.inl h) => Or.inl (h ▸ Nat.le_refl a)
  | Or.inr (Or.inr h) => Or.inr h

/-- Zero-axiom `m88_natCast (n + 1) - 1 = m88_natCast n`. -/
private theorem natCast_succ_sub_one {F : Type u} [OrderedField F] (n : Nat) :
    (m88_natCast (n + 1) : F) - 1 = m88_natCast n :=
  add_sub_cancel (m88_natCast n) 1

/-- Zero-axiom `ite` elimination without `propext` (avoids `if_pos`/`if_neg`). -/
private theorem ite_eq_then {p : Prop} {inst : Decidable p} {α : Type u} {a b : α} (hp : p) :
    (@ite α p inst a b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hp)

private theorem ite_eq_else {p : Prop} {inst : Decidable p} {α : Type u} {a b : α} (hn : ¬p) :
    (@ite α p inst a b) = b := by
  cases inst with
  | isTrue h => exact False.elim (hn h)
  | isFalse _ => rfl

/-- Zero-axiom `dite` elimination without `propext`. -/
private theorem dite_eq_then {p : Prop} {inst : Decidable p} {α : Type u}
    {t : p → α} {e : ¬p → α} (hp : p) :
    (@dite α p inst t e) = t hp := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hp)

private theorem dite_eq_else {p : Prop} {inst : Decidable p} {α : Type u}
    {t : p → α} {e : ¬p → α} (hn : ¬p) :
    (@dite α p inst t e) = e hn := by
  cases inst with
  | isTrue h => exact False.elim (hn h)
  | isFalse _ => rfl

/-- Zero-axiom `Nat` subtraction helpers (replacing `Init` lemmas that depend on `propext`). -/
private theorem nat_succ_sub_succ : ∀ (n m : Nat), (n + 1) - (m + 1) = n - m
  | _, 0 => rfl
  | n, m + 1 => congrArg Nat.pred (nat_succ_sub_succ n m)

private theorem nat_le_sub_of_add_le : ∀ {a b c : Nat}, a + b ≤ c → a ≤ c - b
  | a, 0, c, h => h
  | a, b + 1, 0, h => False.elim (Nat.not_lt_zero (a + b) h)
  | a, b + 1, c + 1, h => by
    rw [nat_succ_sub_succ c b]
    exact nat_le_sub_of_add_le (Nat.le_of_succ_le_succ h)

private theorem nat_sub_sub : ∀ (n m k : Nat), n - (m + k) = n - m - k
  | n, m, 0 => rfl
  | n, m, k + 1 => by
    show n - ((m + k) + 1) = (n - m - k) - 1
    exact congrArg Nat.pred (nat_sub_sub n m k)

private theorem nat_sub_eq_of_eq_add : ∀ {a b c : Nat}, a = c + b → a - b = c
  | a, b, c, h => by
    rw [h]
    exact nat_add_sub_cancel c b

/-! ### Part 1: Bottom-Up Constructive Landauer–Szilard Microscopic Phase-Space Erasure -/

/-- Auxiliary zero-axiom map removing one point `y0 : Fin (m + 1)` from `Fin (m + 1)` into `Fin m`. -/
private def finSkip {m : Nat} (y0 y : Fin (m + 1)) (hne : y.val ≠ y0.val) : Fin m :=
  match Nat.decLt y.val y0.val with
  | isTrue hlt => ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ y0.isLt)⟩
  | isFalse hnot =>
    have hgt : y0.val < y.val :=
      match nat_trichotomy_bu y.val y0.val with
      | Or.inl hl => False.elim (hnot hl)
      | Or.inr (Or.inl he) => False.elim (hne he)
      | Or.inr (Or.inr hg) => hg
    ⟨y.val - 1,
      Nat.lt_of_lt_of_le
        (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le y0.val) hgt) Nat.zero_lt_one)
        (Nat.le_of_lt_succ y.isLt)⟩

private theorem finSkip_inj {m : Nat} (y0 y1 y2 : Fin (m + 1))
    (h1 : y1.val ≠ y0.val) (h2 : y2.val ≠ y0.val)
    (heq : finSkip y0 y1 h1 = finSkip y0 y2 h2) : y1 = y2 := by
  have hv : (finSkip y0 y1 h1).val = (finSkip y0 y2 h2).val := congrArg Fin.val heq
  apply Fin.ext
  cases hd1 : Nat.decLt y1.val y0.val with
  | isTrue hl1 =>
    have h_v1 : (finSkip y0 y1 h1).val = y1.val := by
      unfold finSkip; rw [hd1]
    cases hd2 : Nat.decLt y2.val y0.val with
    | isTrue hl2 =>
      have h_v2 : (finSkip y0 y2 h2).val = y2.val := by
        unfold finSkip; rw [hd2]
      exact h_v1.symm.trans (hv.trans h_v2)
    | isFalse hn2 =>
      have h_v2 : (finSkip y0 y2 h2).val = y2.val - 1 := by
        unfold finSkip; rw [hd2]
      have hg2 : y0.val < y2.val :=
        match nat_trichotomy_bu y2.val y0.val with
        | Or.inl hl => False.elim (hn2 hl)
        | Or.inr (Or.inl he) => False.elim (h2 he)
        | Or.inr (Or.inr hg) => hg
      have hv' : y1.val = y2.val - 1 := h_v1.symm.trans (hv.trans h_v2)
      have h_ge : y0.val ≤ y2.val - 1 := nat_le_sub_of_add_le hg2
      exact False.elim (Nat.lt_irrefl y0.val (Nat.lt_of_le_of_lt (hv' ▸ h_ge) hl1))
  | isFalse hn1 =>
    have h_v1 : (finSkip y0 y1 h1).val = y1.val - 1 := by
      unfold finSkip; rw [hd1]
    have hg1 : y0.val < y1.val :=
      match nat_trichotomy_bu y1.val y0.val with
      | Or.inl hl => False.elim (hn1 hl)
      | Or.inr (Or.inl he) => False.elim (h1 he)
      | Or.inr (Or.inr hg) => hg
    cases hd2 : Nat.decLt y2.val y0.val with
    | isTrue hl2 =>
      have h_v2 : (finSkip y0 y2 h2).val = y2.val := by
        unfold finSkip; rw [hd2]
      have hv' : y1.val - 1 = y2.val := h_v1.symm.trans (hv.trans h_v2)
      have h_ge : y0.val ≤ y1.val - 1 := nat_le_sub_of_add_le hg1
      exact False.elim (Nat.lt_irrefl y0.val (Nat.lt_of_le_of_lt (hv' ▸ h_ge) hl2))
    | isFalse hn2 =>
      have h_v2 : (finSkip y0 y2 h2).val = y2.val - 1 := by
        unfold finSkip; rw [hd2]
      have hg2 : y0.val < y2.val :=
        match nat_trichotomy_bu y2.val y0.val with
        | Or.inl hl => False.elim (hn2 hl)
        | Or.inr (Or.inl he) => False.elim (h2 he)
        | Or.inr (Or.inr hg) => hg
      have hv' : y1.val - 1 = y2.val - 1 := h_v1.symm.trans (hv.trans h_v2)
      have ha1 : y1.val - 1 + 1 = y1.val :=
        nat_sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le y0.val)) hg1)
      have hb1 : y2.val - 1 + 1 = y2.val :=
        nat_sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le y0.val)) hg2)
      exact ha1.symm.trans ((congrArg Nat.succ hv').trans hb1)

/-- **Constructive Finite Pigeonhole / Injection Cardinality Lemma (`Init`-Only, Zero Axioms)**:
    If there exists an injective map `f : Fin n → Fin m`, then `n ≤ m`. -/
theorem fin_inj_card_le : ∀ {n m : Nat} (f : Fin n → Fin m),
    (∀ a b : Fin n, f a = f b → a = b) → n ≤ m
  | 0, m, _, _ => Nat.zero_le m
  | n + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
  | n + 1, m + 1, f, hf => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let y0 : Fin (m + 1) := f last
    have h_ne : ∀ i : Fin n, (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ y0.val := by
      intro i heq
      have h_idx : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = last :=
        hf _ _ (Fin.ext heq)
      exact Nat.ne_of_lt i.isLt (congrArg Fin.val h_idx)
    let g : Fin n → Fin m := fun i =>
      finSkip y0 (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (h_ne i)
    have hg : ∀ a b : Fin n, g a = g b → a = b := by
      intro a b hab
      have h_f_eq : f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ = f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ :=
        finSkip_inj y0 _ _ (h_ne a) (h_ne b) hab
      have h_in_eq : (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (n + 1)) =
                     ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := hf _ _ h_f_eq
      exact Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) h_in_eq)
    exact Nat.succ_le_succ (fin_inj_card_le g hg)

/-- Zero-axiom encoder for `Fin (M + M) → Fin M_out` splitting at `M`. -/
private def splitDoubleEnc {M M_out : Nat}
    (step : Bool × Fin M → Bool × Fin M_out) (i : Fin (M + M)) : Fin M_out :=
  match Nat.decLt i.val M with
  | isTrue hlt => (step (false, ⟨i.val, hlt⟩)).2
  | isFalse hnot =>
    have hge : M ≤ i.val :=
      match nat_le_or_gt_bu M i.val with
      | Or.inl hg => hg
      | Or.inr hl => False.elim (hnot hl)
    (step (true, ⟨i.val - M,
      Nat.lt_of_add_lt_add_right (by rw [nat_sub_add_cancel hge]; exact i.isLt)⟩)).2

/-- **Bottom-Up 1-Bit Microscopic Phase-Space Doubling (Zero Axioms)**:
    Any injective (Liouville-reversible) microscopic evolution `step : Bool × Fin M → Bool × Fin M_out`
    that erases the logical bit to `false` forces the thermal bath microstate count to at least double:
    `2 * M ≤ M_out`. -/
theorem landauer_1bit_microstate_doubling
    {M M_out : Nat}
    (step : Bool × Fin M → Bool × Fin M_out)
    (h_inj : ∀ s1 s2, step s1 = step s2 → s1 = s2)
    (h_reset : ∀ b ω, (step (b, ω)).1 = false) :
    2 * M ≤ M_out := by
  have h_pair_eq : ∀ (b1 b2 : Bool) (w1 w2 : Fin M),
      (step (b1, w1)).2 = (step (b2, w2)).2 → (b1, w1) = (b2, w2) := by
    intro b1 b2 w1 w2 hw
    apply h_inj
    cases h1 : step (b1, w1) with
    | mk o1 u1 =>
      cases h2 : step (b2, w2) with
      | mk o2 u2 =>
        have ho1 : o1 = false := by
          have := h_reset b1 w1; rw [h1] at this; exact this
        have ho2 : o2 = false := by
          have := h_reset b2 w2; rw [h2] at this; exact this
        have hu : u1 = u2 := by rw [h1, h2] at hw; exact hw
        rw [ho1, ho2, hu]
  have h_enc_inj : ∀ a b : Fin (M + M),
      splitDoubleEnc step a = splitDoubleEnc step b → a = b := by
    intro a b hab
    cases ha : Nat.decLt a.val M with
    | isTrue hla =>
      have h_ea : splitDoubleEnc step a = (step (false, ⟨a.val, hla⟩)).2 := by
        unfold splitDoubleEnc; rw [ha]
      cases hb : Nat.decLt b.val M with
      | isTrue hlb =>
        have h_eb : splitDoubleEnc step b = (step (false, ⟨b.val, hlb⟩)).2 := by
          unfold splitDoubleEnc; rw [hb]
        have hp := h_pair_eq false false _ _ (h_ea.symm.trans (hab.trans h_eb))
        exact Fin.ext (show a.val = b.val from congrArg (fun p : Bool × Fin M => p.2.val) hp)
      | isFalse hnb =>
        have hgb : M ≤ b.val :=
          match nat_le_or_gt_bu M b.val with | Or.inl hg => hg | Or.inr hl => False.elim (hnb hl)
        have h_eb : splitDoubleEnc step b = (step (true, ⟨b.val - M,
            Nat.lt_of_add_lt_add_right (by rw [nat_sub_add_cancel hgb]; exact b.isLt)⟩)).2 := by
          unfold splitDoubleEnc; rw [hb]
        have hp := h_pair_eq false true _ _ (h_ea.symm.trans (hab.trans h_eb))
        have hb_contra : false = true := congrArg Prod.fst hp
        cases hb_contra
    | isFalse hna =>
      have hga : M ≤ a.val :=
        match nat_le_or_gt_bu M a.val with | Or.inl hg => hg | Or.inr hl => False.elim (hna hl)
      have h_ea : splitDoubleEnc step a = (step (true, ⟨a.val - M,
          Nat.lt_of_add_lt_add_right (by rw [nat_sub_add_cancel hga]; exact a.isLt)⟩)).2 := by
        unfold splitDoubleEnc; rw [ha]
      cases hb : Nat.decLt b.val M with
      | isTrue hlb =>
        have h_eb : splitDoubleEnc step b = (step (false, ⟨b.val, hlb⟩)).2 := by
          unfold splitDoubleEnc; rw [hb]
        have hp := h_pair_eq true false _ _ (h_ea.symm.trans (hab.trans h_eb))
        have hb_contra : true = false := congrArg Prod.fst hp
        cases hb_contra
      | isFalse hnb =>
        have hgb : M ≤ b.val :=
          match nat_le_or_gt_bu M b.val with | Or.inl hg => hg | Or.inr hl => False.elim (hnb hl)
        have h_eb : splitDoubleEnc step b = (step (true, ⟨b.val - M,
            Nat.lt_of_add_lt_add_right (by rw [nat_sub_add_cancel hgb]; exact b.isLt)⟩)).2 := by
          unfold splitDoubleEnc; rw [hb]
        have hp := h_pair_eq true true _ _ (h_ea.symm.trans (hab.trans h_eb))
        have hs : a.val - M = b.val - M := congrArg (fun p : Bool × Fin M => p.2.val) hp
        exact Fin.ext ((nat_sub_add_cancel hga).symm.trans
          ((congrArg (· + M) hs).trans (nat_sub_add_cancel hgb)))
  have h_le : M + M ≤ M_out := fin_inj_card_le (splitDoubleEnc step) h_enc_inj
  have h2M : 2 * M = M + M := by rw [Nat.succ_mul, Nat.one_mul]
  rw [h2M]
  exact h_le

/-- **No-Go Corollary**: No reversible 1-bit reset to `false` exists without expanding a non-empty
    thermal bath (`M_out = M > 0`). -/
theorem landauer_no_reversible_1bit_reset_same_bath
    {M : Nat} (hM : 0 < M)
    (step : Bool × Fin M → Bool × Fin M)
    (h_inj : ∀ s1 s2, step s1 = step s2 → s1 = s2)
    (h_reset : ∀ b ω, (step (b, ω)).1 = false) :
    False := by
  have h_le : 2 * M ≤ M := landauer_1bit_microstate_doubling step h_inj h_reset
  have h_lt : M < 2 * M := by
    rw [Nat.succ_mul, Nat.one_mul]
    exact Nat.lt_add_of_pos_right hM
  exact Nat.not_lt_of_ge h_le h_lt

/-- **Positive power-of-two helper (`Init`-only)**. -/
private theorem two_pow_pos_nat : ∀ k : Nat, 0 < 2 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (two_pow_pos_nat k) (Nat.zero_lt_succ 1)

/-- **Strict monotonicity of `2 ^ ·` (`Init`-only)**: if `a < b` then `2^a < 2^b`. -/
theorem two_pow_lt_of_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => cases h
  | succ k ih =>
    have ha_le : a ≤ k := Nat.le_of_lt_succ h
    rw [Nat.pow_succ]
    have h_double : 2 ^ k < 2 ^ k * 2 := by
      have hk := two_pow_pos_nat k
      rw [Nat.mul_succ, Nat.mul_one]
      exact Nat.lt_add_of_pos_right hk
    cases nat_trichotomy_bu a k with
    | inl hlt => exact Nat.lt_trans (ih hlt) h_double
    | inr hrest =>
      cases hrest with
      | inl heq => rw [heq]; exact h_double
      | inr hgt => exact False.elim (Nat.not_lt_of_ge ha_le hgt)

/-- Zero-axiom constructive product-to-Fin equivalence `Fin (A * B) → Fin A × Fin B` by recursion on `A`. -/
private def finSplitProd : ∀ {A B : Nat}, Fin (A * B) → Fin A × Fin B
  | 0, _, i => Fin.elim0 (Nat.zero_mul _ ▸ i)
  | A + 1, B, i =>
    have hi_add : i.val < A * B + B := (Nat.succ_mul A B) ▸ i.isLt
    match Nat.decLt i.val (A * B) with
    | isTrue hlt =>
      let p := finSplitProd ⟨i.val, hlt⟩
      (⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, p.2)
    | isFalse hnot =>
      have hge : A * B ≤ i.val :=
        match nat_le_or_gt_bu (A * B) i.val with
        | Or.inl hg => hg
        | Or.inr hl => False.elim (hnot hl)
      (⟨A, Nat.lt_succ_self A⟩,
       ⟨i.val - A * B, Nat.lt_of_add_lt_add_left (by rw [Nat.add_comm, nat_sub_add_cancel hge]; exact hi_add)⟩)

private theorem finSplitProd_lt {A B : Nat} (i : Fin ((A + 1) * B)) (hlt : i.val < A * B) :
    finSplitProd i =
      (⟨(finSplitProd (⟨i.val, hlt⟩ : Fin (A * B))).1.val,
        Nat.lt_succ_of_lt (finSplitProd (⟨i.val, hlt⟩ : Fin (A * B))).1.isLt⟩,
       (finSplitProd (⟨i.val, hlt⟩ : Fin (A * B))).2) := by
  have hd : Nat.decLt i.val (A * B) = isTrue hlt := by
    cases h : Nat.decLt i.val (A * B) with
    | isTrue _ => rfl
    | isFalse hn => exact False.elim (hn hlt)
  change (match Nat.decLt i.val (A * B) with
          | isTrue h =>
            let p := finSplitProd (⟨i.val, h⟩ : Fin (A * B))
            ((⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, p.2) : Fin (A + 1) × Fin B)
          | isFalse hnot =>
            have hge : A * B ≤ i.val :=
              match nat_le_or_gt_bu (A * B) i.val with
              | Or.inl hg => hg
              | Or.inr hl => False.elim (hnot hl)
            ((⟨A, Nat.lt_succ_self A⟩,
              ⟨i.val - A * B, Nat.lt_of_add_lt_add_left (by rw [Nat.add_comm, nat_sub_add_cancel hge]; exact (Nat.succ_mul A B) ▸ i.isLt)⟩) : Fin (A + 1) × Fin B)) = _
  rw [hd]

private theorem finSplitProd_ge {A B : Nat} (i : Fin ((A + 1) * B)) (hnot : ¬ i.val < A * B) :
    have hge : A * B ≤ i.val :=
      match nat_le_or_gt_bu (A * B) i.val with
      | Or.inl hg => hg
      | Or.inr hl => False.elim (hnot hl)
    finSplitProd i =
      (⟨A, Nat.lt_succ_self A⟩,
       ⟨i.val - A * B, Nat.lt_of_add_lt_add_left (by rw [Nat.add_comm, nat_sub_add_cancel hge]; exact (Nat.succ_mul A B) ▸ i.isLt)⟩) := by
  have hd : Nat.decLt i.val (A * B) = isFalse hnot := by
    cases h : Nat.decLt i.val (A * B) with
    | isTrue ht => exact False.elim (hnot ht)
    | isFalse _ => rfl
  change (match Nat.decLt i.val (A * B) with
          | isTrue h =>
            let p := finSplitProd (⟨i.val, h⟩ : Fin (A * B))
            ((⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, p.2) : Fin (A + 1) × Fin B)
          | isFalse hnot' =>
            have hge : A * B ≤ i.val :=
              match nat_le_or_gt_bu (A * B) i.val with
              | Or.inl hg => hg
              | Or.inr hl => False.elim (hnot' hl)
            ((⟨A, Nat.lt_succ_self A⟩,
              ⟨i.val - A * B, Nat.lt_of_add_lt_add_left (by rw [Nat.add_comm, nat_sub_add_cancel hge]; exact (Nat.succ_mul A B) ▸ i.isLt)⟩) : Fin (A + 1) × Fin B)) = _
  rw [hd]

private theorem finSplitProd_inj : ∀ {A B : Nat} (a b : Fin (A * B)),
    finSplitProd a = finSplitProd b → a = b
  | 0, _, a, _, _ => Fin.elim0 (Nat.zero_mul _ ▸ a)
  | A + 1, B, a, b, heq => by
    cases ha : Nat.decLt a.val (A * B) with
    | isTrue hla =>
      have h_pa := finSplitProd_lt a hla
      cases hb : Nat.decLt b.val (A * B) with
      | isTrue hlb =>
        have h_pb := finSplitProd_lt b hlb
        have h_eq' := h_pa.symm.trans (heq.trans h_pb)
        have h1 : (finSplitProd (⟨a.val, hla⟩ : Fin (A * B))).1 =
                  (finSplitProd (⟨b.val, hlb⟩ : Fin (A * B))).1 :=
          Fin.ext (congrArg (fun p : Fin (A + 1) × Fin B => p.1.val) h_eq')
        have h2 : (finSplitProd (⟨a.val, hla⟩ : Fin (A * B))).2 =
                  (finSplitProd (⟨b.val, hlb⟩ : Fin (A * B))).2 :=
          congrArg (fun p : Fin (A + 1) × Fin B => p.2) h_eq'
        have h_sub : (⟨a.val, hla⟩ : Fin (A * B)) = ⟨b.val, hlb⟩ :=
          finSplitProd_inj _ _ (Prod.ext h1 h2)
        exact Fin.ext (congrArg (fun x : Fin (A * B) => x.val) h_sub)
      | isFalse hnb =>
        have h_pb := finSplitProd_ge b hnb
        have h_eq' := h_pa.symm.trans (heq.trans h_pb)
        have hf : (finSplitProd (⟨a.val, hla⟩ : Fin (A * B))).1.val = A :=
          congrArg (fun p : Fin (A + 1) × Fin B => p.1.val) h_eq'
        exact False.elim (Nat.ne_of_lt (finSplitProd (⟨a.val, hla⟩ : Fin (A * B))).1.isLt hf)
    | isFalse hna =>
      have hga : A * B ≤ a.val :=
        match nat_le_or_gt_bu (A * B) a.val with | Or.inl hg => hg | Or.inr hl => False.elim (hna hl)
      have h_pa := finSplitProd_ge a hna
      cases hb : Nat.decLt b.val (A * B) with
      | isTrue hlb =>
        have h_pb := finSplitProd_lt b hlb
        have h_eq' := h_pa.symm.trans (heq.trans h_pb)
        have hf : A = (finSplitProd (⟨b.val, hlb⟩ : Fin (A * B))).1.val :=
          congrArg (fun p : Fin (A + 1) × Fin B => p.1.val) h_eq'
        exact False.elim (Nat.ne_of_lt (finSplitProd (⟨b.val, hlb⟩ : Fin (A * B))).1.isLt hf.symm)
      | isFalse hnb =>
        have hgb : A * B ≤ b.val :=
          match nat_le_or_gt_bu (A * B) b.val with | Or.inl hg => hg | Or.inr hl => False.elim (hnb hl)
        have h_pb := finSplitProd_ge b hnb
        have h_eq' := h_pa.symm.trans (heq.trans h_pb)
        have hs : a.val - A * B = b.val - A * B :=
          congrArg (fun p : Fin (A + 1) × Fin B => p.2.val) h_eq'
        exact Fin.ext ((nat_sub_add_cancel hga).symm.trans
          ((congrArg (· + A * B) hs).trans (nat_sub_add_cancel hgb)))

/-- **Exact `k`-Bit Microscopic Phase-Space Expansion (Zero Axioms)**:
    Any injective evolution `step : Fin (2^k) × Fin M → Fin (2^k) × Fin M_out` resetting all `k`
    logical bits to state `0` forces `2^k * M ≤ M_out`. -/
theorem landauer_kbit_microstate_expansion
    {k M M_out : Nat}
    (step : Fin (2 ^ k) × Fin M → Fin (2 ^ k) × Fin M_out)
    (h_inj : ∀ s1 s2, step s1 = step s2 → s1 = s2)
    (h_reset : ∀ x ω, (step (x, ω)).1 = ⟨0, two_pow_pos_nat k⟩) :
    2 ^ k * M ≤ M_out := by
  let enc : Fin (2 ^ k * M) → Fin M_out := fun i => (step (finSplitProd i)).2
  have h_enc_inj : ∀ a b : Fin (2 ^ k * M), enc a = enc b → a = b := by
    intro a b hab
    apply finSplitProd_inj
    apply h_inj
    cases h1 : step (finSplitProd a) with
    | mk x1 w1 =>
      cases h2 : step (finSplitProd b) with
      | mk x2 w2 =>
        have hx1 : x1 = ⟨0, two_pow_pos_nat k⟩ := by
          have := h_reset (finSplitProd a).1 (finSplitProd a).2
          rw [h1] at this; exact this
        have hx2 : x2 = ⟨0, two_pow_pos_nat k⟩ := by
          have := h_reset (finSplitProd b).1 (finSplitProd b).2
          rw [h2] at this; exact this
        have hw : w1 = w2 := by
          dsimp only [enc] at hab; rw [h1, h2] at hab; exact hab
        rw [hx1, hx2, hw]
  exact fin_inj_card_le enc h_enc_inj

/-- Zero-axiom constructive proof that `a ≤ b → (m88_natCast a : F) ≤ m88_natCast b`. -/
theorem m88_natCast_le_of_le {F : Type u} [OrderedField F] : ∀ {a b : Nat}, a ≤ b →
    (m88_natCast a : F) ≤ m88_natCast b
  | 0, 0, _ => le_refl _
  | 0, b + 1, _ => by
    have h_step : (m88_natCast b : F) < m88_natCast b + 1 := by
      have h1 := OrderedField.add_lt_add_left (OrderedField.zero_lt_one : (0 : F) < 1) (m88_natCast b)
      change m88_natCast b + (0 : F) < m88_natCast b + 1 at h1
      rw [add_zero] at h1; exact h1
    cases (le_iff_lt_or_eq (m88_natCast 0 : F) (m88_natCast b)).mp (m88_natCast_le_of_le (Nat.zero_le b)) with
    | inl hlt => exact le_of_lt (OrderedField.lt_trans hlt h_step)
    | inr heq => rw [heq]; exact le_of_lt h_step
  | a + 1, 0, h => False.elim (Nat.not_lt_zero a h)
  | a + 1, b + 1, h => by
    have ih : (m88_natCast a : F) ≤ m88_natCast b := m88_natCast_le_of_le (Nat.le_of_succ_le_succ h)
    cases (le_iff_lt_or_eq (m88_natCast a : F) (m88_natCast b)).mp ih with
    | inl hlt =>
      have h1 := OrderedField.add_lt_add_left hlt (1 : F)
      rw [add_comm 1 (m88_natCast a), add_comm 1 (m88_natCast b)] at h1
      exact le_of_lt h1
    | inr heq =>
      show (m88_natCast a : F) + 1 ≤ m88_natCast b + 1
      rw [heq]; exact le_refl _

/-- **Bottom-Up Constructive Landauer–Szilard Ledger (ZERO `h_landauer` hypothesis!)**:
    Given an injective `n`-bit reset `step : Fin (2^n) × Fin M → Fin (2^n) × Fin M_out` (`0 < n`, `0 < M`)
    coupled to a bath Hamiltonian whose accessible microstates satisfy `M_out ≤ 2^d_bath * M`
    (bath energy cost `W_erase = d_bath * E_bit`), **derives** `n ≤ d_bath` and `n * E_bit ≤ W_erase`
    from Liouville phase-space injectivity, and discharges `h_landauer` of
    `invented_ee_szilard_landauer_information_fuel_work_and_erasure_ledger`. -/
theorem bottom_up_landauer_szilard_erasure_ledger {F : Type u} [OrderedField F]
    {n d_bath M M_out : Nat} {E_bit : F}
    (hn : 0 < n) (hM : 0 < M) (hE : (0 : F) < E_bit)
    (step : Fin (2 ^ n) × Fin M → Fin (2 ^ n) × Fin M_out)
    (h_inj : ∀ s1 s2, step s1 = step s2 → s1 = s2)
    (h_reset : ∀ x ω, (step (x, ω)).1 = ⟨0, two_pow_pos_nat n⟩)
    (h_bath_cap : M_out ≤ 2 ^ d_bath * M) :
    let N_bits : F := m88_natCast n
    let W_erase : F := m88_natCast d_bath * E_bit
    let W_extracted : F := N_bits * E_bit
    (2 ^ n * M ≤ M_out) ∧
    (n ≤ d_bath) ∧
    (N_bits * E_bit ≤ W_erase) ∧
    ((0 : F) < W_extracted) ∧
    (W_extracted - W_erase ≤ 0) := by
  dsimp only
  have h_expand : 2 ^ n * M ≤ M_out := landauer_kbit_microstate_expansion step h_inj h_reset
  have h_pow_le : 2 ^ n * M ≤ 2 ^ d_bath * M := Nat.le_trans h_expand h_bath_cap
  have h_nd : n ≤ d_bath :=
    match nat_le_or_gt_bu n d_bath with
    | Or.inl hle => hle
    | Or.inr hgt =>
      False.elim (Nat.not_lt_of_ge h_pow_le (Nat.mul_lt_mul_of_pos_right (two_pow_lt_of_lt hgt) hM))
  have h_cast_le : (m88_natCast n : F) ≤ m88_natCast d_bath := m88_natCast_le_of_le h_nd
  have h_landauer_derived : (m88_natCast n : F) * E_bit ≤ m88_natCast d_bath * E_bit := by
    cases (le_iff_lt_or_eq (m88_natCast n : F) (m88_natCast d_bath)).mp h_cast_le with
    | inl hlt => exact le_of_lt (mul_lt_mul_of_pos_right hlt hE)
    | inr heq => rw [heq]; exact le_refl _
  have hN_pos : (0 : F) < m88_natCast n := (m88_natCast_ring_and_order_laws (F := F)).2.2.2 n hn
  have h_net : (m88_natCast n : F) * E_bit - m88_natCast d_bath * E_bit ≤ 0 := by
    have h_nn : (0 : F) ≤ m88_natCast d_bath * E_bit - m88_natCast n * E_bit :=
      hyst_sub_nonneg_iff.mpr h_landauer_derived
    apply hyst_sub_nonneg_iff.mp
    rw [sub_eq_add_neg 0 _, zero_add, neg_sub]
    exact h_nn
  exact ⟨h_expand, h_nd, h_landauer_derived, OrderedField.mul_pos hN_pos hE, h_net⟩

/-! ### Part 2: Bottom-Up Constructive Single-Bath Detailed-Balance Perpetual-Motion No-Go -/

/-- Non-negativity of `sq x` in any `OrderedField F` (`Init`-only). -/
private theorem sq_nonneg_of_ordered {F : Type u} [OrderedField F] (x : F) : (0 : F) ≤ sq x := by
  cases OrderedField.lt_trichotomy 0 x with
  | inl hp => exact le_of_lt (sq_pos_of_ne_zero (ne_of_gt hp))
  | inr hrest =>
    cases hrest with
    | inl h0 => unfold sq; rw [← h0, mul_zero]; exact le_refl 0
    | inr hn => exact le_of_lt (sq_pos_of_ne_zero (by intro hx; rw [hx] at hn; exact OrderedField.lt_irrefl 0 hn))

/-- **Bottom-Up Constructive Single-Bath Perpetual-Motion No-Go (ZERO `h_second_law` hypothesis!)**:
    Starting ONLY from an arbitrary `CircuitGraph V E`, passive branch conductances `g ≥ 0`,
    uniform single-bath equilibrium `V_nernst = 0`, Ohmic branch currents
    `i e = g e * (coboundary G φ e + V_nernst)`, and KCL port balance `divergence G i = J_port`:
    1. Proves via Tellegen's `discrete_green_gauss` adjointness that
       `dot φ J_port = dot (coboundary G φ) i = finSum E (fun e => g e * sq (coboundary G φ e)) ≥ 0`.
    2. Defines extracted electrical power `W_elec = -(dot (coboundary G φ) i)` and derives
       `0 ≤ -(W_elec / T0)` unconditionally for `T0 > 0`.
    3. Discharges `h_second_law` of
       `invented_m95_single_equilibrium_salinity_bath_clausius_perpetual_motion_nogo` to prove
       `W_elec ≤ 0` and `-(dot φ J_port) ≤ 0` with zero assumed thermodynamic laws! -/
theorem bottom_up_single_bath_clausius_perpetual_motion_nogo {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E)
    (g : Fin E → F) (φ J_port : Fin V → F) (i : Fin E → F)
    (T0 V_nernst : F)
    (hT0 : (0 : F) < T0)
    (hg : ∀ e : Fin E, (0 : F) ≤ g e)
    (h_eq_bath : V_nernst = 0)
    (h_ohm : ∀ e : Fin E, i e = g e * (coboundary G φ e + V_nernst))
    (h_kcl : ∀ v : Fin V, divergence G i v = J_port v) :
    let W_elec : F := -(dot (coboundary G φ) i)
    (dot φ J_port = finSum E (fun e => g e * sq (coboundary G φ e))) ∧
    ((0 : F) ≤ -(W_elec / T0)) ∧
    (W_elec ≤ 0) ∧
    (-(dot φ J_port) ≤ 0) := by
  dsimp only
  have h_power_eq : dot (coboundary G φ) i = finSum E (fun e => g e * sq (coboundary G φ e)) := by
    unfold dot sq
    apply finSum_congr
    intro e
    rw [h_ohm e, h_eq_bath, add_zero, mul_comm (coboundary G φ e) (g e * coboundary G φ e),
        mul_assoc (g e) (coboundary G φ e) (coboundary G φ e)]
  have h_port_eq : dot φ J_port = dot (coboundary G φ) i := by
    calc dot φ J_port
      _ = dot φ (divergence G i) := finSum_congr (fun v => by rw [h_kcl v])
      _ = dot (coboundary G φ) i := (discrete_green_gauss G φ i).symm
  have h_diss_nn : (0 : F) ≤ dot (coboundary G φ) i := by
    rw [h_power_eq]
    exact finSum_nonneg E (fun e => g e * sq (coboundary G φ e))
      (fun e => mul_nonneg (hg e) (sq_nonneg_of_ordered (coboundary G φ e)))
  have h_sec_law : (0 : F) ≤ -((-(dot (coboundary G φ) i)) / T0) := by
    have h_simp : -((-(dot (coboundary G φ) i)) / T0) = (dot (coboundary G φ) i) / T0 := by
      rw [div_eq_mul_inv, neg_mul, neg_neg, ← div_eq_mul_inv]
    rw [h_simp]
    cases (le_iff_lt_or_eq 0 (dot (coboundary G φ) i)).mp h_diss_nn with
    | inl hp => exact le_of_lt (div_pos hp hT0)
    | inr h0 =>
      rw [← h0, div_eq_mul_inv, zero_mul]
      exact le_refl 0
  have h_w_le : -(dot (coboundary G φ) i) ≤ 0 :=
    (invented_m95_single_equilibrium_salinity_bath_clausius_perpetual_motion_nogo
      G g φ J_port i hT0 hg h_eq_bath h_ohm h_kcl).2.2
  refine ⟨by rw [h_port_eq, h_power_eq], h_sec_law, h_w_le, ?_⟩
  rw [h_port_eq]
  exact h_w_le

/-! ### Part 3: Bottom-Up Constructive Two-Bath MIM Rectenna Stepwise & Multi-Cycle Carnot -/

/-- **Single-Cycle Microscopic Carnot Derivation (ZERO `h_carnot_step` hypothesis!)**:
    From non-negative tunneling/radiative irreversibility
    `σ_irr = (G_loss * sq V_op) / T_rect ≥ 0` (`G_loss ≥ 0`, `0 < T_rect < T_hot`)
    and exact energy/entropy balance:
    - `dE_dc + dQ_cold = dQ_hot`
    - `dQ_cold / T_rect = dQ_hot / T_hot + σ_irr`
    derives `dE_dc ≤ dQ_hot * m88_carnotEfficiency T_hot T_rect` constructively. -/
theorem derive_stepwise_carnot_from_irreversibility {F : Type u} [OrderedField F]
    {dE_dc dQ_hot dQ_cold T_hot T_rect G_loss V_op : F}
    (hTrect : (0 : F) < T_rect) (h_hot : T_rect < T_hot)
    (hGloss : (0 : F) ≤ G_loss)
    (h_energy : dE_dc + dQ_cold = dQ_hot)
    (h_entropy : dQ_cold / T_rect = dQ_hot / T_hot + (G_loss * sq V_op) / T_rect) :
    dE_dc ≤ dQ_hot * m88_carnotEfficiency T_hot T_rect := by
  have hTr_ne : T_rect ≠ 0 := ne_of_gt hTrect
  have hTh_pos : (0 : F) < T_hot := OrderedField.lt_trans hTrect h_hot
  have hTh_ne : T_hot ≠ 0 := ne_of_gt hTh_pos
  have h_qcold : dQ_cold = (dQ_hot / T_hot) * T_rect + G_loss * sq V_op := by
    have hmul : (dQ_cold / T_rect) * T_rect = (dQ_hot / T_hot + (G_loss * sq V_op) / T_rect) * T_rect :=
      congrArg (fun x => x * T_rect) h_entropy
    rw [div_mul_cancel dQ_cold hTr_ne, add_mul, div_mul_cancel (G_loss * sq V_op) hTr_ne] at hmul
    exact hmul
  have h_loss_nn : (0 : F) ≤ G_loss * sq V_op :=
    mul_nonneg hGloss (sq_nonneg_of_ordered V_op)
  have h_carnot_id :
      dQ_hot - (dQ_hot / T_hot) * T_rect = dQ_hot * m88_carnotEfficiency T_hot T_rect := by
    unfold m88_carnotEfficiency
    calc dQ_hot - (dQ_hot / T_hot) * T_rect
      _ = dQ_hot * (T_hot * inv T_hot) - dQ_hot * (T_rect * inv T_hot) := by
          rw [mul_inv_cancel hTh_ne, mul_one, div_eq_mul_inv, mul_assoc dQ_hot (inv T_hot) T_rect,
              mul_comm (inv T_hot) T_rect]
      _ = dQ_hot * (T_hot * inv T_hot - T_rect * inv T_hot) := (mul_sub _ _ _).symm
      _ = dQ_hot * ((T_hot - T_rect) * inv T_hot) := by rw [← sub_mul]
      _ = dQ_hot * ((T_hot - T_rect) / T_hot) := by rw [← div_eq_mul_inv]
  have h_de : dE_dc = dQ_hot - dQ_cold := by
    have hsub : (dE_dc + dQ_cold) - dQ_cold = dQ_hot - dQ_cold :=
      congrArg (fun x => x - dQ_cold) h_energy
    rw [add_sub_cancel] at hsub
    exact hsub
  have h_diff_eq :
      dQ_hot * m88_carnotEfficiency T_hot T_rect - dE_dc = G_loss * sq V_op := by
    let qt : F := (dQ_hot / T_hot) * T_rect
    let ls : F := G_loss * sq V_op
    rw [← h_carnot_id, h_de, h_qcold]
    change (dQ_hot - qt) - (dQ_hot - (qt + ls)) = ls
    calc (dQ_hot - qt) - (dQ_hot - (qt + ls))
      _ = (dQ_hot + (-qt)) + (-(dQ_hot) + (qt + ls)) := by
          rw [sub_eq_add_neg (dQ_hot - qt) _, sub_eq_add_neg dQ_hot qt,
              sub_eq_add_neg dQ_hot (qt + ls), neg_add, neg_neg]
      _ = (dQ_hot + (-dQ_hot)) + ((-qt) + (qt + ls)) := add_add_add_comm _ _ _ _
      _ = 0 + (((-qt) + qt) + ls) := by rw [add_neg_cancel, ← add_assoc (-qt) qt ls]
      _ = ls := by rw [zero_add, neg_add_cancel, zero_add]
  apply hyst_sub_nonneg_iff.mp
  rw [h_diff_eq]
  exact h_loss_nn

/-- **Bottom-Up Constructive Multi-Cycle Waste-Heat Rectenna Trajectory (ZERO `h_carnot_step`!)**:
    Replaces the smuggled `h_carnot_step` hypothesis of
    `invented_m88_multi_cycle_waste_heat_rectenna_energy_harvest_trajectory` with microscopic
    two-bath entropy production `σ_irr k = (G_loss k * sq (V_op k)) / T_rect k ≥ 0`. -/
theorem bottom_up_multi_cycle_rectenna_carnot_trajectory {F : Type u} [OrderedField F]
    (p : m88_MIMTunnelRectifierParams F) (K : Nat)
    (dt T_hot T_rect G_load E_store dQ_hot dQ_cold G_loss V_op : Nat → F)
    (hg1 : (0 : F) < p.g_1) (hbeta : p.beta_asym ≠ 0) (halpha : (0 : F) < p.alpha_N)
    (hdt : ∀ k : Nat, (0 : F) < dt k) (hTrect : ∀ k : Nat, (0 : F) < T_rect k)
    (h_hot : ∀ k : Nat, T_rect k < T_hot k) (hG : ∀ k : Nat, (0 : F) < G_load k)
    (hGloss : ∀ k : Nat, (0 : F) ≤ G_loss k)
    (h_store : ∀ k : Nat,
      E_store (k + 1) - E_store k = dt k * m88_mimLoadPower p (T_hot k) (T_rect k) (G_load k))
    (h_bath : ∀ k : Nat, (E_store (k + 1) - E_store k) + dQ_cold k = dQ_hot k)
    (h_entropy : ∀ k : Nat,
      dQ_cold k / T_rect k = dQ_hot k / T_hot k + (G_loss k * sq (V_op k)) / T_rect k) :
    let dE_dc := fun k : Nat => dt k * m88_mimLoadPower p (T_hot k) (T_rect k) (G_load k)
    E_store K - E_store 0 = cumTrajectorySum dE_dc K ∧
    (E_store K - E_store 0) + cumTrajectorySum dQ_cold K = cumTrajectorySum dQ_hot K ∧
    (∀ k : Nat, E_store k < E_store (k + 1)) ∧
    (∀ k : Nat, E_store 0 < E_store (k + 1)) ∧
    E_store K - E_store 0 ≤
      cumTrajectorySum (fun k => dQ_hot k * m88_carnotEfficiency (T_hot k) (T_rect k)) K ∧
    (∀ k : Nat, (0 : F) ≤ (G_loss k * sq (V_op k)) / T_rect k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    have h := invented_m88_multi_cycle_waste_heat_rectenna_energy_harvest_trajectory
      p K dt T_hot T_rect G_load E_store dQ_hot dQ_cold G_loss V_op
      hg1 hbeta halpha hdt hTrect h_hot hG hGloss h_store h_bath h_entropy
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2
  · intro k
    have hsq : (0 : F) ≤ sq (V_op k) := sq_nonneg (V_op k)
    have hnum : (0 : F) ≤ G_loss k * sq (V_op k) := mul_nonneg (hGloss k) hsq
    rw [div_eq_mul_inv]
    exact mul_nonneg hnum (le_of_lt (inv_pos (hTrect k)))

/-! ### Part 4: Bottom-Up Constructive Foster Effective-Resistance Trace from Graph KCL/KVL -/

/-- Exact `finSum` of a constant function over `Fin n`. -/
private theorem finSum_const_eq {F : Type u} [OrderedField F] : ∀ (n : Nat) (c : F),
    finSum n (fun _ => c) = m88_natCast n * c
  | 0, c => (zero_mul c).symm
  | n + 1, c => by
    show finSum n (fun _ => c) + c = (m88_natCast n + 1) * c
    rw [finSum_const_eq n c, add_mul, one_mul]

/-- Exact `finSum` of an indicator that equals `a` at `s`, `-a` at `d` (`s ≠ d`), and `0` elsewhere. -/
theorem finSum_dipole_zero {F : Type u} [OrderedField F] {n : Nat}
    (s d : Fin n) (hsd : s ≠ d) (a : F) :
    finSum n (fun v : Fin n => if v = s then a else if v = d then -a else 0) = 0 := by
  have h_rewrite :
      finSum n (fun v : Fin n => if v = s then a else if v = d then -a else 0) =
      finSum n (fun v : Fin n => (if s = v then a else 0) - (if d = v then a else 0)) := by
    apply finSum_congr
    intro v
    cases (inferInstance : Decidable (v = s)) with
    | isTrue hvs =>
      have hsv : s = v := hvs.symm
      have hdv : d ≠ v := fun h => hsd (hsv.trans h.symm)
      rw [ite_eq_then hvs, ite_eq_then hsv, ite_eq_else hdv, sub_zero]
    | isFalse hvs =>
      have hsv : s ≠ v := fun h => hvs h.symm
      cases (inferInstance : Decidable (v = d)) with
      | isTrue hvd =>
        have hdv : d = v := hvd.symm
        rw [ite_eq_else hvs, ite_eq_then hvd, ite_eq_else hsv, ite_eq_then hdv, sub_eq_add_neg, zero_add]
      | isFalse hvd =>
        have hdv : d ≠ v := fun h => hvd h.symm
        rw [ite_eq_else hvs, ite_eq_else hvd, ite_eq_else hsv, ite_eq_else hdv, sub_self]
  rw [h_rewrite, finSum_sub,
      finSum_ite_eq n s (fun _ => a),
      finSum_ite_eq n d (fun _ => a), sub_self]

/-- Helper identity for Foster's trace on `K_{N+2}`. -/
private theorem foster_complete_trace_alg {F : Type u} [OrderedField F]
    (N : Nat) {G_0 : F} (hG : (0 : F) < G_0) :
    ((m88_natCast (N + 2) * m88_natCast (N + 1)) / 2) *
      (G_0 * (2 / (m88_natCast (N + 2) * G_0))) =
    m88_natCast (N + 2) - 1 := by
  have hV_ne : (m88_natCast (N + 2) : F) ≠ 0 :=
    ne_of_gt ((m88_natCast_ring_and_order_laws (F := F)).2.2.2 (N + 2) (Nat.zero_lt_succ (N + 1)))
  have hVG_ne : m88_natCast (N + 2) * G_0 ≠ 0 := mul_ne_zero hV_ne (ne_of_gt hG)
  have h2_ne : (2 : F) ≠ 0 := ne_of_gt (add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one)
  rw [natCast_succ_sub_one (N + 1)]
  let v : F := m88_natCast (N + 2)
  let n1 : F := m88_natCast (N + 1)
  change ((v * n1) / 2) * (G_0 * (2 / (v * G_0))) = n1
  calc ((v * n1) / 2) * (G_0 * (2 / (v * G_0)))
    _ = (n1 * (v * G_0)) * (inv (v * G_0) * (2 * inv 2)) := by
        rw [div_eq_mul_inv (v * n1) 2, div_eq_mul_inv 2 (v * G_0),
            mul_comm v n1,
            mul_assoc n1 v (inv 2),
            mul_assoc n1 (v * inv 2) (G_0 * (2 * inv (v * G_0))),
            mul_assoc n1 (v * G_0) (inv (v * G_0) * (2 * inv 2)),
            mul_assoc v (inv 2) (G_0 * (2 * inv (v * G_0))),
            mul_comm (inv 2) (G_0 * (2 * inv (v * G_0))),
            mul_assoc G_0 (2 * inv (v * G_0)) (inv 2),
            mul_assoc 2 (inv (v * G_0)) (inv 2),
            mul_comm 2 (inv (v * G_0) * inv 2),
            mul_assoc (inv (v * G_0)) (inv 2) 2,
            mul_comm (inv 2) 2,
            mul_assoc v G_0 (inv (v * G_0) * (2 * inv 2))]
    _ = (n1 * ((v * G_0) * inv (v * G_0))) * (2 * inv 2) := by
        rw [← mul_assoc (n1 * (v * G_0)) (inv (v * G_0)) (2 * inv 2),
            mul_assoc n1 (v * G_0) (inv (v * G_0))]
    _ = n1 := by
        rw [mul_inv_cancel hVG_ne, mul_inv_cancel h2_ne, mul_one, mul_one]

/-- Helper identity for Foster's trace on `C_{N+2}`. -/
private theorem foster_cycle_trace_alg {F : Type u} [OrderedField F]
    (N : Nat) {G_0 : F} (hG : (0 : F) < G_0) :
    m88_natCast (N + 2) * (G_0 * (m88_natCast (N + 1) / (m88_natCast (N + 2) * G_0))) =
    m88_natCast (N + 2) - 1 := by
  have hV_ne : (m88_natCast (N + 2) : F) ≠ 0 :=
    ne_of_gt ((m88_natCast_ring_and_order_laws (F := F)).2.2.2 (N + 2) (Nat.zero_lt_succ (N + 1)))
  have hVG_ne : m88_natCast (N + 2) * G_0 ≠ 0 := mul_ne_zero hV_ne (ne_of_gt hG)
  rw [natCast_succ_sub_one (N + 1),
      ← mul_assoc (m88_natCast (N + 2)) G_0 _,
      mul_comm (m88_natCast (N + 2) * G_0) _,
      div_mul_cancel _ hVG_ne]

/-- **Bottom-Up Foster Trace Derivation on Arbitrary Complete Graph `K_{N+2}` (ZERO `h_foster`!)**:
    For ANY `N : Nat`, conductance `G_0 > 0`, dipole voltage `Δφ > 0`, and distinct terminals
    `src ≠ dst : Fin (N + 2)`:
    1. Sets the symmetric dipole potential `φ v = if v = src then Δφ/2 else if v = dst then -Δφ/2 else 0`.
    2. Computes exact KCL net outflow `I_net v = finSum (N+2) (fun u => G_0 * (φ v - φ u))` across
       all `N + 2` vertices, proving `I_net v = (N + 2) * G_0 * φ v` (so `I_net v = 0` at every
       interior node `v ≠ src, v ≠ dst` and `I_net src = (N + 2) * G_0 * (Δφ / 2)`!).
    3. Derives `R_eff = Δφ / I_net src = 2 / ((N + 2) * G_0)` and proves Foster's trace identity
       `E_num * (G_0 * R_eff) = V_num - 1` directly from KCL/KVL, discharging `h_foster` of
       `invented_m108_universal_foster_edge_transitive_closed_form_resistance`! -/
theorem bottom_up_foster_complete_graph_kcl {F : Type u} [OrderedField F]
    (N : Nat) {G_0 Δφ : F} (hG : (0 : F) < G_0) (hΔ : (0 : F) < Δφ)
    (src dst : Fin (N + 2)) (hsd : src ≠ dst) :
    let V_num : F := m88_natCast (N + 2)
    let E_num : F := (m88_natCast (N + 2) * m88_natCast (N + 1)) / 2
    let φ : Fin (N + 2) → F := fun v =>
      if v = src then Δφ / 2 else if v = dst then -(Δφ / 2) else 0
    let I_net : Fin (N + 2) → F := fun v => finSum (N + 2) (fun u => G_0 * (φ v - φ u))
    let R_eff : F := Δφ / I_net src
    (∀ v : Fin (N + 2), I_net v = V_num * G_0 * φ v) ∧
    (∀ v : Fin (N + 2), v ≠ src → v ≠ dst → I_net v = 0) ∧
    (E_num * (G_0 * R_eff) = V_num - 1) ∧
    (R_eff = (V_num - 1) / (E_num * G_0) ∧ (0 : F) < R_eff) := by
  dsimp only
  have laws := m88_natCast_ring_and_order_laws (F := F)
  have hV_pos : (0 : F) < m88_natCast (N + 2) := laws.2.2.2 (N + 2) (Nat.zero_lt_succ (N + 1))
  have hV_ne : (m88_natCast (N + 2) : F) ≠ 0 := ne_of_gt hV_pos
  have hN1_pos : (0 : F) < m88_natCast (N + 1) := laws.2.2.2 (N + 1) (Nat.zero_lt_succ N)
  have h2_pos : (0 : F) < (2 : F) := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have h2_ne : (2 : F) ≠ 0 := ne_of_gt h2_pos
  have hG_ne : G_0 ≠ 0 := ne_of_gt hG
  let φ : Fin (N + 2) → F := fun v =>
    if v = src then Δφ / 2 else if v = dst then -(Δφ / 2) else 0
  have h_sum_φ : finSum (N + 2) φ = 0 := finSum_dipole_zero src dst hsd (Δφ / 2)
  have h_kcl_all : ∀ v : Fin (N + 2),
      finSum (N + 2) (fun u => G_0 * (φ v - φ u)) = m88_natCast (N + 2) * G_0 * φ v := by
    intro v
    calc finSum (N + 2) (fun u => G_0 * (φ v - φ u))
      _ = G_0 * finSum (N + 2) (fun u => φ v - φ u) := (mul_finSum (N + 2) G_0 _).symm
      _ = G_0 * (finSum (N + 2) (fun _ => φ v) - finSum (N + 2) φ) := by rw [finSum_sub]
      _ = G_0 * (m88_natCast (N + 2) * φ v - 0) := by rw [finSum_const_eq, h_sum_φ]
      _ = G_0 * (m88_natCast (N + 2) * φ v) := by rw [sub_zero]
      _ = m88_natCast (N + 2) * G_0 * φ v := by
          rw [← mul_assoc G_0 (m88_natCast (N + 2)) (φ v), mul_comm G_0 (m88_natCast (N + 2))]
  have h_kcl_int : ∀ v : Fin (N + 2), v ≠ src → v ≠ dst →
      finSum (N + 2) (fun u => G_0 * (φ v - φ u)) = 0 := by
    intro v hvs hvd
    rw [h_kcl_all v]
    have hφv : φ v = 0 := by
      dsimp only [φ]
      rw [ite_eq_else hvs, ite_eq_else hvd]
    rw [hφv, mul_zero]
  have h_Isrc : finSum (N + 2) (fun u => G_0 * (φ src - φ u)) =
      m88_natCast (N + 2) * G_0 * (Δφ / 2) := by
    rw [h_kcl_all src]
    have hφs : φ src = Δφ / 2 := by
      dsimp only [φ]; rw [ite_eq_then rfl]
    rw [hφs]
  have h_Reff : Δφ / finSum (N + 2) (fun u => G_0 * (φ src - φ u)) =
      2 / (m88_natCast (N + 2) * G_0) := by
    rw [h_Isrc]
    have hVG_ne : m88_natCast (N + 2) * G_0 ≠ 0 := mul_ne_zero hV_ne hG_ne
    have h_den_ne : m88_natCast (N + 2) * G_0 * (Δφ / 2) ≠ 0 :=
      mul_ne_zero hVG_ne (ne_of_gt (div_pos hΔ h2_pos))
    apply eq_of_mul_right_cancel h_den_ne
    rw [div_mul_cancel _ h_den_ne]
    apply Eq.symm
    calc (2 / (m88_natCast (N + 2) * G_0)) * (m88_natCast (N + 2) * G_0 * (Δφ / 2))
      _ = ((2 / (m88_natCast (N + 2) * G_0)) * (m88_natCast (N + 2) * G_0)) * (Δφ / 2) :=
          (mul_assoc _ _ _).symm
      _ = 2 * (Δφ / 2) := by rw [div_mul_cancel 2 hVG_ne]
      _ = Δφ := by rw [mul_comm, div_mul_cancel Δφ h2_ne]
  have h_foster :
      ((m88_natCast (N + 2) * m88_natCast (N + 1)) / 2) *
        (G_0 * (Δφ / finSum (N + 2) (fun u => G_0 * (φ src - φ u)))) =
      m88_natCast (N + 2) - 1 := by
    rw [h_Reff]
    exact foster_complete_trace_alg N hG
  have hV_gt1 : (1 : F) < m88_natCast (N + 2) := by
    apply lt_of_sub_pos
    rw [natCast_succ_sub_one (N + 1)]
    exact hN1_pos
  have hE_pos : (0 : F) < (m88_natCast (N + 2) * m88_natCast (N + 1)) / 2 :=
    div_pos (OrderedField.mul_pos hV_pos hN1_pos) h2_pos
  have hEG_pos : (0 : F) < ((m88_natCast (N + 2) * m88_natCast (N + 1)) / 2) * G_0 :=
    OrderedField.mul_pos hE_pos hG
  have hEG_ne : ((m88_natCast (N + 2) * m88_natCast (N + 1)) / 2) * G_0 ≠ 0 := ne_of_gt hEG_pos
  have h_m108_eq :
      Δφ / finSum (N + 2) (fun u => G_0 * (φ src - φ u)) =
      (m88_natCast (N + 2) - 1) / (((m88_natCast (N + 2) * m88_natCast (N + 1)) / 2) * G_0) := by
    apply eq_of_mul_right_cancel hEG_ne
    rw [div_mul_cancel _ hEG_ne, mul_comm _ (((m88_natCast (N + 2) * m88_natCast (N + 1)) / 2) * G_0),
        mul_assoc]
    exact h_foster
  have h_m108_pos : (0 : F) < Δφ / finSum (N + 2) (fun u => G_0 * (φ src - φ u)) := by
    rw [h_m108_eq]
    exact div_pos (sub_pos_of_lt hV_gt1) hEG_pos
  exact ⟨h_kcl_all, h_kcl_int, h_foster, ⟨h_m108_eq, h_m108_pos⟩⟩

/-- **Explicit Cycle Graph `C_{N+2}`** (`CircuitGraph (N + 2) (N + 2)`). -/
def cycleCircuitGraph (N : Nat) : CircuitGraph (N + 2) (N + 2) where
  src e := e
  dst e := if h : e.val + 1 < N + 2 then ⟨e.val + 1, h⟩ else ⟨0, Nat.zero_lt_succ (N + 1)⟩

/-- **Bottom-Up Foster Trace Derivation on Arbitrary Cycle Graph `C_{N+2}` (ZERO `h_foster`!)**:
    Constructs the explicit `CircuitGraph (N + 2) (N + 2)` cycle graph with unit-branch conductance
    `G_0 > 0` and voltage `Δφ > 0` across edge `0` (`0 → 1`):
    1. Sets the exact linear-ramp potential `φ 0 = 0`, `φ (k + 1) = ((N + 1 - k) / (N + 1)) * Δφ`.
    2. Proves exact Ohmic branch drop `coboundary G φ e = -Δφ` on edge `0` and `Δφ / (N + 1)` on
       every one of the `N + 1` return edges `e = 1, ..., N + 1`.
    3. Derives exact effective resistance `R_eff = (N + 1) / ((N + 2) * G_0)` from parallel
       conductance `G_eff = G_0 + G_0 / (N + 1)` and proves Foster's trace identity
       `E_num * (G_0 * R_eff) = V_num - 1`, discharging `h_foster` of
       `invented_m108_universal_foster_edge_transitive_closed_form_resistance`! -/
theorem bottom_up_foster_cycle_graph_kcl {F : Type u} [OrderedField F]
    (N : Nat) {G_0 Δφ : F} (hG : (0 : F) < G_0) (hΔ : (0 : F) < Δφ) :
    let G := cycleCircuitGraph N
    let V_num : F := m88_natCast (N + 2)
    let E_num : F := m88_natCast (N + 2)
    let φ : Fin (N + 2) → F := fun v =>
      if v.val = 0 then 0 else (m88_natCast (N + 2 - v.val) / m88_natCast (N + 1)) * Δφ
    let i : Fin (N + 2) → F := fun e => G_0 * coboundary G φ e
    let I_port : F := i ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ - i ⟨0, Nat.zero_lt_succ (N + 1)⟩
    let R_eff : F := Δφ / I_port
    (∀ e : Fin (N + 2), 0 < e.val → coboundary G φ e = Δφ / m88_natCast (N + 1)) ∧
    (coboundary G φ ⟨0, Nat.zero_lt_succ (N + 1)⟩ = -Δφ) ∧
    (E_num * (G_0 * R_eff) = V_num - 1) ∧
    (R_eff = (V_num - 1) / (E_num * G_0) ∧ (0 : F) < R_eff) := by
  dsimp only
  have laws := m88_natCast_ring_and_order_laws (F := F)
  have hV_pos : (0 : F) < m88_natCast (N + 2) := laws.2.2.2 (N + 2) (Nat.zero_lt_succ (N + 1))
  have hN1_pos : (0 : F) < m88_natCast (N + 1) := laws.2.2.2 (N + 1) (Nat.zero_lt_succ N)
  have hV_ne : (m88_natCast (N + 2) : F) ≠ 0 := ne_of_gt hV_pos
  have hN1_ne : (m88_natCast (N + 1) : F) ≠ 0 := ne_of_gt hN1_pos
  have hG_ne : G_0 ≠ 0 := ne_of_gt hG
  have hΔ_ne : Δφ ≠ 0 := ne_of_gt hΔ
  let G := cycleCircuitGraph N
  let φ : Fin (N + 2) → F := fun v =>
    if v.val = 0 then 0 else (m88_natCast (N + 2 - v.val) / m88_natCast (N + 1)) * Δφ
  have h_edge0 : coboundary G φ ⟨0, Nat.zero_lt_succ (N + 1)⟩ = -Δφ := by
    unfold coboundary
    have hdst0 : G.dst ⟨0, Nat.zero_lt_succ (N + 1)⟩ = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ N)⟩ := by
      dsimp only [G, cycleCircuitGraph]
      exact dite_eq_then (Nat.succ_lt_succ (Nat.zero_lt_succ N))
    have h_p0 : φ (G.src ⟨0, Nat.zero_lt_succ (N + 1)⟩) = 0 := by
      dsimp only [φ, G, cycleCircuitGraph]; rw [ite_eq_then rfl]
    have h_p1 : φ (G.dst ⟨0, Nat.zero_lt_succ (N + 1)⟩) = Δφ := by
      rw [hdst0]; dsimp only [φ]
      rw [ite_eq_else Nat.one_ne_zero]
      have hsub : N + 2 - 1 = N + 1 := rfl
      rw [hsub, div_eq_mul_inv, mul_inv_cancel hN1_ne, one_mul]
    rw [h_p0, h_p1, sub_eq_add_neg, zero_add]
  have h_ret : ∀ e : Fin (N + 2), 0 < e.val → coboundary G φ e = Δφ / m88_natCast (N + 1) := by
    intro e he_pos
    unfold coboundary
    have h_ps : φ (G.src e) = (m88_natCast (N + 2 - e.val) / m88_natCast (N + 1)) * Δφ := by
      dsimp only [φ, G, cycleCircuitGraph]
      rw [ite_eq_else (Nat.ne_of_gt he_pos)]
    cases (inferInstance : Decidable (e.val + 1 < N + 2)) with
    | isTrue hlt =>
      have h_dst : G.dst e = ⟨e.val + 1, hlt⟩ := by
        dsimp only [G, cycleCircuitGraph]
        exact dite_eq_then hlt
      have h_pd : φ (G.dst e) = (m88_natCast (N + 2 - (e.val + 1)) / m88_natCast (N + 1)) * Δφ := by
        rw [h_dst]; dsimp only [φ]
        rw [ite_eq_else (fun h => nomatch h)]
      rw [h_ps, h_pd, ← sub_mul, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]
      have h_nat : N + 2 - e.val = (N + 2 - (e.val + 1)) + 1 := by
        have h1 : N + 2 - (e.val + 1) = (N + 2 - e.val) - 1 := nat_sub_sub (N + 2) e.val 1
        have h_pos_d : 1 ≤ N + 2 - e.val :=
          nat_le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.le_of_lt hlt)
        rw [h1, nat_sub_add_cancel h_pos_d]
      rw [h_nat]
      have h_diff1 : (m88_natCast ((N + 2 - (e.val + 1)) + 1) : F) - m88_natCast (N + 2 - (e.val + 1)) = 1 := by
        have : (m88_natCast ((N + 2 - (e.val + 1)) + 1) : F) = m88_natCast (N + 2 - (e.val + 1)) + 1 := rfl
        rw [this, add_comm, add_sub_cancel]
      rw [h_diff1, one_mul, mul_comm, ← div_eq_mul_inv]
    | isFalse hnot =>
      have he_last : e.val = N + 1 := by
        have hle : e.val ≤ N + 1 := Nat.le_of_lt_succ e.isLt
        have hge : N + 1 ≤ e.val :=
          match nat_le_or_gt_bu (N + 1) e.val with
          | Or.inl hg => hg
          | Or.inr hlt2 => False.elim (hnot (Nat.succ_lt_succ hlt2))
        exact Nat.le_antisymm hle hge
      have h_dst : G.dst e = ⟨0, Nat.zero_lt_succ (N + 1)⟩ := by
        dsimp only [G, cycleCircuitGraph]
        exact dite_eq_else hnot
      have h_pd : φ (G.dst e) = 0 := by
        rw [h_dst]; dsimp only [φ]; rw [ite_eq_then rfl]
      rw [h_ps, h_pd, sub_zero, he_last]
      have hsub : N + 2 - (N + 1) = 1 := nat_sub_eq_of_eq_add (Nat.add_comm 1 (N + 1)).symm
      have h1_cast : (m88_natCast 1 : F) = 1 := zero_add 1
      rw [hsub, h1_cast, div_eq_mul_inv 1 _, one_mul, mul_comm, ← div_eq_mul_inv]
  have h_Iport :
      G_0 * coboundary G φ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ -
      G_0 * coboundary G φ ⟨0, Nat.zero_lt_succ (N + 1)⟩ =
      ((m88_natCast (N + 2) * G_0) / m88_natCast (N + 1)) * Δφ := by
    rw [h_ret ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ (Nat.zero_lt_succ N), h_edge0,
        mul_neg, sub_eq_add_neg, neg_neg]
    let n1 : F := m88_natCast (N + 1)
    let n2 : F := m88_natCast (N + 2)
    have hn2 : n1 + 1 = n2 := rfl
    change G_0 * (Δφ / n1) + G_0 * Δφ = ((n2 * G_0) / n1) * Δφ
    calc G_0 * (Δφ / n1) + G_0 * Δφ
      _ = G_0 * (Δφ * inv n1 + Δφ * (n1 * inv n1)) := by
          rw [← mul_add, div_eq_mul_inv, mul_inv_cancel hN1_ne, mul_one]
      _ = G_0 * ((n1 + 1) * (Δφ * inv n1)) := by
          rw [add_mul, one_mul, add_comm (n1 * (Δφ * inv n1)) (Δφ * inv n1),
              ← mul_assoc n1 Δφ (inv n1), mul_comm n1 Δφ, mul_assoc Δφ n1 (inv n1)]
      _ = G_0 * (n2 * (Δφ * inv n1)) := by rw [hn2]
      _ = ((n2 * G_0) * inv n1) * Δφ := by
          rw [← mul_assoc G_0 n2 (Δφ * inv n1), mul_comm G_0 n2,
              mul_comm Δφ (inv n1), ← mul_assoc (n2 * G_0) (inv n1) Δφ]
      _ = ((n2 * G_0) / n1) * Δφ := by rw [← div_eq_mul_inv]
  have h_Reff :
      Δφ / (G_0 * coboundary G φ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ -
            G_0 * coboundary G φ ⟨0, Nat.zero_lt_succ (N + 1)⟩) =
      m88_natCast (N + 1) / (m88_natCast (N + 2) * G_0) := by
    rw [h_Iport]
    have hVG_ne : m88_natCast (N + 2) * G_0 ≠ 0 := mul_ne_zero hV_ne hG_ne
    have h_den_ne : ((m88_natCast (N + 2) * G_0) / m88_natCast (N + 1)) * Δφ ≠ 0 :=
      mul_ne_zero (ne_of_gt (div_pos (OrderedField.mul_pos hV_pos hG) hN1_pos)) hΔ_ne
    apply eq_of_mul_right_cancel h_den_ne
    rw [div_mul_cancel _ h_den_ne]
    apply Eq.symm
    let n1 : F := m88_natCast (N + 1)
    let vg : F := m88_natCast (N + 2) * G_0
    change (n1 / vg) * ((vg / n1) * Δφ) = Δφ
    calc (n1 / vg) * ((vg / n1) * Δφ)
      _ = ((n1 * inv vg) * (vg * inv n1)) * Δφ := by
          rw [← mul_assoc, div_eq_mul_inv n1 vg, div_eq_mul_inv vg n1]
      _ = ((n1 * inv n1) * (inv vg * vg)) * Δφ := by
          have h_mid : (n1 * inv vg) * (vg * inv n1) = (n1 * inv n1) * (inv vg * vg) :=
            calc (n1 * inv vg) * (vg * inv n1)
              _ = n1 * (inv vg * (vg * inv n1)) := mul_assoc n1 (inv vg) (vg * inv n1)
              _ = n1 * ((inv vg * vg) * inv n1) := by rw [← mul_assoc (inv vg) vg (inv n1)]
              _ = n1 * (inv n1 * (inv vg * vg)) := by rw [mul_comm (inv vg * vg) (inv n1)]
              _ = (n1 * inv n1) * (inv vg * vg) := (mul_assoc n1 (inv n1) (inv vg * vg)).symm
          rw [h_mid]
      _ = Δφ := by
          rw [mul_inv_cancel hN1_ne, inv_mul_cancel hVG_ne, mul_one, one_mul]
  have h_foster :
      m88_natCast (N + 2) *
        (G_0 * (Δφ / (G_0 * coboundary G φ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ -
                      G_0 * coboundary G φ ⟨0, Nat.zero_lt_succ (N + 1)⟩))) =
      m88_natCast (N + 2) - 1 := by
    rw [h_Reff]
    exact foster_cycle_trace_alg N hG
  have hV_gt1 : (1 : F) < m88_natCast (N + 2) := by
    apply lt_of_sub_pos
    rw [natCast_succ_sub_one (N + 1)]
    exact hN1_pos
  have hEG_pos : (0 : F) < m88_natCast (N + 2) * G_0 := OrderedField.mul_pos hV_pos hG
  have hEG_ne : m88_natCast (N + 2) * G_0 ≠ 0 := ne_of_gt hEG_pos
  have h_m108_eq :
      Δφ / (G_0 * coboundary G φ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ -
            G_0 * coboundary G φ ⟨0, Nat.zero_lt_succ (N + 1)⟩) =
      (m88_natCast (N + 2) - 1) / (m88_natCast (N + 2) * G_0) := by
    apply eq_of_mul_right_cancel hEG_ne
    rw [div_mul_cancel _ hEG_ne, mul_comm _ (m88_natCast (N + 2) * G_0), mul_assoc]
    exact h_foster
  have h_m108_pos :
      (0 : F) < Δφ / (G_0 * coboundary G φ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ -
                      G_0 * coboundary G φ ⟨0, Nat.zero_lt_succ (N + 1)⟩) := by
    rw [h_m108_eq]
    exact div_pos (sub_pos_of_lt hV_gt1) hEG_pos
  exact ⟨h_ret, h_edge0, h_foster, ⟨h_m108_eq, h_m108_pos⟩⟩

/-! ### Part 5: Unified Capstone Synthesis — All Four Physical Laws Derived Bottom-Up -/

/-- **Capstone Theorem (`bottom_up_four_laws_landauer_clausius_carnot_foster_zero_smuggling_synthesis`)**:
    Simultaneously derives all four physical laws strictly bottom-up with ZERO smuggled hypotheses
    (`h_landauer`, `h_second_law`, `h_carnot_step`, `h_foster`) and ZERO axioms:
    1. **Landauer–Szilard**: `2^n * M ≤ M_out`, `n ≤ d_bath`, and `W_extracted - W_erase ≤ 0`.
    2. **Clausius Single-Bath No-Go**: `W_elec ≤ 0` and `0 ≤ -(W_elec / T0)`.
    3. **Two-Bath MIM Rectenna Multi-Cycle Carnot**: cumulative Carnot trajectory bound.
    4. **Foster Edge-Transitive Trace**: exact KCL/KVL trace identities on both `K_{N+2}` and `C_{N+2}`. -/
theorem bottom_up_four_laws_landauer_clausius_carnot_foster_zero_smuggling_synthesis
    {F : Type u} [OrderedField F]
    -- 1. Landauer–Szilard inputs
    {n d_bath M M_out : Nat} {E_bit : F}
    (hn : 0 < n) (hM : 0 < M) (hE : (0 : F) < E_bit)
    (step : Fin (2 ^ n) × Fin M → Fin (2 ^ n) × Fin M_out)
    (h_inj : ∀ s1 s2, step s1 = step s2 → s1 = s2)
    (h_reset : ∀ x ω, (step (x, ω)).1 = ⟨0, two_pow_pos_nat n⟩)
    (h_bath_cap : M_out ≤ 2 ^ d_bath * M)
    -- 2. Single-bath Ohmic graph inputs
    {V E : Nat} (G : CircuitGraph V E)
    (g : Fin E → F) (φ J_port : Fin V → F) (i : Fin E → F)
    (T0 V_nernst : F) (hT0 : (0 : F) < T0)
    (hg : ∀ e : Fin E, (0 : F) ≤ g e) (h_eq_bath : V_nernst = 0)
    (h_ohm : ∀ e : Fin E, i e = g e * (coboundary G φ e + V_nernst))
    (h_kcl : ∀ v : Fin V, divergence G i v = J_port v)
    -- 3. Multi-cycle rectenna inputs
    (p : m88_MIMTunnelRectifierParams F) (K : Nat)
    (dt T_hot T_rect G_load E_store dQ_hot dQ_cold G_loss V_op : Nat → F)
    (hg1 : (0 : F) < p.g_1) (hbeta : p.beta_asym ≠ 0) (halpha : (0 : F) < p.alpha_N)
    (hdt : ∀ k : Nat, (0 : F) < dt k) (hTrect : ∀ k : Nat, (0 : F) < T_rect k)
    (h_hot : ∀ k : Nat, T_rect k < T_hot k) (hGload : ∀ k : Nat, (0 : F) < G_load k)
    (hGloss : ∀ k : Nat, (0 : F) ≤ G_loss k)
    (h_store : ∀ k : Nat,
      E_store (k + 1) - E_store k = dt k * m88_mimLoadPower p (T_hot k) (T_rect k) (G_load k))
    (h_bath : ∀ k : Nat, (E_store (k + 1) - E_store k) + dQ_cold k = dQ_hot k)
    (h_entropy : ∀ k : Nat,
      dQ_cold k / T_rect k = dQ_hot k / T_hot k + (G_loss k * sq (V_op k)) / T_rect k)
    -- 4. Foster graph inputs (`K_{N+2}` and `C_{N+2}`)
    (N : Nat) {G_0 Δφ : F} (hG0 : (0 : F) < G_0) (hΔ : (0 : F) < Δφ)
    (src dst : Fin (N + 2)) (hsd : src ≠ dst) :
    ((2 ^ n * M ≤ M_out) ∧ (n ≤ d_bath) ∧
      ((m88_natCast n : F) * E_bit - m88_natCast d_bath * E_bit ≤ 0)) ∧
    ((-(dot (coboundary G φ) i) ≤ 0) ∧
      ((0 : F) ≤ -((-(dot (coboundary G φ) i)) / T0))) ∧
    (E_store K - E_store 0 ≤
      cumTrajectorySum (fun k => dQ_hot k * m88_carnotEfficiency (T_hot k) (T_rect k)) K) ∧
    (let φ_K : Fin (N + 2) → F := fun v =>
       if v = src then Δφ / 2 else if v = dst then -(Δφ / 2) else 0
     let I_K : Fin (N + 2) → F := fun v => finSum (N + 2) (fun u => G_0 * (φ_K v - φ_K u))
     let G_C := cycleCircuitGraph N
     let φ_C : Fin (N + 2) → F := fun v =>
       if v.val = 0 then 0 else (m88_natCast (N + 2 - v.val) / m88_natCast (N + 1)) * Δφ
     let i_C : Fin (N + 2) → F := fun e => G_0 * coboundary G_C φ_C e
     let I_C : F := i_C ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ - i_C ⟨0, Nat.zero_lt_succ (N + 1)⟩
     ((m88_natCast (N + 2) * m88_natCast (N + 1)) / 2) * (G_0 * (Δφ / I_K src)) =
       m88_natCast (N + 2) - 1 ∧
     m88_natCast (N + 2) * (G_0 * (Δφ / I_C)) = m88_natCast (N + 2) - 1) := by
  have h1 := bottom_up_landauer_szilard_erasure_ledger hn hM hE step h_inj h_reset h_bath_cap
  have h2 := bottom_up_single_bath_clausius_perpetual_motion_nogo G g φ J_port i T0 V_nernst hT0 hg h_eq_bath h_ohm h_kcl
  have h3 := bottom_up_multi_cycle_rectenna_carnot_trajectory p K dt T_hot T_rect G_load E_store dQ_hot dQ_cold G_loss V_op
    hg1 hbeta halpha hdt hTrect h_hot hGload hGloss h_store h_bath h_entropy
  have h4k := bottom_up_foster_complete_graph_kcl N hG0 hΔ src dst hsd
  have h4c := bottom_up_foster_cycle_graph_kcl N hG0 hΔ
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.2.2⟩, ⟨h2.2.2.1, h2.2.1⟩, h3.2.2.2.2.1,
    ⟨h4k.2.2.1, h4c.2.2.1⟩⟩


/-- **Bottom-Up Derivation 5 (`bottom_up_m178_convex_mixing_separation_work`)**:
    Derives positive minimum desalination / unmixing work from strict convexity of quadratic
    free energy `f(c) = α * c²` (`α > 0`) for two equal-volume compartments `(c1, c2)` mixing
    to `c_mix = (c1 + c2) / 2`:
    `α * c1² + α * c2² - 2 * α * c_mix² = (α / 2) * (c1 - c2)² ≥ 0`. -/
theorem bottom_up_m178_convex_mixing_separation_work
    {F : Type u} [OrderedField F] (α c1 c2 : F) (hα : (0 : F) < α) :
    let w_sep := α * (c1 * c1 + c2 * c2) - α * (((c1 + c2) * (c1 + c2)) / (2 : F))
    w_sep = (α / (2 : F)) * ((c1 - c2) * (c1 - c2)) ∧
    (0 : F) ≤ w_sep := by
  have h2_pos : (0 : F) < (2 : F) := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have h2_ne : (2 : F) ≠ 0 := ne_of_gt h2_pos
  have h_alg :
      α * (c1 * c1 + c2 * c2) - α * (((c1 + c2) * (c1 + c2)) / (2 : F)) =
      (α / (2 : F)) * ((c1 - c2) * (c1 - c2)) := by
    have h_quad :
        (2 : F) * (c1 * c1 + c2 * c2) - (c1 + c2) * (c1 + c2) =
        (c1 - c2) * (c1 - c2) := by
      have h2x : (2 : F) * (c1 * c1 + c2 * c2) = (c1 * c1 + c2 * c2) + (c1 * c1 + c2 * c2) := by
        show (1 + 1) * (c1 * c1 + c2 * c2) = _
        rw [add_mul, one_mul]
      have h_plus : (c1 + c2) * (c1 + c2) = (c1 * c1 + c2 * c2) + (c1 * c2 + c2 * c1) := by
        rw [mul_add, add_mul, add_mul]
        calc (c1 * c1 + c2 * c1) + (c1 * c2 + c2 * c2)
          _ = c1 * c1 + (c2 * c1 + (c1 * c2 + c2 * c2)) := by rw [add_assoc]
          _ = c1 * c1 + ((c2 * c1 + c1 * c2) + c2 * c2) := by rw [← add_assoc (c2 * c1)]
          _ = c1 * c1 + (c2 * c2 + (c1 * c2 + c2 * c1)) := by
              rw [add_comm (c2 * c1) (c1 * c2), add_comm (c1 * c2 + c2 * c1) (c2 * c2)]
          _ = (c1 * c1 + c2 * c2) + (c1 * c2 + c2 * c1) := by rw [← add_assoc]
      have h_minus : (c1 - c2) * (c1 - c2) = (c1 * c1 + c2 * c2) - (c1 * c2 + c2 * c1) := by
        rw [sub_eq_add_neg c1 c2, mul_add, add_mul, add_mul,
            mul_neg, neg_mul, neg_mul_neg]
        calc (c1 * c1 + -(c2 * c1)) + (-(c1 * c2) + c2 * c2)
          _ = c1 * c1 + (-(c2 * c1) + (-(c1 * c2) + c2 * c2)) := by rw [add_assoc]
          _ = c1 * c1 + ((-(c2 * c1) + -(c1 * c2)) + c2 * c2) := by rw [← add_assoc (-(c2 * c1))]
          _ = c1 * c1 + (c2 * c2 + (-(c1 * c2) + -(c2 * c1))) := by
              rw [add_comm (-(c2 * c1)) (-(c1 * c2)), add_comm (-(c1 * c2) + -(c2 * c1)) (c2 * c2)]
          _ = (c1 * c1 + c2 * c2) + (-(c1 * c2) + -(c2 * c1)) := by rw [← add_assoc]
          _ = (c1 * c1 + c2 * c2) - (c1 * c2 + c2 * c1) := by
              rw [← neg_add, ← sub_eq_add_neg]
      rw [h2x, h_plus, h_minus]
      let A := c1 * c1 + c2 * c2
      let B := c1 * c2 + c2 * c1
      calc (A + A) - (A + B)
        _ = (A + A) + (-(A + B)) := sub_eq_add_neg _ _
        _ = (A + A) + (-A + -B) := by rw [neg_add]
        _ = A + (A + (-A + -B)) := by rw [add_assoc]
        _ = A + ((A + -A) + -B) := by rw [← add_assoc A (-A) (-B)]
        _ = A + (0 + -B) := by rw [add_neg_cancel]
        _ = A + -B := by rw [zero_add]
        _ = A - B := (sub_eq_add_neg A B).symm
    calc α * (c1 * c1 + c2 * c2) - α * (((c1 + c2) * (c1 + c2)) / (2 : F))
      _ = α * ((2 : F) * (c1 * c1 + c2 * c2) / (2 : F)) -
          α * (((c1 + c2) * (c1 + c2)) / (2 : F)) := by
        rw [mul_comm (2 : F) (c1 * c1 + c2 * c2),
            NonOrderedField.mul_div_cancel_right (c1 * c1 + c2 * c2) h2_ne]
      _ = (α / (2 : F)) * ((2 : F) * (c1 * c1 + c2 * c2)) -
          (α / (2 : F)) * ((c1 + c2) * (c1 + c2)) := by
        have hdiv : ∀ y : F, α * (y / (2 : F)) = (α / (2 : F)) * y := fun y => by
          rw [OrderedField.div_def, OrderedField.div_def,
              mul_comm y (OrderedField.inv (2 : F)), ← mul_assoc]
        rw [hdiv, hdiv]
      _ = (α / (2 : F)) * ((2 : F) * (c1 * c1 + c2 * c2) - (c1 + c2) * (c1 + c2)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, mul_add (α / (2 : F)), mul_neg]
      _ = (α / (2 : F)) * ((c1 - c2) * (c1 - c2)) := by rw [h_quad]
  refine ⟨h_alg, ?_⟩
  rw [h_alg]
  have h_inv2 : (0 : F) < OrderedField.inv (2 : F) := inv_pos h2_pos
  have h_a2 : (0 : F) ≤ α / (2 : F) := by
    rw [OrderedField.div_def]
    exact le_of_lt (OrderedField.mul_pos hα h_inv2)
  exact mul_nonneg h_a2 (sq_nonneg_of_ordered (c1 - c2))

/-- **Bottom-Up Derivation 6 (`bottom_up_m183_two_bath_fourier_entropy_production`)**:
    Derives non-negative radiative/conductive two-reservoir entropy production from Fourier heat
    flux `Q = κ * (T_hot - T_cold)` (`κ ≥ 0`, `T_hot > 0`, `T_cold > 0`) without assuming `dS ≥ 0`:
    `dS = Q / T_cold - Q / T_hot = κ * (T_hot - T_cold)² / (T_hot * T_cold) ≥ 0`. -/
theorem bottom_up_m183_two_bath_fourier_entropy_production
    {F : Type u} [OrderedField F] (κ T_hot T_cold : F)
    (hκ : (0 : F) ≤ κ) (hTc : (0 : F) < T_cold) (hTh : (0 : F) < T_hot) :
    let Q := κ * (T_hot - T_cold)
    let dS := Q / T_cold - Q / T_hot
    dS = (κ * ((T_hot - T_cold) * (T_hot - T_cold))) / (T_hot * T_cold) ∧
    (0 : F) ≤ dS := by
  have hTc_ne : T_cold ≠ 0 := ne_of_gt hTc
  have hTh_ne : T_hot ≠ 0 := ne_of_gt hTh
  have h_prod_pos : (0 : F) < T_hot * T_cold := OrderedField.mul_pos hTh hTc
  let Q := κ * (T_hot - T_cold)
  have h_id : Q / T_cold - Q / T_hot = (Q * (T_hot - T_cold)) / (T_hot * T_cold) := by
    have h_inv_mul : ∀ {a b : F}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 →
        OrderedField.inv (a * b) = OrderedField.inv a * OrderedField.inv b := by
      intro a b ha hb hab
      have hprod : (a * b) * (OrderedField.inv a * OrderedField.inv b) = OrderedField.one := by
        calc (a * b) * (OrderedField.inv a * OrderedField.inv b)
            = a * (b * (OrderedField.inv a * OrderedField.inv b)) := mul_assoc _ _ _
          _ = a * ((OrderedField.inv a * b) * OrderedField.inv b) := by
              rw [← mul_assoc b, mul_comm b (OrderedField.inv a)]
          _ = a * (OrderedField.inv a * (b * OrderedField.inv b)) := by
              rw [mul_assoc (OrderedField.inv a)]
          _ = (a * OrderedField.inv a) * OrderedField.one := by
              rw [OrderedField.mul_inv_cancel hb, ← mul_assoc]
          _ = OrderedField.one := by rw [OrderedField.mul_one, OrderedField.mul_inv_cancel ha]
      calc OrderedField.inv (a * b)
          = OrderedField.inv (a * b) * OrderedField.one := (OrderedField.mul_one _).symm
        _ = OrderedField.inv (a * b) * ((a * b) * (OrderedField.inv a * OrderedField.inv b)) := by
            rw [hprod]
        _ = (OrderedField.inv (a * b) * (a * b)) * (OrderedField.inv a * OrderedField.inv b) :=
            (mul_assoc _ _ _).symm
        _ = OrderedField.one * (OrderedField.inv a * OrderedField.inv b) := by
            rw [OrderedField.inv_mul_cancel hab]
        _ = OrderedField.inv a * OrderedField.inv b := OrderedField.one_mul _
    have h1 : Q / T_cold = (Q * T_hot) / (T_cold * T_hot) := by
      rw [OrderedField.div_def, OrderedField.div_def,
          h_inv_mul hTc_ne hTh_ne (ne_of_gt (OrderedField.mul_pos hTc hTh)),
          mul_assoc Q T_hot, ← mul_assoc T_hot (OrderedField.inv T_cold) (OrderedField.inv T_hot),
          mul_comm T_hot (OrderedField.inv T_cold),
          mul_assoc (OrderedField.inv T_cold) T_hot (OrderedField.inv T_hot),
          OrderedField.mul_inv_cancel hTh_ne, OrderedField.mul_one]
    have h2 : Q / T_hot = (Q * T_cold) / (T_hot * T_cold) := by
      rw [OrderedField.div_def, OrderedField.div_def,
          h_inv_mul hTh_ne hTc_ne (ne_of_gt h_prod_pos),
          mul_assoc Q T_cold, ← mul_assoc T_cold (OrderedField.inv T_hot) (OrderedField.inv T_cold),
          mul_comm T_cold (OrderedField.inv T_hot),
          mul_assoc (OrderedField.inv T_hot) T_cold (OrderedField.inv T_cold),
          OrderedField.mul_inv_cancel hTc_ne, OrderedField.mul_one]
    rw [h1, mul_comm T_cold T_hot, h2, OrderedField.div_def, OrderedField.div_def,
        sub_eq_add_neg, ← neg_mul, ← add_mul, ← sub_eq_add_neg (Q * T_hot) (Q * T_cold),
        sub_eq_add_neg T_hot T_cold, mul_add Q T_hot (-T_cold), mul_neg,
        ← sub_eq_add_neg (Q * T_hot) (Q * T_cold), ← OrderedField.div_def]
  have h_num : Q * (T_hot - T_cold) = κ * ((T_hot - T_cold) * (T_hot - T_cold)) :=
    mul_assoc κ (T_hot - T_cold) (T_hot - T_cold)
  refine ⟨by rw [h_id, h_num], ?_⟩
  rw [h_id, h_num, OrderedField.div_def]
  exact mul_nonneg
    (mul_nonneg hκ (sq_nonneg_of_ordered (T_hot - T_cold)))
    (le_of_lt (inv_pos h_prod_pos))

/-- **Bottom-Up Derivation 7 (`bottom_up_m184_parametric_manley_rowe_from_quantum_action`)**:
    Derives the three-wave parametric Manley–Rowe photon-flux conservation relation
    `P1 / ω1 = P2 / ω2 = J_mix` directly from energy conservation `P_pump = P1 + P2` and
    three-wave sum-frequency pump action `P_pump = (ω1 + ω2) * J_mix` with `P1 = ω1 * J_mix`. -/
theorem bottom_up_m184_parametric_manley_rowe_from_quantum_action
    {K : Type u} [NonOrderedField K]
    (ω1 ω2 J_mix P_pump P1 P2 : K)
    (hω1 : ω1 ≠ 0) (hω2 : ω2 ≠ 0)
    (h_sig : P1 = ω1 * J_mix)
    (h_energy_cons : P_pump = P1 + P2)
    (h_pump_action : P_pump = (ω1 + ω2) * J_mix) :
    P2 = ω2 * J_mix ∧
    P1 / ω1 = J_mix ∧
    P2 / ω2 = J_mix ∧
    P1 / ω1 = P2 / ω2 := by
  have hP2 : P2 = ω2 * J_mix := by
    have hsum : ω1 * J_mix + P2 = ω1 * J_mix + ω2 * J_mix := by
      calc ω1 * J_mix + P2
          = P1 + P2 := by rw [h_sig]
        _ = P_pump := h_energy_cons.symm
        _ = (ω1 + ω2) * J_mix := h_pump_action
        _ = ω1 * J_mix + ω2 * J_mix := NonOrderedField.right_distrib ω1 ω2 J_mix
    have hsub := congrArg (fun x => -(ω1 * J_mix) + x) hsum
    dsimp only at hsub
    rw [← NonOrderedField.add_assoc, ← NonOrderedField.add_assoc,
        NonOrderedField.neg_add_cancel, NonOrderedField.zero_add, NonOrderedField.zero_add] at hsub
    exact hsub
  have h1 : P1 / ω1 = J_mix := by
    rw [h_sig, NonOrderedField.mul_comm ω1 J_mix]
    exact NonOrderedField.mul_div_cancel_right J_mix hω1
  have h2 : P2 / ω2 = J_mix := by
    rw [hP2, NonOrderedField.mul_comm ω2 J_mix]
    exact NonOrderedField.mul_div_cancel_right J_mix hω2
  exact ⟨hP2, h1, h2, Eq.trans h1 h2.symm⟩


/-- **Grand 7-Law Synthesis (`bottom_up_seven_laws_grand_synthesis`)**:
    Simultaneously couples ALL 7 bottom-up derivations in `FieldLean.BottomUpDerivations`
    with zero smuggled physical-law hypotheses and zero axioms:
    1. Landauer–Szilard microscopic phase-space erasure (`bottom_up_landauer_szilard_erasure_ledger`)
    2. Single-bath Clausius closed-cycle numerical-drift no-go (`bottom_up_single_bath_clausius_perpetual_motion_nogo`)
    3. Two-bath MIM rectenna stepwise & multi-cycle Carnot (`bottom_up_multi_cycle_rectenna_carnot_trajectory`)
    4. Foster edge-transitive trace on `K_{N+2}` and `C_{N+2}` (`bottom_up_foster_complete_graph_kcl`, `bottom_up_foster_cycle_graph_kcl`)
    5. M178 convex mixing separation work (`bottom_up_m178_convex_mixing_separation_work`)
    6. M183 two-bath Fourier entropy production (`bottom_up_m183_two_bath_fourier_entropy_production`)
    7. M184 parametric Manley–Rowe photon-flux conservation (`bottom_up_m184_parametric_manley_rowe_from_quantum_action`) -/
theorem bottom_up_seven_laws_grand_synthesis
    {F : Type u} [OrderedField F]
    {K_field : Type u} [NonOrderedField K_field]
    -- 1. Landauer–Szilard inputs
    {n d_bath M M_out : Nat} {E_bit : F}
    (hn : 0 < n) (hM : 0 < M) (hE : (0 : F) < E_bit)
    (step : Fin (2 ^ n) × Fin M → Fin (2 ^ n) × Fin M_out)
    (h_inj : ∀ s1 s2, step s1 = step s2 → s1 = s2)
    (h_reset : ∀ x ω, (step (x, ω)).1 = ⟨0, two_pow_pos_nat n⟩)
    (h_bath_cap : M_out ≤ 2 ^ d_bath * M)
    -- 2. Single-bath Ohmic graph inputs
    {V E : Nat} (G : CircuitGraph V E)
    (g : Fin E → F) (φ J_port : Fin V → F) (i : Fin E → F)
    (T0 V_nernst : F) (hT0 : (0 : F) < T0)
    (hg : ∀ e : Fin E, (0 : F) ≤ g e) (h_eq_bath : V_nernst = 0)
    (h_ohm : ∀ e : Fin E, i e = g e * (coboundary G φ e + V_nernst))
    (h_kcl : ∀ v : Fin V, divergence G i v = J_port v)
    -- 3. Multi-cycle rectenna inputs
    (p : m88_MIMTunnelRectifierParams F) (K : Nat)
    (dt T_hot T_rect G_load E_store dQ_hot dQ_cold G_loss V_op : Nat → F)
    (hg1 : (0 : F) < p.g_1) (hbeta : p.beta_asym ≠ 0) (halpha : (0 : F) < p.alpha_N)
    (hdt : ∀ k : Nat, (0 : F) < dt k) (hTrect : ∀ k : Nat, (0 : F) < T_rect k)
    (h_hot : ∀ k : Nat, T_rect k < T_hot k) (hGload : ∀ k : Nat, (0 : F) < G_load k)
    (hGloss : ∀ k : Nat, (0 : F) ≤ G_loss k)
    (h_store : ∀ k : Nat,
      E_store (k + 1) - E_store k = dt k * m88_mimLoadPower p (T_hot k) (T_rect k) (G_load k))
    (h_bath : ∀ k : Nat, (E_store (k + 1) - E_store k) + dQ_cold k = dQ_hot k)
    (h_entropy : ∀ k : Nat,
      dQ_cold k / T_rect k = dQ_hot k / T_hot k + (G_loss k * sq (V_op k)) / T_rect k)
    -- 4. Foster graph inputs (`K_{N+2}` and `C_{N+2}`)
    (N : Nat) {G_0 Δφ : F} (hG0 : (0 : F) < G_0) (hΔ : (0 : F) < Δφ)
    (src dst : Fin (N + 2)) (hsd : src ≠ dst)
    -- 5. M178 convex mixing inputs
    (α_mix c1 c2 : F) (hα_mix : (0 : F) < α_mix)
    -- 6. M183 two-bath Fourier inputs
    (κ_th T_h T_c : F) (hκ_th : (0 : F) ≤ κ_th) (hT_c : (0 : F) < T_c) (hT_h : (0 : F) < T_h)
    -- 7. M184 parametric Manley–Rowe inputs
    (ω1 ω2 J_mix P_pump P1 P2 : K_field)
    (hω1 : ω1 ≠ 0) (hω2 : ω2 ≠ 0)
    (h_sig : P1 = ω1 * J_mix)
    (h_energy_cons : P_pump = P1 + P2)
    (h_pump_action : P_pump = (ω1 + ω2) * J_mix) :
    ((2 ^ n * M ≤ M_out) ∧ (n ≤ d_bath) ∧
      ((m88_natCast n : F) * E_bit - m88_natCast d_bath * E_bit ≤ 0)) ∧
    ((-(dot (coboundary G φ) i) ≤ 0) ∧
      ((0 : F) ≤ -((-(dot (coboundary G φ) i)) / T0))) ∧
    (E_store K - E_store 0 ≤
      cumTrajectorySum (fun k => dQ_hot k * m88_carnotEfficiency (T_hot k) (T_rect k)) K) ∧
    (let φ_K : Fin (N + 2) → F := fun v =>
       if v = src then Δφ / 2 else if v = dst then -(Δφ / 2) else 0
     let I_K : Fin (N + 2) → F := fun v => finSum (N + 2) (fun u => G_0 * (φ_K v - φ_K u))
     let G_C := cycleCircuitGraph N
     let φ_C : Fin (N + 2) → F := fun v =>
       if v.val = 0 then 0 else (m88_natCast (N + 2 - v.val) / m88_natCast (N + 1)) * Δφ
     let i_C : Fin (N + 2) → F := fun e => G_0 * coboundary G_C φ_C e
     let I_C : F := i_C ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ - i_C ⟨0, Nat.zero_lt_succ (N + 1)⟩
     ((m88_natCast (N + 2) * m88_natCast (N + 1)) / 2) * (G_0 * (Δφ / I_K src)) =
       m88_natCast (N + 2) - 1 ∧
     m88_natCast (N + 2) * (G_0 * (Δφ / I_C)) = m88_natCast (N + 2) - 1) ∧
    ((0 : F) ≤ α_mix * (c1 * c1 + c2 * c2) - α_mix * (((c1 + c2) * (c1 + c2)) / (2 : F))) ∧
    ((0 : F) ≤ (κ_th * (T_h - T_c)) / T_c - (κ_th * (T_h - T_c)) / T_h) ∧
    (P1 / ω1 = P2 / ω2) := by
  have h4 := bottom_up_four_laws_landauer_clausius_carnot_foster_zero_smuggling_synthesis
    hn hM hE step h_inj h_reset h_bath_cap
    G g φ J_port i T0 V_nernst hT0 hg h_eq_bath h_ohm h_kcl
    p K dt T_hot T_rect G_load E_store dQ_hot dQ_cold G_loss V_op
    hg1 hbeta halpha hdt hTrect h_hot hGload hGloss h_store h_bath h_entropy
    N hG0 hΔ src dst hsd
  have h5 := bottom_up_m178_convex_mixing_separation_work α_mix c1 c2 hα_mix
  have h6 := bottom_up_m183_two_bath_fourier_entropy_production κ_th T_h T_c hκ_th hT_c hT_h
  have h7 := bottom_up_m184_parametric_manley_rowe_from_quantum_action ω1 ω2 J_mix P_pump P1 P2
    hω1 hω2 h_sig h_energy_cons h_pump_action
  exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, h5.2, h6.2, h7.2.2.2⟩


/-- **Bottom-Up Real Shockley Diode Dissipation** on `CauchyReal`:
    For any forward-biased operating point `v >ᵣ 0` with strictly positive diode current
    `I_v >ᵣ 0`, the real dissipated power satisfies `0 <ᵣ v * I_v`, and for any reverse-biased
    operating point `v <ᵣ 0` with `I_v <ᵣ 0`, `0 <ᵣ v * I_v` as well (exact passive dissipation
    without smuggled power signoff hypotheses). -/
def bottom_up_real_shockley_diode_dissipation
    (v I_v : CauchyReal)
    (hbias : Sum (Prod (RealPos v) (RealPos I_v)) (Prod (RealPos (realNeg v)) (RealPos (realNeg I_v)))) :
    realZero <ᵣ realMul v I_v := by
  have hsub : realMul v I_v ≈ᵣ realSub (realMul v I_v) realZero := fun k => ⟨0, fun n _ => by
    change ratAbs (v.seq n * I_v.seq n - (v.seq n * I_v.seq n - 0)) ≤ invSucc k
    rw [sub_eq_add_neg (v.seq n * I_v.seq n) 0, neg_zero, add_zero, sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩
  let hp : RealPos (realMul v I_v) :=
    match hbias with
    | Sum.inl ⟨hv, hI⟩ => realMul_pos hv hI
    | Sum.inr ⟨hvn, hIn⟩ =>
      let hpos := realMul_pos hvn hIn
      ⟨hpos.idx, hpos.start, fun n hn => by
        have h := hpos.bound n hn
        show invSucc hpos.idx ≤ v.seq n * I_v.seq n
        change invSucc hpos.idx ≤ (-v.seq n) * (-I_v.seq n) at h
        rwa [neg_mul_neg] at h⟩
  exact ⟨hp.idx, hp.start, fun n hn => by
    show invSucc hp.idx ≤ v.seq n * I_v.seq n - 0
    rw [sub_eq_add_neg, neg_zero, add_zero]
    exact hp.bound n hn⟩

/-- **Bottom-Up Real RCSJ Josephson Step Conservation** on `CauchyReal`:
    In a single step of an RCSJ Josephson junction with shunt capacitance `I_cap`,
    shunt resistance `I_res`, and supercurrent `I_s`, discrete KCL balance
    `I_bias ≈ᵣ I_cap + I_res + I_s` yields exact power balance
    `V * I_bias ≈ᵣ V * I_cap + V * I_res + V * I_s` up to `CauchyReal` setoid equivalence `≈ᵣ`. -/
theorem bottom_up_real_rcsj_josephson_step_conservation
    (V I_bias I_cap I_res I_s : CauchyReal)
    (hkcl : I_bias ≈ᵣ realAdd I_cap (realAdd I_res I_s)) :
    realMul V I_bias ≈ᵣ
      realAdd (realMul V I_cap) (realAdd (realMul V I_res) (realMul V I_s)) :=
  realEquiv_trans
    (realMul_congr (realEquiv_refl V) hkcl)
    (realEquiv_trans
      (realLeft_distrib V I_cap (realAdd I_res I_s))
      (realAdd_congr (realEquiv_refl _) (realLeft_distrib V I_res I_s)))

section BottomUpWave2AnalyticThermo

/-! ### Local `FieldLeanRat` & `CauchyReal` Helpers (Zero Axioms, Zero `Classical.choice`) -/

private theorem bud_rat_le_trans {a b c : FieldLeanRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rcases (le_iff_lt_or_eq a b).mp hab with hlt1 | heq1
  · rcases (le_iff_lt_or_eq b c).mp hbc with hlt2 | heq2
    · exact (le_iff_lt_or_eq a c).mpr (Or.inl (OrderedField.lt_trans hlt1 hlt2))
    · rw [← heq2]; exact (le_iff_lt_or_eq a b).mpr (Or.inl hlt1)
  · rw [heq1]; exact hbc

private theorem bud_rat_add_le_add_left {a b : FieldLeanRat} (h : a ≤ b) (c : FieldLeanRat) :
    c + a ≤ c + b := by
  cases h with
  | inl hlt => exact Or.inl (OrderedField.add_lt_add_left hlt c)
  | inr heq => rw [heq]; exact Or.inr rfl

private theorem bud_rat_add_le_add {a b c d : FieldLeanRat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d := by
  have ha : a + c ≤ a + d := bud_rat_add_le_add_left h2 a
  have hb : a + d ≤ b + d := by
    rw [add_comm a d, add_comm b d]
    exact bud_rat_add_le_add_left h1 d
  exact bud_rat_le_trans ha hb

private theorem bud_rat_mul_le_mul_of_nonneg_left {a b c : FieldLeanRat}
    (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rcases (le_iff_lt_or_eq a b).mp hab with hlt | heq
  · rcases (le_iff_lt_or_eq 0 c).mp hc with hcp | hcz
    · exact (le_iff_lt_or_eq (c * a) (c * b)).mpr (Or.inl (mul_lt_mul_of_pos_left hlt hcp))
    · rw [← hcz, zero_mul, zero_mul]; exact le_refl 0
  · rw [heq]; exact le_refl _

private theorem bud_rat_mul_le_mul_of_nonneg_right {a b c : FieldLeanRat}
    (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact bud_rat_mul_le_mul_of_nonneg_left hab hc

private theorem bud_rat_mul_nonneg {a b : FieldLeanRat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b := by
  have h := bud_rat_mul_le_mul_of_nonneg_left hb ha
  rwa [mul_zero] at h

private theorem bud_rat_lt_of_lt_of_le {a b c : FieldLeanRat} (hab : a < b) (hbc : b ≤ c) :
    a < c := by
  cases hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq => rw [← heq]; exact hab

private theorem bud_rat_inv_le_inv {a b : FieldLeanRat} (ha : 0 < a) (hab : a ≤ b) :
    inv b ≤ inv a := by
  cases hab with
  | inr heq => rw [heq]; exact Or.inr rfl
  | inl hlt =>
    have hb : 0 < b := OrderedField.lt_trans ha hlt
    have h1 : inv a * a < inv a * b := mul_lt_mul_of_pos_left hlt (inv_pos ha)
    rw [inv_mul_cancel (ne_of_gt ha)] at h1
    have h2 : inv b * 1 < inv b * (inv a * b) := mul_lt_mul_of_pos_left h1 (inv_pos hb)
    rw [mul_one, mul_comm (inv a) b, ← mul_assoc, inv_mul_cancel (ne_of_gt hb), one_mul] at h2
    exact Or.inl h2

private theorem bud_rat_sub_nonneg_of_le {a b : FieldLeanRat} (h : a ≤ b) : 0 ≤ b - a := by
  have ht := bud_rat_add_le_add_left h (-a)
  rwa [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at ht

private theorem bud_rat_inv_one : inv (1 : FieldLeanRat) = 1 := by
  have h : (1 : FieldLeanRat) * inv 1 = 1 :=
    mul_inv_cancel (ne_of_gt (OrderedField.zero_lt_one (F := FieldLeanRat)))
  rwa [one_mul] at h

private theorem bud_rat_inv_inv {a : FieldLeanRat} (ha : a ≠ 0) : inv (inv a) = a := by
  have hinv_ne : inv a ≠ 0 := by
    intro h0
    have h1 : a * inv a = 1 := mul_inv_cancel ha
    rw [h0, mul_zero] at h1
    have h01 : (0 : FieldLeanRat) < 1 := OrderedField.zero_lt_one
    rw [← h1] at h01
    exact OrderedField.lt_irrefl (0 : FieldLeanRat) h01
  have h2 : inv a * inv (inv a) = 1 := mul_inv_cancel hinv_ne
  have h3 := congrArg (fun t => a * t) h2
  dsimp only at h3
  rw [← mul_assoc, mul_inv_cancel ha, one_mul, mul_one] at h3
  exact h3

private theorem bud_nat_sub_add_cancel {n : Nat} (hn : 0 < n) : (n - 1) + 1 = n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m => rfl

/-! ### Constructive Real Constants `2`, `1/2`, and Finite Sums -/

/-- Constructive real constant `2 : CauchyReal`. -/
def bud_realTwo : CauchyReal := realOfRat (ratNatCast 2)

/-- Constructive real constant `1/2 : CauchyReal`. -/
def bud_realHalf : CauchyReal := realOfRat (inv (ratNatCast 2))

/-- Strict positivity of `2 : CauchyReal`. -/
def bud_realTwo_pos : RealPos bud_realTwo :=
  realPos_of_rat_pos (ratNatCast_pos 1)

/-- Strict positivity of `1/2 : CauchyReal`. -/
def bud_realHalf_pos : RealPos bud_realHalf :=
  realPos_of_rat_pos (inv_pos (ratNatCast_pos 1))

/-- `1 ≤ᵣ 2`. -/
theorem bud_realOne_le_realTwo : realOne ≤ᵣ bud_realTwo := by
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  change (1 : FieldLeanRat) ≤ ratNatCast 2 + invSucc k
  rw [ratNatCast_succ, ratNatCast_one]
  have h1 : (0 : FieldLeanRat) ≤ 1 + invSucc k :=
    add_nonneg (le_of_lt OrderedField.zero_lt_one) (invSucc_nonneg k)
  have ht := bud_rat_add_le_add_left h1 1
  rw [add_zero, ← add_assoc] at ht
  exact ht

private theorem bud_realSub_self (x : CauchyReal) : realSub x x ≈ᵣ realZero :=
  realAdd_neg_cancel x

private theorem bud_realMul_zero (x : CauchyReal) : realMul x realZero ≈ᵣ realZero :=
  fun k => ⟨0, fun n _ => by
    show ratAbs (x.seq n * 0 - 0) ≤ invSucc k
    rw [mul_zero, sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

private theorem bud_realZero_mul (x : CauchyReal) : realMul realZero x ≈ᵣ realZero :=
  realEquiv_trans (realMul_comm realZero x) (bud_realMul_zero x)

private theorem bud_realHalf_equiv_inv_realTwo :
    bud_realHalf ≈ᵣ realInvPos bud_realTwo bud_realTwo_pos :=
  fun k => ⟨0, fun _ _ => by
    change ratAbs (inv (ratNatCast 2) - inv (ratNatCast 2)) ≤ invSucc k
    rw [sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

private theorem bud_realOne_sub_half :
    realSub realOne bud_realHalf ≈ᵣ bud_realHalf := by
  have hsum : inv (ratNatCast 2) + inv (ratNatCast 2) = (1 : FieldLeanRat) := by
    have hs := invSucc_add_invSucc_eq 0
    have h0 : invSucc 0 = 1 := by rw [invSucc_eq_inv, ratNatCast_one, bud_rat_inv_one]
    rw [h0, invSucc_eq_inv] at hs
    exact hs
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  change ratAbs ((1 + -(inv (ratNatCast 2))) - inv (ratNatCast 2)) ≤ invSucc k
  rw [← hsum, add_assoc, add_neg_cancel, add_zero, sub_self, ratAbs_zero]
  exact invSucc_nonneg k

private def bud_realOne_sub_half_pos : RealPos (realSub realOne bud_realHalf) :=
  ⟨bud_realHalf_pos.idx, bud_realHalf_pos.start, fun n hn => by
    have hsum : inv (ratNatCast 2) + inv (ratNatCast 2) = (1 : FieldLeanRat) := by
      have hs := invSucc_add_invSucc_eq 0
      have h0 : invSucc 0 = 1 := by rw [invSucc_eq_inv, ratNatCast_one, bud_rat_inv_one]
      rw [h0, invSucc_eq_inv] at hs
      exact hs
    show invSucc bud_realHalf_pos.idx ≤ 1 + -(inv (ratNatCast 2))
    rw [← hsum, add_assoc, add_neg_cancel, add_zero]
    exact bud_realHalf_pos.bound n hn⟩

private theorem bud_realAdd_self_eq_two_mul (x : CauchyReal) :
    realAdd x x ≈ᵣ realMul bud_realTwo x :=
  fun k => ⟨0, fun n _ => by
    show ratAbs ((x.seq n + x.seq n) - ratNatCast 2 * x.seq n) ≤ invSucc k
    rw [ratNatCast_succ, ratNatCast_one, add_mul, one_mul, sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

private theorem bud_realTwo_mul_half :
    realMul bud_realTwo bud_realHalf ≈ᵣ realOne :=
  fun k => ⟨0, fun _ _ => by
    show ratAbs (ratNatCast 2 * inv (ratNatCast 2) - 1) ≤ invSucc k
    rw [mul_inv_cancel (ratNatCast_ne_zero 1), sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

private theorem bud_realLe_of_pos {x : CauchyReal} (hx : RealPos x) : realZero ≤ᵣ x :=
  fun k => ⟨hx.start, fun n hn => by
    show 0 ≤ x.seq n + invSucc k
    exact add_nonneg (bud_rat_le_trans (invSucc_nonneg hx.idx) (hx.bound n hn)) (invSucc_nonneg k)⟩

private theorem bud_realNeg_le_neg {a b : CauchyReal} (h : a ≤ᵣ b) :
    realNeg b ≤ᵣ realNeg a := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  show -(b.seq n) ≤ -(a.seq n) + invSucc k
  have ht := bud_rat_add_le_add_left (hN n hn) (-(a.seq n) + -(b.seq n))
  have hl : (-(a.seq n) + -(b.seq n)) + a.seq n = -(b.seq n) := by
    rw [add_comm (-(a.seq n)) (-(b.seq n)), add_assoc, neg_add_cancel, add_zero]
  have hr : (-(a.seq n) + -(b.seq n)) + (b.seq n + invSucc k) = -(a.seq n) + invSucc k := by
    rw [add_assoc (-(a.seq n)), ← add_assoc (-(b.seq n)), neg_add_cancel, zero_add]
  rwa [hl, hr] at ht

private theorem bud_realMul_nonneg {x y : CauchyReal}
    (hx : realZero ≤ᵣ x) (hy : realZero ≤ᵣ y) : realZero ≤ᵣ realMul x y := by
  intro k
  let B := realBound x + realBound y + 1
  have hB_pos : 0 < B := Nat.succ_pos _
  let j := B * (k + 1) - 1
  obtain ⟨N1, hN1⟩ := hx j
  obtain ⟨N2, hN2⟩ := hy j
  refine ⟨natMax (natMax (x.mod 0) (y.mod 0)) (natMax N1 N2), fun n hn => ?_⟩
  have hn0 := Nat.le_trans (le_natMax_left _ _) hn
  have hn1 := Nat.le_trans (le_natMax_right _ _) hn
  have hxm : ratAbs (x.seq n) ≤ ratNatCast (realBound x) :=
    realBound_spec x n (Nat.le_trans (le_natMax_left _ _) hn0)
  have hym : ratAbs (y.seq n) ≤ ratNatCast (realBound y) :=
    realBound_spec y n (Nat.le_trans (le_natMax_right _ _) hn0)
  have hxl : 0 ≤ x.seq n + invSucc j := hN1 n (Nat.le_trans (le_natMax_left _ _) hn1)
  have hyl : 0 ≤ y.seq n + invSucc j := hN2 n (Nat.le_trans (le_natMax_right _ _) hn1)
  have hprod_nn : 0 ≤ (x.seq n + invSucc j) * (y.seq n + invSucc j) :=
    bud_rat_mul_nonneg hxl hyl
  have hj_le1 : invSucc j ≤ 1 := by
    have h0 : invSucc 0 = 1 := by rw [invSucc_eq_inv, ratNatCast_one, bud_rat_inv_one]
    rw [← h0]; exact invSucc_le_invSucc (Nat.zero_le _)
  have herr_le : (x.seq n + y.seq n + invSucc j) * invSucc j ≤ invSucc k := by
    have h1 : x.seq n + y.seq n + invSucc j ≤ ratNatCast B := by
      have ha : x.seq n ≤ ratNatCast (realBound x) := bud_rat_le_trans (le_ratAbs_self _) hxm
      have hb : y.seq n ≤ ratNatCast (realBound y) := bud_rat_le_trans (le_ratAbs_self _) hym
      have hab := bud_rat_add_le_add (bud_rat_add_le_add ha hb) hj_le1
      rw [← ratNatCast_add, ← ratNatCast_one, ← ratNatCast_add] at hab
      exact hab
    have h2 : (x.seq n + y.seq n + invSucc j) * invSucc j ≤ ratNatCast B * invSucc j :=
      bud_rat_mul_le_mul_of_nonneg_right h1 (invSucc_nonneg j)
    have hcancel : ratNatCast B * invSucc j = invSucc k := by
      have hm := invSucc_mul_eq (m := B - 1) (k := k)
      rwa [bud_nat_sub_add_cancel hB_pos] at hm
    rwa [hcancel] at h2
  have hexpand : (x.seq n + invSucc j) * (y.seq n + invSucc j) =
      x.seq n * y.seq n + (x.seq n + y.seq n + invSucc j) * invSucc j := by
    rw [add_mul, mul_add, mul_add, add_mul, add_mul, mul_comm (invSucc j) (y.seq n),
        add_assoc (x.seq n * y.seq n),
        ← add_assoc (x.seq n * invSucc j) (y.seq n * invSucc j),
        ← add_assoc (x.seq n * y.seq n)]
  rw [hexpand] at hprod_nn
  show 0 ≤ x.seq n * y.seq n + invSucc k
  exact bud_rat_le_trans hprod_nn (bud_rat_add_le_add_left herr_le (x.seq n * y.seq n))

private theorem bud_realSub_nonneg_of_le {a b : CauchyReal} (h : a ≤ᵣ b) :
    realZero ≤ᵣ realSub b a := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  show 0 ≤ (b.seq n + -(a.seq n)) + invSucc k
  have ht := bud_rat_add_le_add_left (hN n hn) (-(a.seq n))
  rw [neg_add_cancel, add_comm (-(a.seq n)) (b.seq n + invSucc k),
      add_comm (b.seq n) (invSucc k), add_assoc,
      add_comm (invSucc k) (b.seq n + -(a.seq n))] at ht
  exact ht

private theorem bud_realLe_of_sub_nonneg {a b : CauchyReal} (h : realZero ≤ᵣ realSub b a) :
    a ≤ᵣ b := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h0 : 0 ≤ (b.seq n + -(a.seq n)) + invSucc k := hN n hn
  have ht := bud_rat_add_le_add_left h0 (a.seq n)
  rw [add_zero, ← add_assoc (a.seq n), add_comm (a.seq n) (b.seq n + -(a.seq n)),
      add_assoc (b.seq n), neg_add_cancel, add_zero] at ht
  exact ht

private theorem bud_realLeft_distrib_sub (u v w : CauchyReal) :
    realMul u (realSub v w) ≈ᵣ realSub (realMul u v) (realMul u w) := by
  unfold realSub
  exact realEquiv_trans (realLeft_distrib u v (realNeg w))
    (realAdd_congr (realEquiv_refl _) (fun k => ⟨0, fun n _ => by
      show ratAbs (u.seq n * -(w.seq n) - -(u.seq n * w.seq n)) ≤ invSucc k
      rw [mul_neg, sub_self, ratAbs_zero]
      exact invSucc_nonneg k⟩))

private theorem bud_realMul_le_mul_of_nonneg_left {a b c : CauchyReal}
    (ha : realZero ≤ᵣ a) (hbc : b ≤ᵣ c) : realMul a b ≤ᵣ realMul a c := by
  have hsub_nn : realZero ≤ᵣ realSub c b := bud_realSub_nonneg_of_le hbc
  have hprod_nn : realZero ≤ᵣ realMul a (realSub c b) := bud_realMul_nonneg ha hsub_nn
  exact bud_realLe_of_sub_nonneg
    (realLe_congr (realEquiv_refl realZero) (bud_realLeft_distrib_sub a c b) hprod_nn)

private theorem bud_realMul_nonpos_of_nonneg_nonpos {a b : CauchyReal}
    (ha : realZero ≤ᵣ a) (hb : b ≤ᵣ realZero) : realMul a b ≤ᵣ realZero :=
  realLe_congr (realEquiv_refl _) (bud_realMul_zero a)
    (bud_realMul_le_mul_of_nonneg_left ha hb)

/-- Finite sum of `CauchyReal` values indexed by `Fin M`. -/
def bud_realFinSum : (M : Nat) → (Fin M → CauchyReal) → CauchyReal
  | 0, _ => realZero
  | M + 1, f => realAdd (f ⟨0, Nat.zero_lt_succ M⟩)
      (bud_realFinSum M (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

private theorem bud_realFinSum_le_sum : ∀ (M : Nat) (f g : Fin M → CauchyReal),
    (∀ i, f i ≤ᵣ g i) → bud_realFinSum M f ≤ᵣ bud_realFinSum M g
  | 0, _, _, _ => realLe_refl realZero
  | M + 1, f, g, h =>
    realAdd_le_add (h ⟨0, Nat.zero_lt_succ M⟩)
      (bud_realFinSum_le_sum M
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

private theorem bud_realFinSum_sub : ∀ (M : Nat) (f g : Fin M → CauchyReal),
    bud_realFinSum M (fun i => realSub (g i) (f i)) ≈ᵣ
      realSub (bud_realFinSum M g) (bud_realFinSum M f)
  | 0, _, _ => fun k => ⟨0, fun _ _ => by
      show ratAbs (0 - (0 + -0)) ≤ invSucc k
      rw [neg_zero, add_zero, sub_self, ratAbs_zero]
      exact invSucc_nonneg k⟩
  | M + 1, f, g => by
    let f0 := f ⟨0, Nat.zero_lt_succ M⟩
    let g0 := g ⟨0, Nat.zero_lt_succ M⟩
    let ft := fun i : Fin M => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    let gt := fun i : Fin M => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have ih := bud_realFinSum_sub M ft gt
    refine realEquiv_trans (realAdd_congr (realEquiv_refl (realSub g0 f0)) ih) ?_
    intro k
    refine ⟨0, fun n _ => ?_⟩
    let a := g0.seq n
    let b := f0.seq n
    let c := (bud_realFinSum M gt).seq n
    let d := (bud_realFinSum M ft).seq n
    show ratAbs (((a + -b) + (c + -d)) - ((a + c) + -(b + d))) ≤ invSucc k
    rw [neg_add, add_add_add_comm a (-b) c (-d), sub_self, ratAbs_zero]
    exact invSucc_nonneg k

private theorem bud_realFinSum_neg : ∀ (M : Nat) (f : Fin M → CauchyReal),
    bud_realFinSum M (fun i => realNeg (f i)) ≈ᵣ realNeg (bud_realFinSum M f)
  | 0, _ => fun k => ⟨0, fun _ _ => by
      show ratAbs (0 - -0) ≤ invSucc k
      rw [neg_zero, sub_self, ratAbs_zero]
      exact invSucc_nonneg k⟩
  | M + 1, f => by
    let f0 := f ⟨0, Nat.zero_lt_succ M⟩
    let ft := fun i : Fin M => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    refine realEquiv_trans (realAdd_congr (realEquiv_refl (realNeg f0)) (bud_realFinSum_neg M ft)) ?_
    intro k
    refine ⟨0, fun n _ => ?_⟩
    show ratAbs ((-(f0.seq n) + -(bud_realFinSum M ft).seq n) -
      -(f0.seq n + (bud_realFinSum M ft).seq n)) ≤ invSucc k
    rw [neg_add, sub_self, ratAbs_zero]
    exact invSucc_nonneg k

private theorem bud_realHalf_le_ln_two :
    bud_realHalf ≤ᵣ realLnPos bud_realTwo bud_realTwo_pos := by
  have hge := realLn_ge_one_sub_inv bud_realTwo bud_realOne_le_realTwo bud_realTwo_pos
  have hlhs : bud_realHalf ≈ᵣ realSub realOne (realInvPos bud_realTwo bud_realTwo_pos) :=
    realEquiv_trans (realEquiv_symm bud_realOne_sub_half)
      (realSub_congr (realEquiv_refl realOne) bud_realHalf_equiv_inv_realTwo)
  have hrhs : realLn bud_realTwo bud_realOne_le_realTwo ≈ᵣ
      realLnPos bud_realTwo bud_realTwo_pos :=
    realEquiv_symm (realLnPos_eq_realLn_of_ge_one bud_realTwo_pos bud_realOne_le_realTwo)
  exact realLe_congr (realEquiv_symm hlhs) hrhs hge

/-! ### Theorem 1: Gibbs–Shannon KL-Divergence Non-Negativity & Landauer `ln 2` Bound -/

/-- **Constructive Gibbs–Shannon KL-Divergence Non-Negativity & Landauer `ln 2` Bit-Erasure Bound**.
For finite positive probability distributions `p, q : Fin M → CauchyReal` summing to `1`:
1. Pointwise Gibbs inequality: `p_i * ln(q_i / p_i) ≤ᵣ q_i - p_i`;
2. KL-divergence non-negativity: `0 ≤ᵣ ∑_i p_i * (-ln(q_i / p_i))`;
3. Uniform 1-bit Shannon entropy equals `ln 2`: `(1/2)(-ln(1/2)) + (1/2)(-ln(1/2)) ≈ᵣ ln 2`;
4. Genuine Riemann-integral lower bound `1/2 ≤ᵣ ln 2` via `realLn_ge_one_sub_inv`. -/
theorem bottom_up_gibbs_kl_divergence_nonneg_and_landauer_ln2
    (M : Nat) (p q : Fin M → CauchyReal)
    (hp : ∀ i : Fin M, RealPos (p i)) (hq : ∀ i : Fin M, RealPos (q i))
    (hp_sum : bud_realFinSum M p ≈ᵣ realOne) (hq_sum : bud_realFinSum M q ≈ᵣ realOne) :
    let ratio := fun i : Fin M => realMul (q i) (realInvPos (p i) (hp i))
    let hratio := fun i : Fin M => realMul_pos (hq i) (realInvPos_pos (p i) (hp i))
    let lnRatio := fun i : Fin M => realLnPos (ratio i) (hratio i)
    (∀ i : Fin M, realMul (p i) (lnRatio i) ≤ᵣ realSub (q i) (p i)) ∧
    (realZero ≤ᵣ bud_realFinSum M (fun i => realMul (p i) (realNeg (lnRatio i)))) ∧
    (realAdd
      (realMul bud_realHalf (realNeg (realLnPos bud_realHalf bud_realHalf_pos)))
      (realMul bud_realHalf (realNeg (realLnPos bud_realHalf bud_realHalf_pos))) ≈ᵣ
        realLnPos bud_realTwo bud_realTwo_pos) ∧
    (bud_realHalf ≤ᵣ realLnPos bud_realTwo bud_realTwo_pos) := by
  let ratio := fun i : Fin M => realMul (q i) (realInvPos (p i) (hp i))
  let hratio := fun i : Fin M => realMul_pos (hq i) (realInvPos_pos (p i) (hp i))
  let lnRatio := fun i : Fin M => realLnPos (ratio i) (hratio i)
  have hpt : ∀ i : Fin M, realMul (p i) (lnRatio i) ≤ᵣ realSub (q i) (p i) := fun i => by
    have hgibbs : lnRatio i ≤ᵣ realSub (ratio i) realOne :=
      realLnPos_le_sub_one (ratio i) (hratio i)
    have hmul_le := bud_realMul_le_mul_of_nonneg_left (bud_realLe_of_pos (hp i)) hgibbs
    have hpr : realMul (p i) (ratio i) ≈ᵣ q i := by
      unfold ratio
      exact realEquiv_trans (realEquiv_symm (realMul_assoc (p i) (q i) _))
        (realEquiv_trans (realMul_congr (realMul_comm (p i) (q i)) (realEquiv_refl _))
          (realEquiv_trans (realMul_assoc (q i) (p i) _)
            (realEquiv_trans (realMul_congr (realEquiv_refl (q i))
              (realMul_invPos_cancel (p i) (hp i)))
              (realMul_one (q i)))))
    have hrhs : realMul (p i) (realSub (ratio i) realOne) ≈ᵣ realSub (q i) (p i) :=
      realEquiv_trans (bud_realLeft_distrib_sub (p i) (ratio i) realOne)
        (realSub_congr hpr (realMul_one (p i)))
    exact realLe_congr (realEquiv_refl _) hrhs hmul_le
  have hkl : realZero ≤ᵣ bud_realFinSum M (fun i => realMul (p i) (realNeg (lnRatio i))) := by
    have hsum_le : bud_realFinSum M (fun i => realMul (p i) (lnRatio i)) ≤ᵣ
        bud_realFinSum M (fun i => realSub (q i) (p i)) :=
      bud_realFinSum_le_sum M _ _ hpt
    have hsum_zero : bud_realFinSum M (fun i => realSub (q i) (p i)) ≈ᵣ realZero :=
      realEquiv_trans (bud_realFinSum_sub M p q)
        (realEquiv_trans (realSub_congr hq_sum hp_sum) (bud_realSub_self realOne))
    have hle0 : bud_realFinSum M (fun i => realMul (p i) (lnRatio i)) ≤ᵣ realZero :=
      realLe_congr (realEquiv_refl _) hsum_zero hsum_le
    have hneg_ge : realZero ≤ᵣ realNeg (bud_realFinSum M (fun i => realMul (p i) (lnRatio i))) :=
      realLe_congr (fun k => ⟨0, fun _ _ => by
        show ratAbs (-0 - 0) ≤ invSucc k
        rw [neg_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
        (realEquiv_refl _) (bud_realNeg_le_neg hle0)
    have hneg_eq : realNeg (bud_realFinSum M (fun i => realMul (p i) (lnRatio i))) ≈ᵣ
        bud_realFinSum M (fun i => realMul (p i) (realNeg (lnRatio i))) := by
      refine realEquiv_trans (realEquiv_symm (bud_realFinSum_neg M _)) ?_
      have h_neg_sum : ∀ (K : Nat) (f g : Fin K → CauchyReal),
          bud_realFinSum K (fun i => realNeg (realMul (f i) (g i))) ≈ᵣ
          bud_realFinSum K (fun i => realMul (f i) (realNeg (g i))) := by
        intro K
        induction K with
        | zero =>
          intro _ _
          exact realEquiv_refl realZero
        | succ n ih =>
          intro f g
          have h0 : realNeg (realMul (f ⟨0, Nat.zero_lt_succ n⟩)
                (g ⟨0, Nat.zero_lt_succ n⟩)) ≈ᵣ
              realMul (f ⟨0, Nat.zero_lt_succ n⟩)
                (realNeg (g ⟨0, Nat.zero_lt_succ n⟩)) :=
            fun k => ⟨0, fun m _ => by
              show ratAbs (-((f ⟨0, Nat.zero_lt_succ n⟩).seq m * (g ⟨0, Nat.zero_lt_succ n⟩).seq m) -
                (f ⟨0, Nat.zero_lt_succ n⟩).seq m * -((g ⟨0, Nat.zero_lt_succ n⟩).seq m)) ≤ invSucc k
              rw [mul_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
          exact realAdd_congr h0
            (ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
      exact h_neg_sum M p lnRatio
    exact realLe_congr (realEquiv_refl realZero) hneg_eq hneg_ge
  have hln_half : realNeg (realLnPos bud_realHalf bud_realHalf_pos) ≈ᵣ
      realLnPos bud_realTwo bud_realTwo_pos := by
    have h1 : realLnPos bud_realHalf bud_realHalf_pos ≈ᵣ
        realLnPos (realInvPos bud_realTwo bud_realTwo_pos)
          (realInvPos_pos bud_realTwo bud_realTwo_pos) :=
      realLnPos_congr bud_realHalf_pos (realInvPos_pos bud_realTwo bud_realTwo_pos)
        bud_realHalf_equiv_inv_realTwo
    have h2 : realLnPos bud_realHalf bud_realHalf_pos ≈ᵣ
        realNeg (realLnPos bud_realTwo bud_realTwo_pos) :=
      realEquiv_trans h1 (realLnPos_inv bud_realTwo bud_realTwo_pos)
    exact realEquiv_trans (realNeg_congr h2) (fun k => ⟨0, fun n _ => by
      show ratAbs (-(-((realLnPos bud_realTwo bud_realTwo_pos).seq n)) -
        (realLnPos bud_realTwo bud_realTwo_pos).seq n) ≤ invSucc k
      rw [neg_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
  have hbit :
      realAdd
        (realMul bud_realHalf (realNeg (realLnPos bud_realHalf bud_realHalf_pos)))
        (realMul bud_realHalf (realNeg (realLnPos bud_realHalf bud_realHalf_pos))) ≈ᵣ
          realLnPos bud_realTwo bud_realTwo_pos := by
    let ln2 := realLnPos bud_realTwo bud_realTwo_pos
    exact realEquiv_trans
      (realAdd_congr (realMul_congr (realEquiv_refl bud_realHalf) hln_half)
        (realMul_congr (realEquiv_refl bud_realHalf) hln_half))
      (realEquiv_trans (bud_realAdd_self_eq_two_mul (realMul bud_realHalf ln2))
        (realEquiv_trans (realEquiv_symm (realMul_assoc bud_realTwo bud_realHalf ln2))
          (realEquiv_trans (realMul_congr bud_realTwo_mul_half (realEquiv_refl ln2))
            (realOne_mul ln2))))
  exact ⟨hpt, hkl, hbit, bud_realHalf_le_ln_two⟩

/-! ### Theorem 2: Logarithmic Ideal-Solution Mixing Entropy (`c ln c`) -/

/-- **Constructive Logarithmic Ideal-Solution Mixing Entropy** over `CauchyReal`.
For any binary mole fraction `x ∈ (0, 1)` with `S_mix(x) = -(x ln x + (1 - x) ln(1 - x))`:
1. `0 ≤ᵣ S_mix(x)` strictly derived from `realLnPos_le_sub_one`;
2. At equimolar composition `x = 1/2`, `1/2 ≤ᵣ S_mix(1/2)` via `realLn_ge_one_sub_inv`. -/
theorem bottom_up_ideal_solution_logarithmic_mixing_entropy_pos
    (x : CauchyReal) (hx_pos : RealPos x) (h1x_pos : RealPos (realSub realOne x))
    (hx_le1 : x ≤ᵣ realOne) (h0_le_x : realZero ≤ᵣ x) :
    let omx := realSub realOne x
    let S_mix := realNeg (realAdd (realMul x (realLnPos x hx_pos))
                                  (realMul omx (realLnPos omx h1x_pos)))
    (realZero ≤ᵣ S_mix) ∧
    (bud_realHalf ≤ᵣ
      realNeg (realAdd (realMul bud_realHalf (realLnPos bud_realHalf bud_realHalf_pos))
        (realMul (realSub realOne bud_realHalf)
          (realLnPos (realSub realOne bud_realHalf) bud_realOne_sub_half_pos)))) := by
  let omx := realSub realOne x
  have h1x_le1 : omx ≤ᵣ realOne := by
    intro k
    obtain ⟨N, hN⟩ := h0_le_x k
    refine ⟨N, fun n hn => ?_⟩
    show (1 + -(x.seq n)) ≤ 1 + invSucc k
    have hneg_le : -(x.seq n) ≤ invSucc k := by
      have hN0 : (0 : FieldLeanRat) ≤ x.seq n + invSucc k := hN n hn
      have ht := bud_rat_add_le_add_left hN0 (-(x.seq n))
      rwa [add_zero, ← add_assoc, neg_add_cancel, zero_add] at ht
    exact bud_rat_add_le_add_left hneg_le 1
  have hln_x_le0 : realLnPos x hx_pos ≤ᵣ realZero :=
    realLe_trans (realLnPos_le_sub_one x hx_pos)
      (realLe_congr (realEquiv_refl _) (bud_realSub_self realOne)
        (realAdd_le_add hx_le1 (realLe_refl (realNeg realOne))))
  have hln_1x_le0 : realLnPos omx h1x_pos ≤ᵣ realZero :=
    realLe_trans (realLnPos_le_sub_one omx h1x_pos)
      (realLe_congr (realEquiv_refl _) (bud_realSub_self realOne)
        (realAdd_le_add h1x_le1 (realLe_refl (realNeg realOne))))
  have ht1 : realMul x (realLnPos x hx_pos) ≤ᵣ realZero :=
    bud_realMul_nonpos_of_nonneg_nonpos h0_le_x hln_x_le0
  have ht2 : realMul omx (realLnPos omx h1x_pos) ≤ᵣ realZero :=
    bud_realMul_nonpos_of_nonneg_nonpos (bud_realLe_of_pos h1x_pos) hln_1x_le0
  have hsum_le0 : realAdd (realMul x (realLnPos x hx_pos))
      (realMul omx (realLnPos omx h1x_pos)) ≤ᵣ realZero :=
    realLe_congr (realEquiv_refl _) (realAdd_zero realZero) (realAdd_le_add ht1 ht2)
  have hS_mix_nn : realZero ≤ᵣ realNeg (realAdd (realMul x (realLnPos x hx_pos))
      (realMul omx (realLnPos omx h1x_pos))) :=
    realLe_congr (fun k => ⟨0, fun _ _ => by
      show ratAbs (-0 - 0) ≤ invSucc k
      rw [neg_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
      (realEquiv_refl _) (bud_realNeg_le_neg hsum_le0)
  have hln_half : realNeg (realLnPos bud_realHalf bud_realHalf_pos) ≈ᵣ
      realLnPos bud_realTwo bud_realTwo_pos := by
    have h1 := realLnPos_congr bud_realHalf_pos (realInvPos_pos bud_realTwo bud_realTwo_pos)
      bud_realHalf_equiv_inv_realTwo
    have h2 := realEquiv_trans h1 (realLnPos_inv bud_realTwo bud_realTwo_pos)
    exact realEquiv_trans (realNeg_congr h2) (fun k => ⟨0, fun n _ => by
      show ratAbs (-(-((realLnPos bud_realTwo bud_realTwo_pos).seq n)) -
        (realLnPos bud_realTwo bud_realTwo_pos).seq n) ≤ invSucc k
      rw [neg_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
  have hS_half_eq :
      realNeg (realAdd (realMul bud_realHalf (realLnPos bud_realHalf bud_realHalf_pos))
        (realMul (realSub realOne bud_realHalf)
          (realLnPos (realSub realOne bud_realHalf) bud_realOne_sub_half_pos))) ≈ᵣ
      realLnPos bud_realTwo bud_realTwo_pos := by
    let lnh := realLnPos bud_realHalf bud_realHalf_pos
    have hterm2 :
        realMul (realSub realOne bud_realHalf)
          (realLnPos (realSub realOne bud_realHalf) bud_realOne_sub_half_pos) ≈ᵣ
        realMul bud_realHalf lnh :=
      realMul_congr bud_realOne_sub_half
        (realLnPos_congr bud_realOne_sub_half_pos bud_realHalf_pos bud_realOne_sub_half)
    have hadd_eq :
        realNeg (realAdd (realMul bud_realHalf lnh)
          (realMul (realSub realOne bud_realHalf)
            (realLnPos (realSub realOne bud_realHalf) bud_realOne_sub_half_pos))) ≈ᵣ
        realAdd (realMul bud_realHalf (realNeg lnh)) (realMul bud_realHalf (realNeg lnh)) :=
      realEquiv_trans (realNeg_congr (realAdd_congr (realEquiv_refl _) hterm2))
        (fun k => ⟨0, fun n _ => by
          let h := bud_realHalf.seq n
          let l := lnh.seq n
          show ratAbs (-(h * l + h * l) - (h * -l + h * -l)) ≤ invSucc k
          rw [neg_add, mul_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
    let ln2 := realLnPos bud_realTwo bud_realTwo_pos
    exact realEquiv_trans hadd_eq
      (realEquiv_trans
        (realAdd_congr (realMul_congr (realEquiv_refl bud_realHalf) hln_half)
          (realMul_congr (realEquiv_refl bud_realHalf) hln_half))
        (realEquiv_trans (bud_realAdd_self_eq_two_mul (realMul bud_realHalf ln2))
          (realEquiv_trans (realEquiv_symm (realMul_assoc bud_realTwo bud_realHalf ln2))
            (realEquiv_trans (realMul_congr bud_realTwo_mul_half (realEquiv_refl ln2))
              (realOne_mul ln2)))))
  exact ⟨hS_mix_nn, realLe_congr (realEquiv_refl bud_realHalf) (realEquiv_symm hS_half_eq)
    bud_realHalf_le_ln_two⟩

/-! ### Theorem 3: Bottom-Up Cyclic Entropy-Production Derivation of Carnot Efficiency -/

/-- **Bottom-Up Cyclic Entropy-Production Derivation of the Carnot Efficiency Limit** over any
`[OrderedField F]`. For a cyclic working fluid returning to its initial internal energy
(`ΔU_cycle = 0`, so `W_net := Q_hot - Q_cold`) exchanging heat `Q_hot > 0` with a reservoir at
`T_hot` and `Q_cold` with a reservoir at `T_cold` (`0 < T_cold < T_hot`) with total irreversible
entropy production `σ_gen ≥ 0` satisfying `Q_cold / T_cold = Q_hot / T_hot + σ_gen`:
1. `W_net ≤ Q_hot * ((T_hot - T_cold) / T_hot)`;
2. `W_net / Q_hot ≤ (T_hot - T_cold) / T_hot`;
3. Equality holds iff the cycle is reversible (`σ_gen = 0`). -/
theorem bottom_up_clausius_cyclic_carnot_efficiency_limit
    {F : Type u} [OrderedField F]
    (T_hot T_cold Q_hot Q_cold σ_gen : F)
    (hTc_pos : (0 : F) < T_cold) (hTc_lt_Th : T_cold < T_hot)
    (hQh_pos : (0 : F) < Q_hot)
    (hσ_nonneg : (0 : F) ≤ σ_gen)
    (h_entropy_balance : Q_cold / T_cold = Q_hot / T_hot + σ_gen) :
    let W_net : F := Q_hot - Q_cold
    (W_net ≤ Q_hot * ((T_hot - T_cold) / T_hot)) ∧
    (W_net / Q_hot ≤ (T_hot - T_cold) / T_hot) ∧
    (W_net = Q_hot * ((T_hot - T_cold) / T_hot) ↔ σ_gen = 0) := by
  intro W_net
  have hTh_pos : (0 : F) < T_hot := OrderedField.lt_trans hTc_pos hTc_lt_Th
  have hTh_ne : T_hot ≠ 0 := ne_of_gt hTh_pos
  have hTc_ne : T_cold ≠ 0 := ne_of_gt hTc_pos
  have hbalance : Q_hot / T_hot - Q_cold / T_cold = -σ_gen := by
    rw [h_entropy_balance, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  have hgap : W_net - Q_hot * ((T_hot - T_cold) / T_hot) = -(T_cold * σ_gen) := by
    have hcarnot : Q_hot * ((T_hot - T_cold) / T_hot) = Q_hot - T_cold * (Q_hot / T_hot) := by
      rw [div_eq_mul_inv, sub_mul, mul_inv_cancel hTh_ne, mul_sub, mul_one,
          mul_comm T_cold (inv T_hot), ← mul_assoc Q_hot (inv T_hot) T_cold,
          ← div_eq_mul_inv Q_hot T_hot, mul_comm (Q_hot / T_hot) T_cold]
    have hcancel : (Q_hot - Q_cold) - (Q_hot - T_cold * (Q_hot / T_hot)) =
        T_cold * (Q_hot / T_hot) - Q_cold := by
      rw [sub_eq_add_neg (Q_hot - Q_cold),
          sub_eq_add_neg Q_hot Q_cold,
          sub_eq_add_neg Q_hot (T_cold * (Q_hot / T_hot)),
          neg_add, neg_neg,
          add_add_add_comm Q_hot (-Q_cold) (-Q_hot) (T_cold * (Q_hot / T_hot)),
          add_neg_cancel, zero_add,
          add_comm (-Q_cold), ← sub_eq_add_neg]
    calc
      W_net - Q_hot * ((T_hot - T_cold) / T_hot)
          = T_cold * (Q_hot / T_hot) - Q_cold := by rw [show W_net = Q_hot - Q_cold from rfl, hcarnot, hcancel]
      _ = T_cold * (Q_hot / T_hot - Q_cold / T_cold) := by
            rw [mul_sub, div_eq_mul_inv Q_cold T_cold,
                mul_comm Q_cold (inv T_cold), ← mul_assoc T_cold (inv T_cold) Q_cold,
                mul_inv_cancel hTc_ne, one_mul]
      _ = T_cold * (-σ_gen) := by rw [hbalance]
      _ = -(T_cold * σ_gen) := mul_neg T_cold σ_gen
  have hw_le : W_net ≤ Q_hot * ((T_hot - T_cold) / T_hot) := by
    have hneg_le : -(T_cold * σ_gen) ≤ 0 := by
      cases (le_iff_lt_or_eq _ _).mp hσ_nonneg with
      | inl hlt =>
        have hpos : (0 : F) < T_cold * σ_gen := by
          have h := mul_lt_mul_of_pos_left hlt hTc_pos
          rwa [mul_zero] at h
        have h1 := OrderedField.add_lt_add_left hpos (-(T_cold * σ_gen))
        rw [neg_add_cancel, add_zero] at h1
        exact (le_iff_lt_or_eq _ _).mpr (Or.inl h1)
      | inr heq =>
        rw [← heq, mul_zero, neg_zero]
        exact le_refl 0
    rw [← hgap] at hneg_le
    cases (le_iff_lt_or_eq _ _).mp hneg_le with
    | inl hlt =>
      have h := OrderedField.add_lt_add_left hlt (Q_hot * ((T_hot - T_cold) / T_hot))
      rw [add_comm (Q_hot * ((T_hot - T_cold) / T_hot)), sub_add_cancel, add_zero] at h
      exact (le_iff_lt_or_eq _ _).mpr (Or.inl h)
    | inr heq =>
      exact (le_iff_lt_or_eq _ _).mpr (Or.inr (sub_eq_zero_iff.mp heq))
  refine ⟨hw_le, ?_, ?_⟩
  · have hinvQh_pos : (0 : F) < inv Q_hot := inv_pos hQh_pos
    have hQh_ne : Q_hot ≠ 0 := ne_of_gt hQh_pos
    cases (le_iff_lt_or_eq _ _).mp hw_le with
    | inl hlt =>
      have h := mul_lt_mul_of_pos_left hlt hinvQh_pos
      rw [mul_comm (inv Q_hot) W_net, ← div_eq_mul_inv W_net Q_hot,
          ← mul_assoc (inv Q_hot) Q_hot, inv_mul_cancel hQh_ne, one_mul] at h
      exact (le_iff_lt_or_eq _ _).mpr (Or.inl h)
    | inr heq =>
      apply (le_iff_lt_or_eq _ _).mpr
      apply Or.inr
      rw [heq, div_eq_mul_inv, mul_comm Q_hot, mul_assoc, mul_inv_cancel hQh_ne, mul_one]
  · constructor
    · intro hweq
      have h0 : -(T_cold * σ_gen) = 0 := by
        rw [← hgap, hweq, sub_self]
      have hpos0 : T_cold * σ_gen = 0 := by
        have h := congrArg (fun t => -t) h0
        dsimp only at h
        rwa [neg_neg, neg_zero] at h
      have h1 := congrArg (fun t => inv T_cold * t) hpos0
      dsimp only at h1
      rwa [← mul_assoc, inv_mul_cancel hTc_ne, one_mul, mul_zero] at h1
    · intro hσ0
      have h0 : W_net - Q_hot * ((T_hot - T_cold) / T_hot) = 0 := by
        rw [hgap, hσ0, mul_zero, neg_zero]
      exact sub_eq_zero_iff.mp h0

/-! ### Theorem 4: Microscopic Doubly-Stochastic Derivation of Second Law & Carnot Bound -/

private theorem bud_realFinSum_swap (M N : Nat) (f : Fin M → Fin N → CauchyReal) :
    bud_realFinSum M (fun i => bud_realFinSum N (fun j => f i j)) ≈ᵣ
    bud_realFinSum N (fun j => bud_realFinSum M (fun i => f i j)) := by
  have hsplit : ∀ (K : Nat) (g h : Fin K → CauchyReal),
      realAdd (bud_realFinSum K g) (bud_realFinSum K h) ≈ᵣ
      bud_realFinSum K (fun j => realAdd (g j) (h j)) := by
    intro K
    induction K with
    | zero => intro _ _; exact realAdd_zero realZero
    | succ k ihk =>
      intro g h
      have ha : realAdd (realAdd (g ⟨0, Nat.zero_lt_succ k⟩) (bud_realFinSum k (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)))
                        (realAdd (h ⟨0, Nat.zero_lt_succ k⟩) (bud_realFinSum k (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) ≈ᵣ
                realAdd (realAdd (g ⟨0, Nat.zero_lt_succ k⟩) (h ⟨0, Nat.zero_lt_succ k⟩))
                        (realAdd (bud_realFinSum k (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
                                 (bud_realFinSum k (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) :=
        fun q => ⟨0, fun n _ => by
          show ratAbs (((g _).seq n + _ + ((h _).seq n + _)) - (((g _).seq n + (h _).seq n) + (_ + _))) ≤ invSucc q
          rw [add_add_add_comm, sub_self, ratAbs_zero]; exact invSucc_nonneg q⟩
      exact realEquiv_trans ha (realAdd_congr (realEquiv_refl _) (ihk _ _))
  induction M with
  | zero =>
    induction N with
    | zero => exact realEquiv_refl realZero
    | succ n ihn =>
      exact realEquiv_trans (realEquiv_symm (realAdd_zero realZero))
        (realAdd_congr (realEquiv_refl realZero)
          (ihn (fun i j => f i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)))
  | succ m ihm =>
    have ih := ihm (fun i j => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j)
    have h1 := realAdd_congr (realEquiv_refl (bud_realFinSum N (fun j => f ⟨0, Nat.zero_lt_succ m⟩ j))) ih
    exact realEquiv_trans h1 (hsplit N _ _)

private theorem bud_realRight_distrib_sub (u v w : CauchyReal) :
    realMul (realSub u v) w ≈ᵣ realSub (realMul u w) (realMul v w) := fun k =>
  ⟨0, fun n _ => by
    show ratAbs ((u.seq n + -(v.seq n)) * w.seq n - (u.seq n * w.seq n + -(v.seq n * w.seq n))) ≤
      invSucc k
    rw [add_mul, neg_mul, sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

private theorem bud_realFinSum_mul_right (c : CauchyReal) : ∀ (M : Nat) (f : Fin M → CauchyReal),
    bud_realFinSum M (fun i => realMul (f i) c) ≈ᵣ realMul (bud_realFinSum M f) c
  | 0, _ => fun k => ⟨0, fun n _ => by
      show ratAbs (0 - 0 * c.seq n) ≤ invSucc k
      rw [zero_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  | m + 1, f =>
    realEquiv_trans
      (realAdd_congr (realEquiv_refl _) (bud_realFinSum_mul_right c m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)))
      (realEquiv_symm (realRight_distrib _ _ c))

private theorem bud_realFinSum_congr : ∀ (M : Nat) (f g : Fin M → CauchyReal),
    (∀ i : Fin M, f i ≈ᵣ g i) → bud_realFinSum M f ≈ᵣ bud_realFinSum M g
  | 0, _, _, _ => realEquiv_refl realZero
  | m + 1, f, g, h =>
    realAdd_congr (h ⟨0, Nat.zero_lt_succ m⟩)
      (bud_realFinSum_congr m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                              (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                              (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

private theorem bud_realDiv_mul_cancel {a b : CauchyReal} (hb : RealPos b) :
    realMul b (realMul a (realInvPos b hb)) ≈ᵣ a :=
  realEquiv_trans (realEquiv_symm (realMul_assoc b a _))
    (realEquiv_trans (realMul_congr (realMul_comm b a) (realEquiv_refl _))
      (realEquiv_trans (realMul_assoc a b _)
        (realEquiv_trans (realMul_congr (realEquiv_refl a) (realMul_invPos_cancel b hb))
          (realMul_one a))))

/-- **Microscopic Doubly-Stochastic Derivation of Non-Negative Gibbs Entropy Production &
    Carnot Efficiency Limit** over `CauchyReal`.
    For any finite microstate space `Fin M` with positive initial distribution `p` (`∑_j p_j ≈ᵣ 1`)
    and any doubly-stochastic (bijective/microstate-conserving) transition matrix `T_{ij} ≥ᵣ 0`
    (`∑_i T_{ij} ≈ᵣ 1`, `∑_j T_{ij} ≈ᵣ 1`), with evolved state `q_i := ∑_j T_{ij} p_j >ᵣ 0`:
    1. Probability conservation: `∑_i q_i ≈ᵣ 1`;
    2. Non-negative Gibbs entropy production `0 ≤ᵣ ΔS_Gibbs := S(q) - S(p)` is **derived** from
       microstate conservation and concavity of `realLnPos` (`realLnPos_le_sub_one`), NOT assumed;
    3. Chaining `σ_gen := ΔS_Gibbs` into the cyclic Carnot entropy balance
       `Q_cold / T_cold ≈ᵣ Q_hot / T_hot + ΔS_Gibbs` yields the Carnot work bound
       `Q_hot - Q_cold ≤ᵣ Q_hot * ((T_hot - T_cold) / T_hot)` with zero assumed `σ_gen ≥ 0`. -/
theorem bottom_up_doubly_stochastic_gibbs_entropy_nondecrease_and_carnot
    (M : Nat) (p : Fin M → CauchyReal) (T : Fin M → Fin M → CauchyReal)
    (hp : ∀ j : Fin M, RealPos (p j))
    (hp_sum : bud_realFinSum M p ≈ᵣ realOne)
    (hT_nn : ∀ i j : Fin M, realZero ≤ᵣ T i j)
    (hT_col : ∀ j : Fin M, bud_realFinSum M (fun i => T i j) ≈ᵣ realOne)
    (hT_row : ∀ i : Fin M, bud_realFinSum M (fun j => T i j) ≈ᵣ realOne)
    (hq : ∀ i : Fin M, RealPos (bud_realFinSum M (fun j => realMul (T i j) (p j))))
    (T_hot T_cold Q_hot Q_cold : CauchyReal)
    (hTc_pos : RealPos T_cold) (hTh_pos : RealPos T_hot)
    (h_entropy_balance :
      realMul Q_cold (realInvPos T_cold hTc_pos) ≈ᵣ
        realAdd (realMul Q_hot (realInvPos T_hot hTh_pos))
          (realSub
            (realNeg (bud_realFinSum M (fun i =>
              let qi := bud_realFinSum M (fun j => realMul (T i j) (p j))
              realMul qi (realLnPos qi (hq i)))))
            (realNeg (bud_realFinSum M (fun j =>
              realMul (p j) (realLnPos (p j) (hp j))))))) :
    let q := fun i : Fin M => bud_realFinSum M (fun j => realMul (T i j) (p j))
    let S_p := realNeg (bud_realFinSum M (fun j => realMul (p j) (realLnPos (p j) (hp j))))
    let S_q := realNeg (bud_realFinSum M (fun i => realMul (q i) (realLnPos (q i) (hq i))))
    let ΔS := realSub S_q S_p
    let W_net := realSub Q_hot Q_cold
    let W_carnot := realMul Q_hot (realMul (realSub T_hot T_cold) (realInvPos T_hot hTh_pos))
    (bud_realFinSum M q ≈ᵣ realOne) ∧
    (realZero ≤ᵣ ΔS) ∧
    (W_net ≤ᵣ W_carnot) := by
  intro q S_p S_q ΔS W_net W_carnot
  -- (1) Probability conservation: ∑_i q_i = ∑_j (∑_i T_{ij}) p_j = ∑_j p_j = 1
  have hq_sum : bud_realFinSum M q ≈ᵣ realOne :=
    realEquiv_trans (bud_realFinSum_swap M M (fun i j => realMul (T i j) (p j)))
      (realEquiv_trans
        (bud_realFinSum_congr M _ p (fun j =>
          realEquiv_trans (bud_realFinSum_mul_right (p j) M (fun i => T i j))
            (realEquiv_trans (realMul_congr (hT_col j) (realEquiv_refl (p j)))
              (realOne_mul (p j)))))
        hp_sum)
  -- (2) Derive ΔS = ∑_i ∑_j T_{ij} p_j (-ln(q_i / p_j)) ≥ 0 from realLnPos_le_sub_one
  let ratio := fun i j : Fin M => realMul (q i) (realInvPos (p j) (hp j))
  let hratio := fun i j : Fin M => realMul_pos (hq i) (realInvPos_pos (p j) (hp j))
  let lnRatio := fun i j : Fin M => realLnPos (ratio i j) (hratio i j)
  have hpt : ∀ i j : Fin M,
      realMul (T i j) (realSub (p j) (q i)) ≤ᵣ
      realMul (T i j) (realMul (p j) (realNeg (lnRatio i j))) := fun i j => by
    have hgibbs : lnRatio i j ≤ᵣ realSub (ratio i j) realOne :=
      realLnPos_le_sub_one (ratio i j) (hratio i j)
    have hmul_p := bud_realMul_le_mul_of_nonneg_left (bud_realLe_of_pos (hp j)) hgibbs
    have hrhs : realMul (p j) (realSub (ratio i j) realOne) ≈ᵣ realSub (q i) (p j) :=
      realEquiv_trans (bud_realLeft_distrib_sub (p j) (ratio i j) realOne)
        (realSub_congr (bud_realDiv_mul_cancel (hp j)) (realMul_one (p j)))
    have hle_qp : realMul (p j) (lnRatio i j) ≤ᵣ realSub (q i) (p j) :=
      realLe_congr (realEquiv_refl _) hrhs hmul_p
    have hneg_le : realSub (p j) (q i) ≤ᵣ realMul (p j) (realNeg (lnRatio i j)) := by
      have h1 := bud_realNeg_le_neg hle_qp
      have hl : realNeg (realSub (q i) (p j)) ≈ᵣ realSub (p j) (q i) := fun k =>
        ⟨0, fun n _ => by
          show ratAbs (-((q i).seq n + -((p j).seq n)) - ((p j).seq n + -((q i).seq n))) ≤ invSucc k
          rw [neg_add, neg_neg, add_comm, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
      have hr : realNeg (realMul (p j) (lnRatio i j)) ≈ᵣ
          realMul (p j) (realNeg (lnRatio i j)) := fun k =>
        ⟨0, fun n _ => by
          show ratAbs (-((p j).seq n * (lnRatio i j).seq n) -
            (p j).seq n * -((lnRatio i j).seq n)) ≤ invSucc k
          rw [mul_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
      exact realLe_congr hl hr h1
    exact bud_realMul_le_mul_of_nonneg_left (hT_nn i j) hneg_le
  -- Lower bound double sum: ∑_i ∑_j T_{ij}(p_j - q_i) = ∑_j p_j - ∑_i q_i = 1 - 1 = 0
  have hlb_zero :
      bud_realFinSum M (fun i => bud_realFinSum M (fun j => realMul (T i j) (realSub (p j) (q i)))) ≈ᵣ
      realZero := by
    have hsplit_in : ∀ i : Fin M,
        bud_realFinSum M (fun j => realMul (T i j) (realSub (p j) (q i))) ≈ᵣ
        realSub (bud_realFinSum M (fun j => realMul (T i j) (p j)))
                (bud_realFinSum M (fun j => realMul (T i j) (q i))) := fun i =>
      realEquiv_trans
        (bud_realFinSum_congr M _ _ (fun j => bud_realLeft_distrib_sub (T i j) (p j) (q i)))
        (bud_realFinSum_sub M (fun j => realMul (T i j) (q i)) (fun j => realMul (T i j) (p j)))
    have houter := realEquiv_trans
      (bud_realFinSum_congr M _ _ hsplit_in)
      (bud_realFinSum_sub M
        (fun i => bud_realFinSum M (fun j => realMul (T i j) (q i)))
        (fun i => bud_realFinSum M (fun j => realMul (T i j) (p j))))
    have hTq_eq : bud_realFinSum M (fun i => bud_realFinSum M (fun j => realMul (T i j) (q i))) ≈ᵣ
        bud_realFinSum M q :=
      bud_realFinSum_congr M _ q (fun i =>
        realEquiv_trans (bud_realFinSum_mul_right (q i) M (fun j => T i j))
          (realEquiv_trans (realMul_congr (hT_row i) (realEquiv_refl (q i)))
            (realOne_mul (q i))))
    exact realEquiv_trans houter
      (realEquiv_trans (realSub_congr hq_sum (realEquiv_trans hTq_eq hq_sum))
        (bud_realSub_self realOne))
  -- Upper double sum equals ΔS = S_q - S_p
  have hlnRatio_eq : ∀ i j : Fin M,
      realNeg (lnRatio i j) ≈ᵣ realSub (realLnPos (p j) (hp j)) (realLnPos (q i) (hq i)) :=
    fun i j => by
      have hm := realLnPos_mul (q i) (realInvPos (p j) (hp j)) (hq i) (realInvPos_pos (p j) (hp j))
      have hi := realLnPos_inv (p j) (hp j)
      have h1 : lnRatio i j ≈ᵣ realSub (realLnPos (q i) (hq i)) (realLnPos (p j) (hp j)) :=
        realEquiv_trans hm (realAdd_congr (realEquiv_refl _) hi)
      exact realEquiv_trans (realNeg_congr h1) (fun k => ⟨0, fun n _ => by
        show ratAbs (-((realLnPos (q i) (hq i)).seq n + -((realLnPos (p j) (hp j)).seq n)) -
          ((realLnPos (p j) (hp j)).seq n + -((realLnPos (q i) (hq i)).seq n))) ≤ invSucc k
        rw [neg_add, neg_neg, add_comm, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
  have hΔS_eq :
      bud_realFinSum M (fun i => bud_realFinSum M (fun j =>
        realMul (T i j) (realMul (p j) (realNeg (lnRatio i j))))) ≈ᵣ ΔS := by
    have hstep1 := bud_realFinSum_congr M _ _ (fun i =>
      bud_realFinSum_congr M _ _ (fun j =>
        realEquiv_trans
          (realMul_congr (realEquiv_refl (T i j))
            (realEquiv_trans (realMul_congr (realEquiv_refl (p j)) (hlnRatio_eq i j))
              (bud_realLeft_distrib_sub (p j) (realLnPos (p j) (hp j)) (realLnPos (q i) (hq i)))))
          (bud_realLeft_distrib_sub (T i j)
            (realMul (p j) (realLnPos (p j) (hp j)))
            (realMul (p j) (realLnPos (q i) (hq i))))))
    have hstep2 := bud_realFinSum_congr M _ _ (fun i =>
      bud_realFinSum_sub M
        (fun j => realMul (T i j) (realMul (p j) (realLnPos (q i) (hq i))))
        (fun j => realMul (T i j) (realMul (p j) (realLnPos (p j) (hp j)))))
    have hstep3 := bud_realFinSum_sub M
      (fun i => bud_realFinSum M (fun j => realMul (T i j) (realMul (p j) (realLnPos (q i) (hq i)))))
      (fun i => bud_realFinSum M (fun j => realMul (T i j) (realMul (p j) (realLnPos (p j) (hp j)))))
    have hterm_p :
        bud_realFinSum M (fun i => bud_realFinSum M (fun j =>
          realMul (T i j) (realMul (p j) (realLnPos (p j) (hp j))))) ≈ᵣ
        bud_realFinSum M (fun j => realMul (p j) (realLnPos (p j) (hp j))) :=
      realEquiv_trans (bud_realFinSum_swap M M _)
        (bud_realFinSum_congr M _ _ (fun j =>
          realEquiv_trans (bud_realFinSum_mul_right (realMul (p j) (realLnPos (p j) (hp j))) M (fun i => T i j))
            (realEquiv_trans (realMul_congr (hT_col j) (realEquiv_refl _))
              (realOne_mul _))))
    have hterm_q :
        bud_realFinSum M (fun i => bud_realFinSum M (fun j =>
          realMul (T i j) (realMul (p j) (realLnPos (q i) (hq i))))) ≈ᵣ
        bud_realFinSum M (fun i => realMul (q i) (realLnPos (q i) (hq i))) :=
      bud_realFinSum_congr M _ _ (fun i =>
        realEquiv_trans
          (bud_realFinSum_congr M _ _ (fun j =>
            realEquiv_symm (realMul_assoc (T i j) (p j) (realLnPos (q i) (hq i)))))
          (bud_realFinSum_mul_right (realLnPos (q i) (hq i)) M (fun j => realMul (T i j) (p j))))
    have hflip : ∀ a b : CauchyReal, realSub a b ≈ᵣ realSub (realNeg b) (realNeg a) :=
      fun a b k => ⟨0, fun n _ => by
        show ratAbs ((a.seq n + -(b.seq n)) - (-(b.seq n) + -(-(a.seq n)))) ≤ invSucc k
        rw [neg_neg, add_comm (-(b.seq n)), sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
    exact realEquiv_trans hstep1
      (realEquiv_trans hstep2
        (realEquiv_trans hstep3
          (realEquiv_trans (realSub_congr hterm_p hterm_q) (hflip _ _))))
  have hΔS_nn : realZero ≤ᵣ ΔS :=
    realLe_congr hlb_zero hΔS_eq
      (bud_realFinSum_le_sum M _ _ (fun i =>
        bud_realFinSum_le_sum M _ _ (fun j => hpt i j)))
  -- (3) Chain derived ΔS ≥ 0 into the Carnot efficiency bound
  have hcarnot_eq : W_carnot ≈ᵣ
      realSub Q_hot (realMul T_cold (realMul Q_hot (realInvPos T_hot hTh_pos))) := by
    have h1 : realMul (realSub T_hot T_cold) (realInvPos T_hot hTh_pos) ≈ᵣ
        realSub realOne (realMul T_cold (realInvPos T_hot hTh_pos)) :=
      realEquiv_trans
        (bud_realRight_distrib_sub T_hot T_cold (realInvPos T_hot hTh_pos))
        (realSub_congr (realMul_invPos_cancel T_hot hTh_pos) (realEquiv_refl _))
    exact realEquiv_trans
      (realMul_congr (realEquiv_refl Q_hot) h1)
      (realEquiv_trans
        (bud_realLeft_distrib_sub Q_hot realOne (realMul T_cold (realInvPos T_hot hTh_pos)))
        (realSub_congr (realMul_one Q_hot)
          (realEquiv_trans (realEquiv_symm (realMul_assoc Q_hot T_cold _))
            (realEquiv_trans (realMul_congr (realMul_comm Q_hot T_cold) (realEquiv_refl _))
              (realMul_assoc T_cold Q_hot _)))))
  have hQc_eq : Q_cold ≈ᵣ
      realAdd (realMul T_cold (realMul Q_hot (realInvPos T_hot hTh_pos)))
              (realMul T_cold ΔS) :=
    realEquiv_trans (realEquiv_symm (bud_realDiv_mul_cancel hTc_pos))
      (realEquiv_trans (realMul_congr (realEquiv_refl T_cold) h_entropy_balance)
        (realLeft_distrib T_cold _ ΔS))
  have hgap_eq : realSub W_carnot W_net ≈ᵣ realMul T_cold ΔS := by
    refine realEquiv_trans (realSub_congr hcarnot_eq (realSub_congr (realEquiv_refl Q_hot) hQc_eq)) ?_
    intro k; refine ⟨0, fun n _ => ?_⟩
    let qh := Q_hot.seq n
    let a := T_cold.seq n * (Q_hot.seq n * (realInvPos T_hot hTh_pos).seq n)
    let d := T_cold.seq n * ΔS.seq n
    show ratAbs (((qh + -a) + -(qh + -(a + d))) - d) ≤ invSucc k
    rw [neg_add, neg_neg, add_add_add_comm qh (-a) (-qh) (a + d), add_neg_cancel, zero_add,
        ← add_assoc, neg_add_cancel, zero_add, sub_self, ratAbs_zero]
    exact invSucc_nonneg k
  have hTc_dS_nn : realZero ≤ᵣ realMul T_cold ΔS :=
    realLe_congr (fun k => ⟨0, fun n _ => by
      show ratAbs (T_cold.seq n * 0 - 0) ≤ invSucc k
      rw [mul_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
      (realEquiv_refl _)
      (bud_realMul_le_mul_of_nonneg_left (bud_realLe_of_pos hTc_pos) hΔS_nn)
  have hW_le : W_net ≤ᵣ W_carnot :=
    bud_realLe_of_sub_nonneg (realLe_congr (realEquiv_refl _) (realEquiv_symm hgap_eq) hTc_dS_nn)
  exact ⟨hq_sum, hΔS_nn, hW_le⟩

end BottomUpWave2AnalyticThermo


end AxiomaticCircuits



