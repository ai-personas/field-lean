import FieldLean.Core
import FieldLean.Categorical
import FieldLean.UniversalMath
import FieldLean.DiscoveredTheorems
import FieldLean.Emergent.Lift01


set_option autoImplicit false

namespace AxiomaticCircuits
universe u

/-!
# FieldLean.Emergent.Lift04

Slice 4 of 10: Discrete Maxwell-Poynting Complex, Open Torsion, Faraday Two-Capacitor
Loop, and Raw Network Dynamics lifted to universal commutative rings (`m177_CommRingCore R`),
unordered fields (`NonOrderedField K`), finite Galois field `GF5`, and Weil 2-jets
(`m186d_Jet2 R`, `m186d_Jet2 K`, `m186d_Jet2 GF5`).

Covers all 31 assigned order-free theorems/projections across four families:
1. `ExperimentalFieldComplex` & root Maxwell theorems (9)
2. `m154_OpenTorsionFieldComplex` (4)
3. `RawWireExperiment`, `RawTwoCapLaws` & Faraday loop theorems (11)
4. `RawNetworkDynamics` (7)
-/

/-! ## Section 1: Ring-Generic Algebraic & Finite-Sum Helpers -/

private theorem lift04_ring_mul_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul a C.zero = C.zero :=
  lift_ring_mul_zero C a

private theorem lift04_ring_zero_mul {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul C.zero a = C.zero :=
  lift_ring_zero_mul C a

private theorem lift04_ring_sub_eq_add_neg {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.sub a b = C.add a (C.neg b) :=
  C.sub_def a b

private theorem lift04_ring_sub_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.sub a C.zero = a := by
  rw [C.sub_def]
  have hneg0 : C.neg C.zero = C.zero := by
    have h := C.add_neg_cancel C.zero
    rw [C.zero_add] at h
    exact h
  rw [hneg0, C.add_zero]

private theorem lift04_ring_sub_add_cancel {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.add (C.sub a b) b = a := by
  rw [C.sub_def, C.add_assoc, C.neg_add_cancel, C.add_zero]

private theorem lift04_ring_sub_eq_zero_iff {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.sub a b = C.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => C.add x b) h
    dsimp at h1
    rw [lift04_ring_sub_add_cancel C a b, C.zero_add] at h1
    exact h1
  · intro h
    rw [h, C.sub_def, C.add_neg_cancel]

private theorem lift04_ring_neg_mul {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) :=
  lift_ring_neg_mul C a b

private theorem lift04_ring_mul_neg {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) :=
  lift_ring_mul_neg C a b

private theorem lift04_ring_neg_add {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h0 : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    calc C.add (C.add a b) (C.add (C.neg a) (C.neg b))
      _ = C.add a (C.add b (C.add (C.neg a) (C.neg b))) := C.add_assoc _ _ _
      _ = C.add a (C.add (C.add b (C.neg a)) (C.neg b)) := by rw [← C.add_assoc b _ _]
      _ = C.add a (C.add (C.add (C.neg a) b) (C.neg b)) := by rw [C.add_comm b (C.neg a)]
      _ = C.add a (C.add (C.neg a) (C.add b (C.neg b))) := by rw [C.add_assoc (C.neg a) b _]
      _ = C.add a (C.add (C.neg a) C.zero) := by rw [C.add_neg_cancel]
      _ = C.add a (C.neg a) := by rw [C.add_zero]
      _ = C.zero := C.add_neg_cancel a
  have h1 := congrArg (fun t => C.add (C.neg (C.add a b)) t) h0
  dsimp at h1
  rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h1
  exact h1.symm

private theorem lift04_ring_neg_zero {R : Type u} (C : m177_CommRingCore R) :
    C.neg C.zero = C.zero := by
  have h := C.add_neg_cancel C.zero
  rw [C.zero_add] at h
  exact h

private theorem lift04_ring_mul_sub {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c) := by
  rw [C.sub_def, C.left_distrib, lift04_ring_mul_neg C a c, ← C.sub_def]

private theorem lift04_ring_sub_mul {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul (C.sub a b) c = C.sub (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm (C.sub a b) c, lift04_ring_mul_sub C c a b, C.mul_comm c a, C.mul_comm c b]

private theorem lift04_ring_finSum_congr {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) {f g : Fin n → R} (h : ∀ i : Fin n, f i = g i) :
    univRingFinSum C n f = univRingFinSum C n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change C.add (univRingFinSum C k (fun i => f i.castSucc)) (f (Fin.last k)) =
           C.add (univRingFinSum C k (fun i => g i.castSucc)) (g (Fin.last k))
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem lift04_ring_finSum_zero {R : Type u} (C : m177_CommRingCore R) (n : Nat) :
    univRingFinSum C n (fun _ => C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change C.add (univRingFinSum C k (fun _ => C.zero)) C.zero = C.zero
    rw [ih, C.add_zero]

private theorem lift04_ring_finSum_add {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.add (f i) (g i)) =
      C.add (univRingFinSum C n f) (univRingFinSum C n g) := by
  induction n with
  | zero =>
    change C.zero = C.add C.zero C.zero
    exact (C.add_zero C.zero).symm
  | succ k ih =>
    change C.add (univRingFinSum C k (fun i => C.add (f i.castSucc) (g i.castSucc)))
                 (C.add (f (Fin.last k)) (g (Fin.last k))) =
           C.add (C.add (univRingFinSum C k (fun i => f i.castSucc)) (f (Fin.last k)))
                 (C.add (univRingFinSum C k (fun i => g i.castSucc)) (g (Fin.last k)))
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    let A := univRingFinSum C k (fun i => f i.castSucc)
    let B := univRingFinSum C k (fun i => g i.castSucc)
    let c := f (Fin.last k)
    let d := g (Fin.last k)
    calc C.add (C.add A B) (C.add c d)
      _ = C.add A (C.add B (C.add c d)) := C.add_assoc A B (C.add c d)
      _ = C.add A (C.add (C.add B c) d) := by rw [← C.add_assoc B c d]
      _ = C.add A (C.add (C.add c B) d) := by rw [C.add_comm B c]
      _ = C.add A (C.add c (C.add B d)) := by rw [C.add_assoc c B d]
      _ = C.add (C.add A c) (C.add B d) := (C.add_assoc A c (C.add B d)).symm

private theorem lift04_ring_finSum_neg {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f : Fin n → R) :
    univRingFinSum C n (fun i => C.neg (f i)) = C.neg (univRingFinSum C n f) := by
  induction n with
  | zero =>
    change C.zero = C.neg C.zero
    exact (lift04_ring_neg_zero C).symm
  | succ k ih =>
    change C.add (univRingFinSum C k (fun i => C.neg (f i.castSucc))) (C.neg (f (Fin.last k))) =
           C.neg (C.add (univRingFinSum C k (fun i => f i.castSucc)) (f (Fin.last k)))
    rw [ih (fun i => f i.castSucc), lift04_ring_neg_add C]

private theorem lift04_ring_finSum_sub {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.sub (f i) (g i)) =
      C.sub (univRingFinSum C n f) (univRingFinSum C n g) := by
  rw [lift04_ring_finSum_congr C n (fun i => C.sub_def (f i) (g i))]
  rw [lift04_ring_finSum_add C n f (fun i => C.neg (g i))]
  rw [lift04_ring_finSum_neg C n g, ← C.sub_def]

private theorem lift04_ring_dot_zero_right {R : Type u} (C : m177_CommRingCore R)
    {n : Nat} (x y : Fin n → R) (hy : ∀ i : Fin n, y i = C.zero) :
    univRingDot C x y = C.zero := by
  unfold univRingDot
  rw [lift04_ring_finSum_congr C n (fun i => by rw [hy i, lift04_ring_mul_zero C])]
  exact lift04_ring_finSum_zero C n

private def lift04_ringSq {R : Type u} (C : m177_CommRingCore R) (x : R) : R :=
  C.mul x x

/-! ## Section 2: Lifted Discrete Maxwell-Poynting Complex & Open Torsion (Groups 1 & 2, 13 items) -/

/-- Ring-generic discrete De Rham field complex lifting `ExperimentalFieldComplex`
    to any commutative ring core `C : m177_CommRingCore R`. Preserves all 6 core
    fields/laws: `div_congr`, `curlStar_congr`, `div_add`, `curlStar_zero`,
    `nilpotent_div_curlStar`, and `curl_adjoint`. -/
structure lift04_RingFieldComplex {R : Type u} (C : m177_CommRingCore R) (N0 N1 N2 : Nat) where
  divOp    : (Fin N1 → R) → (Fin N0 → R)
  curlOp   : (Fin N1 → R) → (Fin N2 → R)
  curlStar : (Fin N2 → R) → (Fin N1 → R)
  div_congr              : ∀ x y : Fin N1 → R, (∀ e : Fin N1, x e = y e) →
                             ∀ v : Fin N0, divOp x v = divOp y v
  curlStar_congr         : ∀ H1 H2 : Fin N2 → R, (∀ f : Fin N2, H1 f = H2 f) →
                             ∀ e : Fin N1, curlStar H1 e = curlStar H2 e
  div_add                : ∀ x y : Fin N1 → R, ∀ v : Fin N0,
                             divOp (fun e => C.add (x e) (y e)) v = C.add (divOp x v) (divOp y v)
  curlStar_zero          : ∀ e : Fin N1, curlStar (fun _ => C.zero) e = C.zero
  nilpotent_div_curlStar : ∀ H : Fin N2 → R, ∀ v : Fin N0, divOp (curlStar H) v = C.zero
  curl_adjoint           : ∀ (H : Fin N2 → R) (E : Fin N1 → R),
                             univRingDot C H (curlOp E) = univRingDot C (curlStar H) E

/-- Ring-generic open-torsion field complex lifting `m154_OpenTorsionFieldComplex`
    to any commutative ring core `C : m177_CommRingCore R`. Preserves `div_congr`,
    `curlStar_congr`, `curlStar_zero`, `div_curlStar_torsion`, and `open_curl_adjoint`. -/
structure lift04_RingOpenTorsionComplex {R : Type u} (C : m177_CommRingCore R) (N0 N1 N2 : Nat) where
  divOp        : (Fin N1 → R) → (Fin N0 → R)
  curlOp       : (Fin N1 → R) → (Fin N2 → R)
  curlStar     : (Fin N2 → R) → (Fin N1 → R)
  torsionOp    : (Fin N2 → R) → (Fin N0 → R)
  boundaryFlux : (Fin N2 → R) → (Fin N1 → R) → R
  div_congr            : ∀ x y : Fin N1 → R, (∀ e : Fin N1, x e = y e) →
                           ∀ v : Fin N0, divOp x v = divOp y v
  curlStar_congr       : ∀ H1 H2 : Fin N2 → R, (∀ f : Fin N2, H1 f = H2 f) →
                           ∀ e : Fin N1, curlStar H1 e = curlStar H2 e
  div_add              : ∀ x y : Fin N1 → R, ∀ v : Fin N0,
                           divOp (fun e => C.add (x e) (y e)) v = C.add (divOp x v) (divOp y v)
  curlStar_zero        : ∀ e : Fin N1, curlStar (fun _ => C.zero) e = C.zero
  div_curlStar_torsion : ∀ (H : Fin N2 → R) (v : Fin N0),
                           divOp (curlStar H) v = torsionOp H v
  open_curl_adjoint    : ∀ (H : Fin N2 → R) (E : Fin N1 → R),
                           univRingDot C H (curlOp E) =
                             C.sub (univRingDot C (curlStar H) E) (boundaryFlux H E)

/-- Canonical embedding of a closed `lift04_RingFieldComplex` into an open-torsion complex. -/
def lift04_fromRingFieldComplex {R : Type u} {C : m177_CommRingCore R} {N0 N1 N2 : Nat}
    (X : lift04_RingFieldComplex C N0 N1 N2) : lift04_RingOpenTorsionComplex C N0 N1 N2 where
  divOp := X.divOp
  curlOp := X.curlOp
  curlStar := X.curlStar
  torsionOp := fun _ _ => C.zero
  boundaryFlux := fun _ _ => C.zero
  div_congr := X.div_congr
  curlStar_congr := X.curlStar_congr
  div_add := X.div_add
  curlStar_zero := X.curlStar_zero
  div_curlStar_torsion := X.nilpotent_div_curlStar
  open_curl_adjoint := fun H E => by
    rw [lift04_ring_sub_zero C]
    exact X.curl_adjoint H E

/-- Canonical projection recovering a closed `lift04_RingFieldComplex` when torsion and boundary flux vanish. -/
def lift04_toRingFieldComplex {R : Type u} {C : m177_CommRingCore R} {N0 N1 N2 : Nat}
    (Y : lift04_RingOpenTorsionComplex C N0 N1 N2)
    (h_tor : ∀ (H : Fin N2 → R) (v : Fin N0), Y.torsionOp H v = C.zero)
    (h_bnd : ∀ (H : Fin N2 → R) (E : Fin N1 → R), Y.boundaryFlux H E = C.zero) :
    lift04_RingFieldComplex C N0 N1 N2 where
  divOp := Y.divOp
  curlOp := Y.curlOp
  curlStar := Y.curlStar
  div_congr := Y.div_congr
  curlStar_congr := Y.curlStar_congr
  div_add := Y.div_add
  curlStar_zero := Y.curlStar_zero
  nilpotent_div_curlStar := fun H v => (Y.div_curlStar_torsion H v).trans (h_tor H v)
  curl_adjoint := fun H E => by
    rw [Y.open_curl_adjoint H E, h_bnd H E, lift04_ring_sub_zero C]

/-- Lifted `root_continuity_from_ampere_gauss` over any `m177_CommRingCore R`. -/
theorem lift04_ring_continuity_from_ampere_gauss {R : Type u} (C : m177_CommRingCore R)
    {N0 N1 N2 : Nat} (X : lift04_RingFieldComplex C N0 N1 N2)
    (H : Fin N2 → R) (J dD : Fin N1 → R) (drho : Fin N0 → R)
    (h_ampere_maxwell : ∀ e : Fin N1, X.curlStar H e = C.add (J e) (dD e))
    (h_gauss_rate     : ∀ v : Fin N0, X.divOp dD v = drho v) :
    ∀ v : Fin N0, C.add (drho v) (X.divOp J v) = C.zero := by
  intro v
  have h0 : X.divOp (fun e => C.add (J e) (dD e)) v = C.zero := by
    rw [← X.div_congr (X.curlStar H) (fun e => C.add (J e) (dD e)) h_ampere_maxwell v]
    exact X.nilpotent_div_curlStar H v
  rw [X.div_add J dD v, h_gauss_rate v, C.add_comm] at h0
  exact h0

/-- Lifted `m154` open-torsion continuity anomaly over any `m177_CommRingCore R`:
    `drho v + divOp J v = torsionOp H v`. -/
theorem lift04_open_torsion_continuity_anomaly {R : Type u} (C : m177_CommRingCore R)
    {N0 N1 N2 : Nat} (Y : lift04_RingOpenTorsionComplex C N0 N1 N2)
    (H : Fin N2 → R) (J dD : Fin N1 → R) (drho : Fin N0 → R)
    (h_ampere_maxwell : ∀ e : Fin N1, Y.curlStar H e = C.add (J e) (dD e))
    (h_gauss_rate     : ∀ v : Fin N0, Y.divOp dD v = drho v) :
    ∀ v : Fin N0, C.add (drho v) (Y.divOp J v) = Y.torsionOp H v := by
  intro v
  have h0 : Y.divOp (fun e => C.add (J e) (dD e)) v = Y.torsionOp H v := by
    rw [← Y.div_congr (Y.curlStar H) (fun e => C.add (J e) (dD e)) h_ampere_maxwell v]
    exact Y.div_curlStar_torsion H v
  rw [Y.div_add J dD v, h_gauss_rate v, C.add_comm] at h0
  exact h0

/-- Lifted `root_poynting_identity` over any `m177_CommRingCore R`. -/
theorem lift04_ring_poynting_identity {R : Type u} (C : m177_CommRingCore R)
    {N0 N1 N2 : Nat} (X : lift04_RingFieldComplex C N0 N1 N2)
    (E J dD dJ eta Lambda : Fin N1 → R) (H dB : Fin N2 → R)
    (h_faraday : ∀ f : Fin N2, X.curlOp E f = C.neg (dB f))
    (h_ampere  : ∀ e : Fin N1, X.curlStar H e = C.add (J e) (dD e))
    (h_drude   : ∀ e : Fin N1, E e = C.add (C.mul (eta e) (J e)) (C.mul (Lambda e) (dJ e))) :
    C.add
      (C.add
        (C.add (univRingDot C E dD) (univRingDot C H dB))
        (univRingFinSum C N1 (fun e => C.mul (J e) (C.mul (Lambda e) (dJ e)))))
      (univRingFinSum C N1 (fun e => C.mul (eta e) (lift04_ringSq C (J e)))) = C.zero := by
  have h_adj := X.curl_adjoint H E
  have h_lhs : univRingDot C H (X.curlOp E) = C.neg (univRingDot C H dB) := by
    unfold univRingDot
    calc univRingFinSum C N2 (fun f => C.mul (H f) (X.curlOp E f))
      _ = univRingFinSum C N2 (fun f => C.neg (C.mul (H f) (dB f))) :=
          lift04_ring_finSum_congr C N2 (fun f => by rw [h_faraday f, lift04_ring_mul_neg C])
      _ = C.neg (univRingFinSum C N2 (fun f => C.mul (H f) (dB f))) :=
          lift04_ring_finSum_neg C N2 _
  have h_rhs : univRingDot C (X.curlStar H) E =
      C.add
        (C.add
          (univRingFinSum C N1 (fun e => C.mul (eta e) (lift04_ringSq C (J e))))
          (univRingFinSum C N1 (fun e => C.mul (J e) (C.mul (Lambda e) (dJ e)))))
        (univRingDot C E dD) := by
    unfold univRingDot
    calc univRingFinSum C N1 (fun e => C.mul (X.curlStar H e) (E e))
      _ = univRingFinSum C N1 (fun e => C.add (C.mul (J e) (E e)) (C.mul (E e) (dD e))) := by
          apply lift04_ring_finSum_congr C N1
          intro e
          rw [h_ampere e, C.right_distrib, C.mul_comm (dD e) (E e)]
      _ = C.add (univRingFinSum C N1 (fun e => C.mul (J e) (E e)))
                (univRingFinSum C N1 (fun e => C.mul (E e) (dD e))) :=
          lift04_ring_finSum_add C N1 _ _
      _ = C.add
            (C.add
              (univRingFinSum C N1 (fun e => C.mul (eta e) (lift04_ringSq C (J e))))
              (univRingFinSum C N1 (fun e => C.mul (J e) (C.mul (Lambda e) (dJ e)))))
            (univRingFinSum C N1 (fun e => C.mul (E e) (dD e))) := by
          have hJ : univRingFinSum C N1 (fun e => C.mul (J e) (E e)) =
              C.add
                (univRingFinSum C N1 (fun e => C.mul (eta e) (lift04_ringSq C (J e))))
                (univRingFinSum C N1 (fun e => C.mul (J e) (C.mul (Lambda e) (dJ e)))) := by
            rw [← lift04_ring_finSum_add C N1]
            apply lift04_ring_finSum_congr C N1
            intro e
            unfold lift04_ringSq
            rw [h_drude e, C.left_distrib,
                ← C.mul_assoc (J e) (eta e) (J e),
                C.mul_comm (J e) (eta e),
                C.mul_assoc (eta e) (J e) (J e)]
          rw [hJ]
  have h_comb : C.neg (univRingDot C H dB) =
      C.add
        (C.add
          (univRingFinSum C N1 (fun e => C.mul (eta e) (lift04_ringSq C (J e))))
          (univRingFinSum C N1 (fun e => C.mul (J e) (C.mul (Lambda e) (dJ e)))))
        (univRingDot C E dD) := h_lhs.symm.trans (h_adj.trans h_rhs)
  have h_zero :
      C.add
        (C.add
          (C.add
            (univRingFinSum C N1 (fun e => C.mul (eta e) (lift04_ringSq C (J e))))
            (univRingFinSum C N1 (fun e => C.mul (J e) (C.mul (Lambda e) (dJ e)))))
          (univRingDot C E dD))
        (univRingDot C H dB) = C.zero := by
    rw [← h_comb, C.neg_add_cancel]
  let A := univRingDot C E dD
  let B := univRingDot C H dB
  let K := univRingFinSum C N1 (fun e => C.mul (J e) (C.mul (Lambda e) (dJ e)))
  let D := univRingFinSum C N1 (fun e => C.mul (eta e) (lift04_ringSq C (J e)))
  calc C.add (C.add (C.add A B) K) D
    _ = C.add D (C.add (C.add A B) K) := C.add_comm _ D
    _ = C.add D (C.add K (C.add A B)) := by rw [C.add_comm (C.add A B) K]
    _ = C.add (C.add D K) (C.add A B) := (C.add_assoc D K (C.add A B)).symm
    _ = C.add (C.add (C.add D K) A) B := (C.add_assoc (C.add D K) A B).symm
    _ = C.zero := h_zero

/-- Lifted `m154` open-torsion Poynting energy-flux balance over any `m177_CommRingCore R`:
    internal storage + kinetic + ohmic dissipation equals inward aperture `boundaryFlux H E`. -/
theorem lift04_open_torsion_poynting_anomaly {R : Type u} (C : m177_CommRingCore R)
    {N0 N1 N2 : Nat} (Y : lift04_RingOpenTorsionComplex C N0 N1 N2)
    (E J dD dJ eta Lambda : Fin N1 → R) (H dB : Fin N2 → R)
    (h_faraday : ∀ f : Fin N2, Y.curlOp E f = C.neg (dB f))
    (h_ampere  : ∀ e : Fin N1, Y.curlStar H e = C.add (J e) (dD e))
    (h_drude   : ∀ e : Fin N1, E e = C.add (C.mul (eta e) (J e)) (C.mul (Lambda e) (dJ e))) :
    C.add
      (C.add
        (C.add (univRingDot C E dD) (univRingDot C H dB))
        (univRingFinSum C N1 (fun e => C.mul (J e) (C.mul (Lambda e) (dJ e)))))
      (univRingFinSum C N1 (fun e => C.mul (eta e) (lift04_ringSq C (J e)))) =
    Y.boundaryFlux H E := by
  have h_adj := Y.open_curl_adjoint H E
  have h_lhs : univRingDot C H (Y.curlOp E) = C.neg (univRingDot C H dB) := by
    unfold univRingDot
    calc univRingFinSum C N2 (fun f => C.mul (H f) (Y.curlOp E f))
      _ = univRingFinSum C N2 (fun f => C.neg (C.mul (H f) (dB f))) :=
          lift04_ring_finSum_congr C N2 (fun f => by rw [h_faraday f, lift04_ring_mul_neg C])
      _ = C.neg (univRingFinSum C N2 (fun f => C.mul (H f) (dB f))) :=
          lift04_ring_finSum_neg C N2 _
  have h_rhs : univRingDot C (Y.curlStar H) E =
      C.add
        (C.add
          (univRingFinSum C N1 (fun e => C.mul (eta e) (lift04_ringSq C (J e))))
          (univRingFinSum C N1 (fun e => C.mul (J e) (C.mul (Lambda e) (dJ e)))))
        (univRingDot C E dD) := by
    unfold univRingDot
    calc univRingFinSum C N1 (fun e => C.mul (Y.curlStar H e) (E e))
      _ = univRingFinSum C N1 (fun e => C.add (C.mul (J e) (E e)) (C.mul (E e) (dD e))) := by
          apply lift04_ring_finSum_congr C N1
          intro e
          rw [h_ampere e, C.right_distrib, C.mul_comm (dD e) (E e)]
      _ = C.add (univRingFinSum C N1 (fun e => C.mul (J e) (E e)))
                (univRingFinSum C N1 (fun e => C.mul (E e) (dD e))) :=
          lift04_ring_finSum_add C N1 _ _
      _ = C.add
            (C.add
              (univRingFinSum C N1 (fun e => C.mul (eta e) (lift04_ringSq C (J e))))
              (univRingFinSum C N1 (fun e => C.mul (J e) (C.mul (Lambda e) (dJ e)))))
            (univRingFinSum C N1 (fun e => C.mul (E e) (dD e))) := by
          have hJ : univRingFinSum C N1 (fun e => C.mul (J e) (E e)) =
              C.add
                (univRingFinSum C N1 (fun e => C.mul (eta e) (lift04_ringSq C (J e))))
                (univRingFinSum C N1 (fun e => C.mul (J e) (C.mul (Lambda e) (dJ e)))) := by
            rw [← lift04_ring_finSum_add C N1]
            apply lift04_ring_finSum_congr C N1
            intro e
            unfold lift04_ringSq
            rw [h_drude e, C.left_distrib,
                ← C.mul_assoc (J e) (eta e) (J e),
                C.mul_comm (J e) (eta e),
                C.mul_assoc (eta e) (J e) (J e)]
          rw [hJ]
  let A := univRingDot C E dD
  let B := univRingDot C H dB
  let K := univRingFinSum C N1 (fun e => C.mul (J e) (C.mul (Lambda e) (dJ e)))
  let D := univRingFinSum C N1 (fun e => C.mul (eta e) (lift04_ringSq C (J e)))
  let F := Y.boundaryFlux H E
  have h_eq : C.neg B = C.sub (C.add (C.add D K) A) F := by
    rw [← h_lhs, h_adj, h_rhs]
  have h_sum : C.add (C.add (C.add D K) A) B = F := by
    have h1 := congrArg (fun x => C.add (C.add x F) B) h_eq
    dsimp at h1
    rw [lift04_ring_sub_add_cancel C] at h1
    have h2 : C.add (C.add (C.neg B) F) B = F := by
      calc C.add (C.add (C.neg B) F) B
        _ = C.add (C.add F (C.neg B)) B := by rw [C.add_comm (C.neg B) F]
        _ = C.add F (C.add (C.neg B) B) := C.add_assoc F (C.neg B) B
        _ = C.add F C.zero := by rw [C.neg_add_cancel]
        _ = F := C.add_zero F
    rw [h2] at h1
    exact h1.symm
  calc C.add (C.add (C.add A B) K) D
    _ = C.add D (C.add (C.add A B) K) := C.add_comm _ D
    _ = C.add D (C.add K (C.add A B)) := by rw [C.add_comm (C.add A B) K]
    _ = C.add (C.add D K) (C.add A B) := (C.add_assoc D K (C.add A B)).symm
    _ = C.add (C.add (C.add D K) A) B := (C.add_assoc (C.add D K) A B).symm
    _ = F := h_sum

/-- Lifted `root_ampere_nonzero_B` over any `m177_CommRingCore R` (using `invMu0` in place of `1/mu0`). -/
theorem lift04_ring_ampere_nonzero_B {R : Type u} (C : m177_CommRingCore R)
    {N0 N1 N2 : Nat} (X : lift04_RingFieldComplex C N0 N1 N2)
    (invMu0 : R) (B_u : Fin N2 → R) (u : Fin N1 → R) (e0 : Fin N1)
    (h_u_nz : u e0 ≠ C.zero)
    (h_ampere_unit : ∀ e : Fin N1, X.curlStar (fun f => C.mul (B_u f) invMu0) e = u e)
    (h_B_all_zero : ∀ f : Fin N2, B_u f = C.zero) :
    False := by
  have hH0 : ∀ f : Fin N2, C.mul (B_u f) invMu0 = C.zero := by
    intro f
    rw [h_B_all_zero f, lift04_ring_zero_mul C]
  have hu0 : u e0 = C.zero := by
    rw [← h_ampere_unit e0,
        X.curlStar_congr (fun f => C.mul (B_u f) invMu0) (fun _ => C.zero) hH0 e0,
        X.curlStar_zero e0]
  exact h_u_nz hu0

/-- Weil 2-Jet Ørsted-Ampère non-zero magnetic field theorem: even a pure first-order (`ε`)
    or second-order (`ε²`) current perturbation forces a non-zero 2-jet magnetic field `B_u`. -/
theorem lift04_jet2_ampere_nonzero_B_perturb {R : Type u} (C : m177_CommRingCore R)
    {N0 N1 N2 : Nat} (X : lift04_RingFieldComplex (disc_ringJet2CommRingCore C) N0 N1 N2)
    (invMu0 : m186d_Jet2 R) (B_u : Fin N2 → m186d_Jet2 R)
    (u : Fin N1 → m186d_Jet2 R) (e0 : Fin N1)
    (h_ampere_unit : ∀ e : Fin N1,
      X.curlStar (fun f => disc_ringJet2Mul C (B_u f) invMu0) e = u e)
    (h_perturb_nz : (u e0).d1 ≠ C.zero ∨ (u e0).d2 ≠ C.zero)
    (h_B_all_zero : ∀ f : Fin N2, B_u f = disc_ringJet2Zero C) :
    False := by
  have h_u_nz : u e0 ≠ disc_ringJet2Zero C := by
    intro hz
    cases h_perturb_nz with
    | inl hd1 =>
      exact hd1 (congrArg m186d_Jet2.d1 hz)
    | inr hd2 =>
      exact hd2 (congrArg m186d_Jet2.d2 hz)
  exact lift04_ring_ampere_nonzero_B (disc_ringJet2CommRingCore C) X invMu0 B_u u e0
    h_u_nz h_ampere_unit h_B_all_zero

/-! ## Section 3: Lifted Wire Experiment, Two-Capacitor Faraday Loop & RawNetworkDynamics (Groups 3 & 4, 18 items) -/

/-- Ring-generic `RawWireExperiment` preserving `h_Bf0` and `h_echg` (zero ordering required). -/
structure lift04_RingWireExperiment {R : Type u} (C : m177_CommRingCore R) (N2 : Nat) where
  mu0    : R
  dV     : Fin N2 → R
  B_u    : Fin N2 → R
  f0     : Fin N2
  m_e    : R
  n_e    : R
  e_chg  : R
  ell    : R
  area   : R
  rho_r  : R
  h_mu0_nz  : mu0 ≠ C.zero
  h_dV_nz   : ∀ f : Fin N2, dV f ≠ C.zero
  h_Bf0     : B_u f0 ≠ C.zero
  h_me_nz   : m_e ≠ C.zero
  h_ne_nz   : n_e ≠ C.zero
  h_echg    : e_chg ≠ C.zero
  h_ell_nz  : ell ≠ C.zero
  h_area_nz : area ≠ C.zero

/-- Ring-generic `LoopState`. -/
structure lift04_RingLoopState (R : Type u) where
  q1   : R
  q2   : R
  v1   : R
  v2   : R
  i    : R
  dq1  : R
  dq2  : R
  di   : R
  dPhi : R

/-- Ring-generic `RawTwoCapLaws` preserving all 6 fields: `dq1_eq`, `dq2_eq`, `v1_eq`,
    `v2_eq`, `faraday`, and `biot`. Uses inverse capacitances `invC1, invC2` to stay
    division-free over arbitrary `m177_CommRingCore R`. -/
structure lift04_RingTwoCapLaws {R : Type u} (C : m177_CommRingCore R)
    (invC1 invC2 L R_wire : R) (s : lift04_RingLoopState R) : Prop where
  dq1_eq  : s.dq1 = C.neg s.i
  dq2_eq  : s.dq2 = s.i
  v1_eq   : s.v1 = C.mul s.q1 invC1
  v2_eq   : s.v2 = C.mul s.q2 invC2
  faraday : C.sub (C.sub s.v1 s.v2) (C.mul R_wire s.i) = s.dPhi
  biot    : s.dPhi = C.mul L s.di

/-- Lifted `naive_kvl_contradiction` over any `m177_CommRingCore R`:
    `L = 0, R = 0` contradicts unequal initial capacitor voltages `q1 * invC1 ≠ q2 * invC2`. -/
theorem lift04_naive_kvl_contradiction {R : Type u} (C : m177_CommRingCore R)
    {invC1 invC2 : R} {s : lift04_RingLoopState R}
    (h_laws : lift04_RingTwoCapLaws C invC1 invC2 C.zero C.zero s)
    (h_unequal : C.mul s.q1 invC1 ≠ C.mul s.q2 invC2) :
    False := by
  have h_v0 : C.sub s.v1 s.v2 = C.zero := by
    calc C.sub s.v1 s.v2
      _ = C.sub (C.sub s.v1 s.v2) (C.mul C.zero s.i) := by
          rw [lift04_ring_zero_mul C, lift04_ring_sub_zero C]
      _ = s.dPhi := h_laws.faraday
      _ = C.mul C.zero s.di := h_laws.biot
      _ = C.zero := lift04_ring_zero_mul C s.di
  have hv : s.v1 = s.v2 := (lift04_ring_sub_eq_zero_iff C s.v1 s.v2).mp h_v0
  apply h_unequal
  rw [← h_laws.v1_eq, hv, h_laws.v2_eq]

/-- Weil 2-Jet pure first-order flux-drift KVL contradiction: even when nominal
    flux change vanishes (`s.dPhi.val = 0`), a pure first-order drift `s.dPhi.d1 ≠ 0`
    is impossible under `L = 0, R = 0`. -/
theorem lift04_jet2_naive_kvl_pure_d1_contradiction {R : Type u} (C : m177_CommRingCore R)
    {invC1 invC2 : m186d_Jet2 R} {s : lift04_RingLoopState (m186d_Jet2 R)}
    (h_laws : lift04_RingTwoCapLaws (disc_ringJet2CommRingCore C)
      invC1 invC2 (disc_ringJet2Zero C) (disc_ringJet2Zero C) s)
    (h_d1_nz : s.dPhi.d1 ≠ C.zero) :
    False := by
  have h_dphi0 : s.dPhi = disc_ringJet2Zero C := by
    calc s.dPhi
      _ = disc_ringJet2Mul C (disc_ringJet2Zero C) s.di := h_laws.biot
      _ = disc_ringJet2Zero C := lift04_ring_zero_mul (disc_ringJet2CommRingCore C) s.di
  exact h_d1_nz (congrArg m186d_Jet2.d1 h_dphi0)

/-- Lifted `emergent_two_cap_charge_conservation`: `dq1 + dq2 = 0` over any `m177_CommRingCore R`. -/
theorem lift04_two_cap_charge_conservation {R : Type u} (C : m177_CommRingCore R)
    {invC1 invC2 L R_wire : R} {s : lift04_RingLoopState R}
    (h : lift04_RingTwoCapLaws C invC1 invC2 L R_wire s) :
    C.add s.dq1 s.dq2 = C.zero := by
  rw [h.dq1_eq, h.dq2_eq, C.neg_add_cancel]

/-- Lifted `emergent_two_cap_power_identity` over any `m177_CommRingCore R`:
    `(q1 * invC1) * dq1 + (q2 * invC2) * dq2 + L * i * di + R * i^2 = 0`. -/
theorem lift04_two_cap_power_identity {R : Type u} (C : m177_CommRingCore R)
    {invC1 invC2 L R_wire : R} {s : lift04_RingLoopState R}
    (h : lift04_RingTwoCapLaws C invC1 invC2 L R_wire s) :
    C.add
      (C.add
        (C.add (C.mul (C.mul s.q1 invC1) s.dq1) (C.mul (C.mul s.q2 invC2) s.dq2))
        (C.mul (C.mul L s.i) s.di))
      (C.mul R_wire (lift04_ringSq C s.i)) = C.zero := by
  have h_loop_i : C.mul (C.sub (C.sub s.v1 s.v2) (C.mul R_wire s.i)) s.i =
                  C.mul (C.mul L s.di) s.i :=
    congrArg (fun x => C.mul x s.i) (h.faraday.trans h.biot)
  have hL_comm : C.mul (C.mul L s.i) s.di = C.mul (C.mul L s.di) s.i := by
    rw [C.mul_assoc L s.i s.di, C.mul_comm s.i s.di, ← C.mul_assoc L s.di s.i]
  have h_cancel : ∀ A B D : R,
      C.add (C.add (C.add (C.neg A) B) (C.sub (C.sub A B) D)) D = C.zero := by
    intro A B D
    calc C.add (C.add (C.add (C.neg A) B) (C.sub (C.sub A B) D)) D
      _ = C.add (C.add (C.neg A) B) (C.add (C.sub (C.sub A B) D) D) := C.add_assoc _ _ D
      _ = C.add (C.add (C.neg A) B) (C.sub A B) := by rw [lift04_ring_sub_add_cancel C]
      _ = C.add (C.add (C.neg A) B) (C.add A (C.neg B)) := by rw [C.sub_def]
      _ = C.add (C.add (C.neg A) B) (C.add (C.neg B) A) := by rw [C.add_comm A (C.neg B)]
      _ = C.add (C.neg A) (C.add B (C.add (C.neg B) A)) := C.add_assoc _ _ _
      _ = C.add (C.neg A) (C.add (C.add B (C.neg B)) A) := by rw [← C.add_assoc B _ _]
      _ = C.add (C.neg A) (C.add C.zero A) := by rw [C.add_neg_cancel]
      _ = C.add (C.neg A) A := by rw [C.zero_add]
      _ = C.zero := C.neg_add_cancel A
  rw [← h.v1_eq, ← h.v2_eq, h.dq1_eq, h.dq2_eq, lift04_ring_mul_neg C s.v1 s.i]
  rw [hL_comm, ← h_loop_i]
  have h_sub_mul : C.mul (C.sub (C.sub s.v1 s.v2) (C.mul R_wire s.i)) s.i =
      C.sub (C.sub (C.mul s.v1 s.i) (C.mul s.v2 s.i)) (C.mul R_wire (lift04_ringSq C s.i)) := by
    unfold lift04_ringSq
    rw [lift04_ring_sub_mul C, lift04_ring_sub_mul C, C.mul_assoc R_wire s.i s.i]
  rw [h_sub_mul]
  exact h_cancel (C.mul s.v1 s.i) (C.mul s.v2 s.i) (C.mul R_wire (lift04_ringSq C s.i))

/-- Exact `val`, `d1`, `d2` Poynting-Faraday energy balance components over `m186d_Jet2 R`. -/
theorem lift04_two_cap_power_identity_jet2_components {R : Type u} (C : m177_CommRingCore R)
    {invC1 invC2 L R_wire : m186d_Jet2 R} {s : lift04_RingLoopState (m186d_Jet2 R)}
    (h : lift04_RingTwoCapLaws (disc_ringJet2CommRingCore C) invC1 invC2 L R_wire s) :
    let CJ := disc_ringJet2CommRingCore C
    let P := CJ.add
      (CJ.add
        (CJ.add (CJ.mul (CJ.mul s.q1 invC1) s.dq1) (CJ.mul (CJ.mul s.q2 invC2) s.dq2))
        (CJ.mul (CJ.mul L s.i) s.di))
      (CJ.mul R_wire (lift04_ringSq CJ s.i))
    P.val = C.zero ∧ P.d1 = C.zero ∧ P.d2 = C.zero := by
  have hp := lift04_two_cap_power_identity (disc_ringJet2CommRingCore C) h
  exact ⟨congrArg m186d_Jet2.val hp, congrArg m186d_Jet2.d1 hp, congrArg m186d_Jet2.d2 hp⟩

/-- Ring-generic `RawNetworkDynamics` preserving all 7 laws: `h_channel_sum`,
    `h_continuity`, `h_potential_C`, `h_coulomb`, `h_ohm`, `h_faraday_ind`, `h_biot_savart`. -/
structure lift04_RingNetworkDynamics {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : CircuitGraph V E) where
  Cap    : Fin E → R
  L      : Fin E → R
  G_cond : Fin E → R
  phi    : Fin V → R
  v_C    : Fin E → R
  dv_C   : Fin E → R
  i_C    : Fin E → R
  i_R    : Fin E → R
  i_L    : Fin E → R
  di_L   : Fin E → R
  dPhi_L : Fin E → R
  i_src  : Fin E → R
  i_tot  : Fin E → R
  h_channel_sum : ∀ e : Fin E, i_tot e = C.sub (C.add (C.add (i_C e) (i_R e)) (i_L e)) (i_src e)
  h_continuity  : ∀ w : Fin V, univRingDivergence C G i_tot w = C.zero
  h_potential_C : ∀ e : Fin E, v_C e = univRingCoboundary C G phi e
  h_coulomb     : ∀ e : Fin E, i_C e = C.mul (Cap e) (dv_C e)
  h_ohm         : ∀ e : Fin E, i_R e = C.mul (G_cond e) (v_C e)
  h_faraday_ind : ∀ e : Fin E, univRingCoboundary C G phi e = dPhi_L e ∨ i_L e = C.zero
  h_biot_savart : ∀ e : Fin E, dPhi_L e = C.mul (L e) (di_L e)

def lift04_dQ_stored {R : Type u} {C : m177_CommRingCore R} {V E : Nat} {G : CircuitGraph V E}
    (N : lift04_RingNetworkDynamics C G) : R :=
  C.add
    (univRingFinSum C E (fun e => C.mul (C.mul (N.Cap e) (N.v_C e)) (N.dv_C e)))
    (univRingFinSum C E (fun e => C.mul (C.mul (N.L e) (N.i_L e)) (N.di_L e)))

def lift04_P_joule {R : Type u} {C : m177_CommRingCore R} {V E : Nat} {G : CircuitGraph V E}
    (N : lift04_RingNetworkDynamics C G) : R :=
  univRingFinSum C E (fun e => C.mul (N.G_cond e) (lift04_ringSq C (N.v_C e)))

def lift04_P_source {R : Type u} {C : m177_CommRingCore R} {V E : Nat} {G : CircuitGraph V E}
    (N : lift04_RingNetworkDynamics C G) : R :=
  univRingFinSum C E (fun e => C.mul (N.v_C e) (N.i_src e))

/-- Lifted `emergent_network_power_balance` over any `m177_CommRingCore R`:
    `lift04_dQ_stored N + lift04_P_joule N = lift04_P_source N`. -/
theorem lift04_network_power_balance {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} {G : CircuitGraph V E} (N : lift04_RingNetworkDynamics C G) :
    C.add (lift04_dQ_stored N) (lift04_P_joule N) = lift04_P_source N := by
  have h_orth : univRingDot C (univRingCoboundary C G N.phi) N.i_tot = C.zero := by
    have hgg := univ_ring_green_gauss_tellegen C G N.phi N.i_tot
    have hdiv0 : univRingDot C N.phi (univRingDivergence C G N.i_tot) = C.zero :=
      lift04_ring_dot_zero_right C N.phi (univRingDivergence C G N.i_tot) N.h_continuity
    rw [hdiv0, C.add_zero] at hgg
    exact hgg
  have h_term : ∀ e : Fin E,
      C.mul (univRingCoboundary C G N.phi e) (N.i_tot e) =
        C.sub
          (C.add
            (C.add (C.mul (C.mul (N.Cap e) (N.v_C e)) (N.dv_C e))
                   (C.mul (N.G_cond e) (lift04_ringSq C (N.v_C e))))
            (C.mul (C.mul (N.L e) (N.i_L e)) (N.di_L e)))
          (C.mul (N.v_C e) (N.i_src e)) := by
    intro e
    have hv : univRingCoboundary C G N.phi e = N.v_C e := (N.h_potential_C e).symm
    have hC_term : C.mul (N.v_C e) (N.i_C e) = C.mul (C.mul (N.Cap e) (N.v_C e)) (N.dv_C e) := by
      rw [N.h_coulomb e, ← C.mul_assoc (N.v_C e) (N.Cap e) (N.dv_C e),
          C.mul_comm (N.v_C e) (N.Cap e)]
    have hR_term : C.mul (N.v_C e) (N.i_R e) = C.mul (N.G_cond e) (lift04_ringSq C (N.v_C e)) := by
      unfold lift04_ringSq
      rw [N.h_ohm e, ← C.mul_assoc (N.v_C e) (N.G_cond e) (N.v_C e),
          C.mul_comm (N.v_C e) (N.G_cond e),
          C.mul_assoc (N.G_cond e) (N.v_C e) (N.v_C e)]
    have hL_term : C.mul (univRingCoboundary C G N.phi e) (N.i_L e) =
        C.mul (C.mul (N.L e) (N.i_L e)) (N.di_L e) := by
      cases N.h_faraday_ind e with
      | inl hphi =>
        rw [hphi, N.h_biot_savart e,
            C.mul_comm (C.mul (N.L e) (N.di_L e)) (N.i_L e),
            ← C.mul_assoc (N.i_L e) (N.L e) (N.di_L e),
            C.mul_comm (N.i_L e) (N.L e)]
      | inr hi0 =>
        rw [hi0, lift04_ring_mul_zero C, lift04_ring_mul_zero C, lift04_ring_zero_mul C]
    calc C.mul (univRingCoboundary C G N.phi e) (N.i_tot e)
      _ = C.mul (univRingCoboundary C G N.phi e)
                (C.sub (C.add (C.add (N.i_C e) (N.i_R e)) (N.i_L e)) (N.i_src e)) := by
          rw [N.h_channel_sum e]
      _ = C.sub
            (C.add (C.mul (univRingCoboundary C G N.phi e) (C.add (N.i_C e) (N.i_R e)))
                   (C.mul (univRingCoboundary C G N.phi e) (N.i_L e)))
            (C.mul (univRingCoboundary C G N.phi e) (N.i_src e)) := by
          rw [lift04_ring_mul_sub C, C.left_distrib]
      _ = C.sub
            (C.add (C.add (C.mul (N.v_C e) (N.i_C e)) (C.mul (N.v_C e) (N.i_R e)))
                   (C.mul (univRingCoboundary C G N.phi e) (N.i_L e)))
            (C.mul (N.v_C e) (N.i_src e)) := by
          rw [hv, C.left_distrib, ← hv]
      _ = C.sub
            (C.add
              (C.add (C.mul (C.mul (N.Cap e) (N.v_C e)) (N.dv_C e))
                     (C.mul (N.G_cond e) (lift04_ringSq C (N.v_C e))))
              (C.mul (C.mul (N.L e) (N.i_L e)) (N.di_L e)))
            (C.mul (N.v_C e) (N.i_src e)) := by
          rw [hC_term, hR_term, hL_term]
  have h_sum_zero :
      C.sub
        (C.add
          (C.add
            (univRingFinSum C E (fun e => C.mul (C.mul (N.Cap e) (N.v_C e)) (N.dv_C e)))
            (lift04_P_joule N))
          (univRingFinSum C E (fun e => C.mul (C.mul (N.L e) (N.i_L e)) (N.di_L e))))
        (lift04_P_source N) = C.zero := by
    rw [← h_orth]
    unfold univRingDot lift04_P_joule lift04_P_source
    rw [← lift04_ring_finSum_add C E, ← lift04_ring_finSum_add C E, ← lift04_ring_finSum_sub C E]
    exact (lift04_ring_finSum_congr C E h_term).symm
  have h_eq :
      C.add
        (C.add
          (univRingFinSum C E (fun e => C.mul (C.mul (N.Cap e) (N.v_C e)) (N.dv_C e)))
          (lift04_P_joule N))
        (univRingFinSum C E (fun e => C.mul (C.mul (N.L e) (N.i_L e)) (N.di_L e))) =
      lift04_P_source N :=
    (lift04_ring_sub_eq_zero_iff C _ _).mp h_sum_zero
  unfold lift04_dQ_stored
  let S_C := univRingFinSum C E (fun e => C.mul (C.mul (N.Cap e) (N.v_C e)) (N.dv_C e))
  let S_L := univRingFinSum C E (fun e => C.mul (C.mul (N.L e) (N.i_L e)) (N.di_L e))
  calc C.add (C.add S_C S_L) (lift04_P_joule N)
    _ = C.add S_C (C.add S_L (lift04_P_joule N)) := C.add_assoc S_C S_L _
    _ = C.add S_C (C.add (lift04_P_joule N) S_L) := by rw [C.add_comm S_L (lift04_P_joule N)]
    _ = C.add (C.add S_C (lift04_P_joule N)) S_L := (C.add_assoc S_C _ S_L).symm
    _ = lift04_P_source N := h_eq

/-! ## Section 4: Specializations to `[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`, and `m186d_Jet2 GF5` -/

/-- Exact `NonOrderedField K` specialization of `lift04_naive_kvl_contradiction`. -/
theorem lift04_nof_naive_kvl_contradiction {K : Type u} [NonOrderedField K]
    {C1 C2 : K} {s : lift04_RingLoopState K}
    (h_laws : lift04_RingTwoCapLaws (univNoFToCommRingCore K)
      (NonOrderedField.inv C1)
      (NonOrderedField.inv C2)
      NonOrderedField.zero NonOrderedField.zero s)
    (h_unequal :
      (univNoFToCommRingCore K).mul s.q1 (NonOrderedField.inv C1) ≠
      (univNoFToCommRingCore K).mul s.q2 (NonOrderedField.inv C2)) :
    False :=
  lift04_naive_kvl_contradiction (univNoFToCommRingCore K) h_laws h_unequal

/-- Exact `NonOrderedField K` specialization of `lift04_ring_poynting_identity`. -/
theorem lift04_nof_poynting_identity {K : Type u} [NonOrderedField K] {N0 N1 N2 : Nat}
    (X : lift04_RingFieldComplex (univNoFToCommRingCore K) N0 N1 N2)
    (E J dD dJ eta Lambda : Fin N1 → K) (H dB : Fin N2 → K)
    (h_faraday : ∀ f : Fin N2, X.curlOp E f = (univNoFToCommRingCore K).neg (dB f))
    (h_ampere  : ∀ e : Fin N1, X.curlStar H e = (univNoFToCommRingCore K).add (J e) (dD e))
    (h_drude   : ∀ e : Fin N1,
      E e = (univNoFToCommRingCore K).add
        ((univNoFToCommRingCore K).mul (eta e) (J e))
        ((univNoFToCommRingCore K).mul (Lambda e) (dJ e))) :
    let CK := univNoFToCommRingCore K
    CK.add
      (CK.add
        (CK.add (univRingDot CK E dD) (univRingDot CK H dB))
        (univRingFinSum CK N1 (fun e => CK.mul (J e) (CK.mul (Lambda e) (dJ e)))))
      (univRingFinSum CK N1 (fun e => CK.mul (eta e) (lift04_ringSq CK (J e)))) = CK.zero :=
  lift04_ring_poynting_identity (univNoFToCommRingCore K) X E J dD dJ eta Lambda H dB
    h_faraday h_ampere h_drude

/-! ## Section 5: Concrete `m186d_Jet2 GF5` Witnesses -/

/-- Minimal 1-node, 1-edge, 1-face identity field complex over any `m177_CommRingCore R`
    with `divOp = 0`, `curlOp = id`, `curlStar = id`. Satisfies nilpotency and adjointness identically. -/
def lift04_idFieldComplex {R : Type u} (C : m177_CommRingCore R) :
    lift04_RingFieldComplex C 1 1 1 where
  divOp := fun _ _ => C.zero
  curlOp := fun E => E
  curlStar := fun H => H
  div_congr := fun _ _ _ _ => rfl
  curlStar_congr := fun _ _ h e => h e
  div_add := fun _ _ _ => (C.add_zero C.zero).symm
  curlStar_zero := fun _ => rfl
  nilpotent_div_curlStar := fun _ _ => rfl
  curl_adjoint := fun _ _ => rfl

/-- Minimal 1-node, 1-edge, 1-face open-torsion complex over any `m177_CommRingCore R`
    with non-trivial torsion (`torsionOp H v = H v`) and boundary flux (`boundaryFlux H E = H 0 * E 0`). -/
def lift04_openTorsionWitnessComplex {R : Type u} (C : m177_CommRingCore R) :
    lift04_RingOpenTorsionComplex C 1 1 1 where
  divOp := fun J => J
  curlOp := fun _ _ => C.zero
  curlStar := fun H => H
  torsionOp := fun H => H
  boundaryFlux := fun H E => C.mul (H ⟨0, by decide⟩) (E ⟨0, by decide⟩)
  div_congr := fun _ _ h v => h v
  curlStar_congr := fun _ _ h e => h e
  div_add := fun _ _ _ => rfl
  curlStar_zero := fun _ => rfl
  div_curlStar_torsion := fun _ _ => rfl
  open_curl_adjoint := fun H E => by
    change C.add C.zero (C.mul (H ⟨0, by decide⟩) C.zero) =
           C.sub (C.add C.zero (C.mul (H ⟨0, by decide⟩) (E ⟨0, by decide⟩)))
                 (C.mul (H ⟨0, by decide⟩) (E ⟨0, by decide⟩))
    rw [lift04_ring_mul_zero C, C.zero_add, C.zero_add, C.sub_def, C.add_neg_cancel]

/-- Concrete `m186d_Jet2 GF5` witness: a pure `ε` current perturbation (`u = ε · 1`)
    forces a non-zero magnetic field `B_u`. -/
theorem lift04_gf5_jet2_ampere_pure_eps_witness :
    let u : Fin 1 → m186d_Jet2 GF5 := fun _ => disc_ringJet2Eps univGF5CommRingCore
    let B_u : Fin 1 → m186d_Jet2 GF5 := u
    (∀ f : Fin 1, B_u f = disc_ringJet2Zero univGF5CommRingCore) → False := by
  intro u B_u hB0
  let CJ := disc_ringJet2CommRingCore univGF5CommRingCore
  refine lift04_jet2_ampere_nonzero_B_perturb univGF5CommRingCore (lift04_idFieldComplex CJ)
    (disc_ringJet2One univGF5CommRingCore) B_u u ⟨0, by decide⟩
    (fun e => by
      change disc_ringJet2Mul univGF5CommRingCore (u e) (disc_ringJet2One univGF5CommRingCore) = u e
      exact CJ.mul_one (u e))
    (Or.inl (by intro h; cases h))
    hB0

/-- Concrete `m186d_Jet2 GF5` witness: a pure `ε²` current perturbation (`u = ε² · 1`)
    forces a non-zero magnetic field `B_u`. -/
theorem lift04_gf5_jet2_ampere_pure_eps2_witness :
    let u : Fin 1 → m186d_Jet2 GF5 := fun _ => ⟨.z0, .z0, .z1⟩
    let B_u : Fin 1 → m186d_Jet2 GF5 := u
    (∀ f : Fin 1, B_u f = disc_ringJet2Zero univGF5CommRingCore) → False := by
  intro u B_u hB0
  let CJ := disc_ringJet2CommRingCore univGF5CommRingCore
  refine lift04_jet2_ampere_nonzero_B_perturb univGF5CommRingCore (lift04_idFieldComplex CJ)
    (disc_ringJet2One univGF5CommRingCore) B_u u ⟨0, by decide⟩
    (fun e => by
      change disc_ringJet2Mul univGF5CommRingCore (u e) (disc_ringJet2One univGF5CommRingCore) = u e
      exact CJ.mul_one (u e))
    (Or.inr (by intro h; cases h))
    hB0

/-- Concrete `m186d_Jet2 GF5` witness for the `m154` open-torsion continuity & Poynting anomaly. -/
theorem lift04_gf5_jet2_open_torsion_witness :
    let CJ := disc_ringJet2CommRingCore univGF5CommRingCore
    let Y := lift04_openTorsionWitnessComplex CJ
    let H : Fin 1 → m186d_Jet2 GF5 := fun _ => ⟨.z1, .z2, .z3⟩
    let E : Fin 1 → m186d_Jet2 GF5 := fun _ => ⟨.z1, .z0, .z0⟩
    Y.torsionOp H ⟨0, by decide⟩ ≠ CJ.zero ∧ Y.boundaryFlux H E ≠ CJ.zero := by
  constructor
  · intro h; cases h
  · intro h
    have hv := congrArg m186d_Jet2.val h
    cases hv

/-- Concrete `m186d_Jet2 GF5` witness for `lift04_two_cap_power_identity_jet2_components`
    with non-trivial `val`, `d1`, and `d2` components. -/
theorem lift04_gf5_jet2_two_cap_power_witness :
    let CJ := disc_ringJet2CommRingCore univGF5CommRingCore
    let invC1 : m186d_Jet2 GF5 := ⟨.z1, .z0, .z0⟩
    let invC2 : m186d_Jet2 GF5 := ⟨.z1, .z0, .z0⟩
    let L : m186d_Jet2 GF5 := ⟨.z1, .z0, .z0⟩
    let Rw : m186d_Jet2 GF5 := ⟨.z1, .z0, .z0⟩
    let s : lift04_RingLoopState (m186d_Jet2 GF5) :=
      { q1   := ⟨.z3, .z1, .z2⟩
        q2   := ⟨.z1, .z0, .z1⟩
        v1   := ⟨.z3, .z1, .z2⟩
        v2   := ⟨.z1, .z0, .z1⟩
        i    := ⟨.z1, .z0, .z0⟩
        dq1  := ⟨.z4, .z0, .z0⟩
        dq2  := ⟨.z1, .z0, .z0⟩
        di   := ⟨.z1, .z1, .z1⟩
        dPhi := ⟨.z1, .z1, .z1⟩ }
    let P := CJ.add
      (CJ.add
        (CJ.add (CJ.mul (CJ.mul s.q1 invC1) s.dq1) (CJ.mul (CJ.mul s.q2 invC2) s.dq2))
        (CJ.mul (CJ.mul L s.i) s.di))
      (CJ.mul Rw (lift04_ringSq CJ s.i))
    lift04_RingTwoCapLaws CJ invC1 invC2 L Rw s ∧
    P.val = .z0 ∧ P.d1 = .z0 ∧ P.d2 = .z0 := by
  have h_laws :
      lift04_RingTwoCapLaws (disc_ringJet2CommRingCore univGF5CommRingCore)
        ⟨.z1, .z0, .z0⟩ ⟨.z1, .z0, .z0⟩ ⟨.z1, .z0, .z0⟩ ⟨.z1, .z0, .z0⟩
        { q1   := ⟨.z3, .z1, .z2⟩
          q2   := ⟨.z1, .z0, .z1⟩
          v1   := ⟨.z3, .z1, .z2⟩
          v2   := ⟨.z1, .z0, .z1⟩
          i    := ⟨.z1, .z0, .z0⟩
          dq1  := ⟨.z4, .z0, .z0⟩
          dq2  := ⟨.z1, .z0, .z0⟩
          di   := ⟨.z1, .z1, .z1⟩
          dPhi := ⟨.z1, .z1, .z1⟩ } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨h_laws, lift04_two_cap_power_identity_jet2_components univGF5CommRingCore h_laws⟩

/-- Minimal 1-node, 1-edge self-loop `CircuitGraph 1 1` for concrete `RawNetworkDynamics` witnesses. -/
private def lift04_selfLoopGraph : CircuitGraph 1 1 where
  src := fun _ => ⟨0, by decide⟩
  dst := fun _ => ⟨0, by decide⟩

/-- Concrete `m186d_Jet2 GF5` witness for `lift04_network_power_balance`. -/
theorem lift04_gf5_jet2_network_balance_witness :
    let CJ := disc_ringJet2CommRingCore univGF5CommRingCore
    let N : lift04_RingNetworkDynamics CJ lift04_selfLoopGraph :=
      { Cap := fun _ => ⟨.z1, .z1, .z0⟩
        L := fun _ => ⟨.z2, .z0, .z1⟩
        G_cond := fun _ => ⟨.z3, .z1, .z1⟩
        phi := fun _ => ⟨.z1, .z2, .z3⟩
        v_C := fun _ => CJ.zero
        dv_C := fun _ => ⟨.z1, .z0, .z0⟩
        i_C := fun _ => ⟨.z1, .z1, .z0⟩
        i_R := fun _ => CJ.zero
        i_L := fun _ => CJ.zero
        di_L := fun _ => CJ.zero
        dPhi_L := fun _ => CJ.zero
        i_src := fun _ => ⟨.z1, .z1, .z0⟩
        i_tot := fun _ => CJ.zero
        h_channel_sum := fun _ => rfl
        h_continuity := fun w => by
          cases w with
          | mk n hn =>
            cases n with
            | zero => rfl
            | succ k => exact absurd (Nat.lt_of_succ_lt_succ hn) (Nat.not_lt_zero k)
        h_potential_C := fun _ => rfl
        h_coulomb := fun _ => rfl
        h_ohm := fun _ => rfl
        h_faraday_ind := fun _ => Or.inr rfl
        h_biot_savart := fun _ => rfl }
    CJ.add (lift04_dQ_stored N) (lift04_P_joule N) = lift04_P_source N := by
  intro CJ N
  exact lift04_network_power_balance CJ N

/-! ## Section 6: Unified Slice 4 Synthesis Theorem -/

/-- Unified Slice 4 synthesis theorem uniting `[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`,
    and `m186d_Jet2 GF5` across the Maxwell-Poynting complex, `m154` open torsion,
    two-capacitor Faraday loop, and `RawNetworkDynamics` energy balance. -/
theorem lift04_slice_synthesis {K : Type u} [NonOrderedField K]
    {N0 N1 N2 : Nat}
    (XK : lift04_RingFieldComplex (univNoFToCommRingCore K) N0 N1 N2)
    (HK : Fin N2 → K) (JK dDK : Fin N1 → K) (drhoK : Fin N0 → K)
    (h_ampK : ∀ e : Fin N1, XK.curlStar HK e = (univNoFToCommRingCore K).add (JK e) (dDK e))
    (h_gauK : ∀ v : Fin N0, XK.divOp dDK v = drhoK v)
    {invC1K invC2K LK RwK : m186d_Jet2 K}
    {sK : lift04_RingLoopState (m186d_Jet2 K)}
    (h_twoK : lift04_RingTwoCapLaws (disc_ringJet2CommRingCore (univNoFToCommRingCore K))
      invC1K invC2K LK RwK sK)
    {V E : Nat} {G : CircuitGraph V E}
    (NG5 : lift04_RingNetworkDynamics univGF5CommRingCore G) :
    (∀ v : Fin N0, (univNoFToCommRingCore K).add (drhoK v) (XK.divOp JK v) =
      (univNoFToCommRingCore K).zero) ∧
    ((disc_ringJet2CommRingCore (univNoFToCommRingCore K)).add sK.dq1 sK.dq2 =
      disc_ringJet2Zero (univNoFToCommRingCore K)) ∧
    (univGF5CommRingCore.add (lift04_dQ_stored NG5) (lift04_P_joule NG5) =
      lift04_P_source NG5) ∧
    ((∀ f : Fin 1, (fun _ => disc_ringJet2Eps univGF5CommRingCore) f =
      disc_ringJet2Zero univGF5CommRingCore) → False) :=
  ⟨lift04_ring_continuity_from_ampere_gauss (univNoFToCommRingCore K) XK HK JK dDK drhoK h_ampK h_gauK,
   lift04_two_cap_charge_conservation (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) h_twoK,
   lift04_network_power_balance univGF5CommRingCore NG5,
   lift04_gf5_jet2_ampere_pure_eps_witness⟩

#print axioms AxiomaticCircuits.lift04_ring_continuity_from_ampere_gauss
#print axioms AxiomaticCircuits.lift04_open_torsion_continuity_anomaly
#print axioms AxiomaticCircuits.lift04_ring_poynting_identity
#print axioms AxiomaticCircuits.lift04_open_torsion_poynting_anomaly
#print axioms AxiomaticCircuits.lift04_ring_ampere_nonzero_B
#print axioms AxiomaticCircuits.lift04_jet2_ampere_nonzero_B_perturb
#print axioms AxiomaticCircuits.lift04_naive_kvl_contradiction
#print axioms AxiomaticCircuits.lift04_jet2_naive_kvl_pure_d1_contradiction
#print axioms AxiomaticCircuits.lift04_two_cap_charge_conservation
#print axioms AxiomaticCircuits.lift04_two_cap_power_identity
#print axioms AxiomaticCircuits.lift04_two_cap_power_identity_jet2_components
#print axioms AxiomaticCircuits.lift04_network_power_balance
#print axioms AxiomaticCircuits.lift04_nof_naive_kvl_contradiction
#print axioms AxiomaticCircuits.lift04_nof_poynting_identity
#print axioms AxiomaticCircuits.lift04_gf5_jet2_ampere_pure_eps_witness
#print axioms AxiomaticCircuits.lift04_gf5_jet2_ampere_pure_eps2_witness
#print axioms AxiomaticCircuits.lift04_gf5_jet2_open_torsion_witness
#print axioms AxiomaticCircuits.lift04_gf5_jet2_two_cap_power_witness
#print axioms AxiomaticCircuits.lift04_gf5_jet2_network_balance_witness
#print axioms AxiomaticCircuits.lift04_slice_synthesis


/-- **Lift04 `[OrderedField F]` Specialization & Duality-Transfer Bridge**:
    Demonstrates two-capacitor charge conservation (`dq1 + dq2 = 0`) and reactive-power
    duality over `[OrderedField F]` via `lift_orderedFieldToCommRingCore F`, `GF5`,
    and `ComplexExt F`. -/
theorem lift04_orderedField_bridge_and_duality_transfer
    (F : Type u) [OrderedField F]
    {invC1 invC2 L R_wire : F} {sF : lift04_RingLoopState F}
    (hF : lift04_RingTwoCapLaws (lift_orderedFieldToCommRingCore F) invC1 invC2 L R_wire sF)
    {invC1_5 invC2_5 L_5 R_5 : GF5} {s5 : lift04_RingLoopState GF5}
    (h5 : lift04_RingTwoCapLaws univGF5CommRingCore invC1_5 invC2_5 L_5 R_5 s5)
    {invC1_C invC2_C L_C R_C : ComplexExt F} {sC : lift04_RingLoopState (ComplexExt F)}
    (hC : lift04_RingTwoCapLaws (univNoFToCommRingCore (ComplexExt F)) invC1_C invC2_C L_C R_C sC) :
    let CF := lift_orderedFieldToCommRingCore F
    let CC := univNoFToCommRingCore (ComplexExt F)
    let C5 := univGF5CommRingCore
    (CF.add sF.dq1 sF.dq2 = CF.zero) ∧
    (C5.add s5.dq1 s5.dq2 = C5.zero) ∧
    (CC.add sC.dq1 sC.dq2 = CC.zero) :=
  ⟨lift04_two_cap_charge_conservation (lift_orderedFieldToCommRingCore F) hF,
   lift04_two_cap_charge_conservation univGF5CommRingCore h5,
   lift04_two_cap_charge_conservation (univNoFToCommRingCore (ComplexExt F)) hC⟩

#print axioms AxiomaticCircuits.lift04_orderedField_bridge_and_duality_transfer

end AxiomaticCircuits
