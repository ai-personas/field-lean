import FieldLean.Core
import FieldLean.Categorical

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
FIELDLEAN.ALGEBRASTD:
Shared Zero-Axiom Algebraic Standard Library & Certified Multivariate Polynomial
Ring Normalizer (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`).

Library Design:
  - Canonical zero-axiom ring helper definitions are exported in `AlgebraStd.Ring`.
  - All constructive multivariate polynomial normalizer theorems (`PolyExpr`,
    `NormPoly`, `evalPolyExpr_eq_evalNormPoly`, `poly_eq_of_norm_eq`, and the
    5 classic multi-variable identities over ANY `m177_CommRingCore R`) are
    zero-axiom public `theorem`s proved strictly via structural recursion and `rw`
    (zero `simp`, zero `omega`, zero `by_cases`, zero `propext`).
================================================================================
-/

namespace AlgebraStd

/-! ### 1. Constructive Signed Integers (`SInt`) for Ring Coefficients -/

inductive SInt : Type
  | zero : SInt
  | pos : Nat → SInt   -- represents `(n + 1)`
  | neg : Nat → SInt   -- represents `-(n + 1)`

namespace SInt

def ofNat : Nat → SInt
  | 0 => .zero
  | n + 1 => .pos n

def negS : SInt → SInt
  | .zero => .zero
  | .pos n => .neg n
  | .neg n => .pos n

def subNat : Nat → Nat → SInt
  | 0, 0 => .zero
  | a + 1, 0 => .pos a
  | 0, b + 1 => .neg b
  | a + 1, b + 1 => subNat a b

def add : SInt → SInt → SInt
  | .zero, y => y
  | x, .zero => x
  | .pos a, .pos b => .pos (a + b + 1)
  | .neg a, .neg b => .neg (a + b + 1)
  | .pos a, .neg b => subNat a b
  | .neg a, .pos b => subNat b a

def sub (x y : SInt) : SInt := add x (negS y)

def mul : SInt → SInt → SInt
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pos a, .pos b => .pos (a * b + a + b)
  | .neg a, .neg b => .pos (a * b + a + b)
  | .pos a, .neg b => .neg (a * b + a + b)
  | .neg a, .pos b => .neg (a * b + a + b)

def evalNat {R : Type u} (cr : m177_CommRingCore R) : Nat → R
  | 0 => cr.zero
  | n + 1 => cr.add (evalNat cr n) cr.one

def eval {R : Type u} (cr : m177_CommRingCore R) : SInt → R
  | .zero => cr.zero
  | .pos n => evalNat cr (n + 1)
  | .neg n => cr.neg (evalNat cr (n + 1))

private theorem cr_add_left_cancel {R : Type u} (cr : m177_CommRingCore R)
    {a b c : R} (h : cr.add a b = cr.add a c) : b = c := by
  calc
    b = cr.add cr.zero b := (cr.zero_add b).symm
    _ = cr.add (cr.add (cr.neg a) a) b := by rw [cr.neg_add_cancel a]
    _ = cr.add (cr.neg a) (cr.add a b) := cr.add_assoc (cr.neg a) a b
    _ = cr.add (cr.neg a) (cr.add a c) := by rw [h]
    _ = cr.add (cr.add (cr.neg a) a) c := (cr.add_assoc (cr.neg a) a c).symm
    _ = cr.add cr.zero c := by rw [cr.neg_add_cancel a]
    _ = c := cr.zero_add c

private theorem cr_neg_unique {R : Type u} (cr : m177_CommRingCore R)
    {a b : R} (h : cr.add a b = cr.zero) : b = cr.neg a :=
  cr_add_left_cancel cr (h.trans (cr.add_neg_cancel a).symm)

private theorem cr_neg_zero {R : Type u} (cr : m177_CommRingCore R) :
    cr.neg cr.zero = cr.zero :=
  (cr_neg_unique cr (cr.zero_add cr.zero)).symm

private theorem cr_neg_neg {R : Type u} (cr : m177_CommRingCore R) (a : R) :
    cr.neg (cr.neg a) = a :=
  (cr_neg_unique cr (cr.neg_add_cancel a)).symm

private theorem cr_mul_zero {R : Type u} (cr : m177_CommRingCore R) (a : R) :
    cr.mul a cr.zero = cr.zero := by
  apply cr_add_left_cancel cr (a := cr.mul a cr.zero)
  calc
    cr.add (cr.mul a cr.zero) (cr.mul a cr.zero) = cr.mul a (cr.add cr.zero cr.zero) :=
        (cr.left_distrib a cr.zero cr.zero).symm
    _ = cr.mul a cr.zero := by rw [cr.add_zero]
    _ = cr.add (cr.mul a cr.zero) cr.zero := (cr.add_zero _).symm

private theorem cr_zero_mul {R : Type u} (cr : m177_CommRingCore R) (a : R) :
    cr.mul cr.zero a = cr.zero := by
  rw [cr.mul_comm, cr_mul_zero]

private theorem cr_mul_neg {R : Type u} (cr : m177_CommRingCore R) (a b : R) :
    cr.mul a (cr.neg b) = cr.neg (cr.mul a b) := by
  apply cr_neg_unique cr
  rw [← cr.left_distrib, cr.add_neg_cancel, cr_mul_zero]

private theorem cr_neg_mul {R : Type u} (cr : m177_CommRingCore R) (a b : R) :
    cr.mul (cr.neg a) b = cr.neg (cr.mul a b) := by
  rw [cr.mul_comm, cr_mul_neg, cr.mul_comm]

private theorem cr_neg_mul_neg {R : Type u} (cr : m177_CommRingCore R) (a b : R) :
    cr.mul (cr.neg a) (cr.neg b) = cr.mul a b := by
  rw [cr_neg_mul, cr_mul_neg, cr_neg_neg]

private theorem cr_neg_add {R : Type u} (cr : m177_CommRingCore R) (a b : R) :
    cr.neg (cr.add a b) = cr.add (cr.neg a) (cr.neg b) := by
  apply (cr_neg_unique cr ?_).symm
  calc
    cr.add (cr.add a b) (cr.add (cr.neg a) (cr.neg b))
        = cr.add a (cr.add b (cr.add (cr.neg a) (cr.neg b))) := cr.add_assoc _ _ _
    _ = cr.add a (cr.add (cr.add b (cr.neg a)) (cr.neg b)) := by rw [← cr.add_assoc b]
    _ = cr.add a (cr.add (cr.add (cr.neg a) b) (cr.neg b)) := by rw [cr.add_comm b (cr.neg a)]
    _ = cr.add a (cr.add (cr.neg a) (cr.add b (cr.neg b))) := by rw [cr.add_assoc (cr.neg a)]
    _ = cr.add a (cr.add (cr.neg a) cr.zero) := by rw [cr.add_neg_cancel]
    _ = cr.add a (cr.neg a) := by rw [cr.add_zero]
    _ = cr.zero := cr.add_neg_cancel a

private theorem cr_add_left_comm {R : Type u} (cr : m177_CommRingCore R) (a b c : R) :
    cr.add a (cr.add b c) = cr.add b (cr.add a c) := by
  rw [← cr.add_assoc, cr.add_comm a b, cr.add_assoc]

private theorem cr_mul_left_comm {R : Type u} (cr : m177_CommRingCore R) (a b c : R) :
    cr.mul a (cr.mul b c) = cr.mul b (cr.mul a c) := by
  rw [← cr.mul_assoc, cr.mul_comm a b, cr.mul_assoc]

private theorem evalNat_add {R : Type u} (cr : m177_CommRingCore R) (a b : Nat) :
    evalNat cr (a + b) = cr.add (evalNat cr a) (evalNat cr b) := by
  induction b with
  | zero => exact (cr.add_zero (evalNat cr a)).symm
  | succ k ih =>
    change cr.add (evalNat cr (a + k)) cr.one = cr.add (evalNat cr a) (cr.add (evalNat cr k) cr.one)
    rw [ih, cr.add_assoc]

private theorem evalNat_mul {R : Type u} (cr : m177_CommRingCore R) (a b : Nat) :
    evalNat cr (a * b) = cr.mul (evalNat cr a) (evalNat cr b) := by
  induction b with
  | zero => exact (cr_mul_zero cr (evalNat cr a)).symm
  | succ k ih =>
    change evalNat cr (a * k + a) = cr.mul (evalNat cr a) (cr.add (evalNat cr k) cr.one)
    rw [evalNat_add, ih, cr.left_distrib, cr.mul_one]

private theorem eval_subNat {R : Type u} (cr : m177_CommRingCore R) :
    ∀ (a b : Nat), eval cr (subNat a b) = cr.add (evalNat cr (a + 1)) (cr.neg (evalNat cr (b + 1)))
  | 0, 0 => (cr.add_neg_cancel (evalNat cr 1)).symm
  | a + 1, 0 => by
    change evalNat cr (a + 1) =
      cr.add (cr.add (evalNat cr (a + 1)) cr.one) (cr.neg (cr.add cr.zero cr.one))
    rw [cr.zero_add, cr.add_assoc, cr.add_neg_cancel, cr.add_zero]
  | 0, b + 1 => by
    change cr.neg (evalNat cr (b + 1)) =
      cr.add (cr.add cr.zero cr.one) (cr.neg (cr.add (evalNat cr (b + 1)) cr.one))
    rw [cr.zero_add, cr_neg_add, cr.add_comm (cr.neg (evalNat cr (b + 1))) (cr.neg cr.one),
        ← cr.add_assoc, cr.add_neg_cancel, cr.zero_add]
  | a + 1, b + 1 => by
    change eval cr (subNat a b) =
      cr.add (cr.add (evalNat cr (a + 1)) cr.one) (cr.neg (cr.add (evalNat cr (b + 1)) cr.one))
    rw [eval_subNat cr a b, cr_neg_add, cr.add_assoc (evalNat cr (a + 1)) cr.one,
        cr_add_left_comm cr cr.one (cr.neg (evalNat cr (b + 1))) (cr.neg cr.one),
        cr.add_neg_cancel, cr.add_zero]

private theorem eval_neg {R : Type u} (cr : m177_CommRingCore R) (x : SInt) :
    eval cr (negS x) = cr.neg (eval cr x) := by
  cases x with
  | zero => exact (cr_neg_zero cr).symm
  | pos _ => rfl
  | neg n => exact (cr_neg_neg cr (evalNat cr (n + 1))).symm

private theorem nat_succ_add_succ (a b : Nat) : a + b + 1 + 1 = (a + 1) + (b + 1) := by
  rw [Nat.add_succ (a + 1) b, Nat.succ_add a b]

private theorem eval_add {R : Type u} (cr : m177_CommRingCore R) (x y : SInt) :
    eval cr (add x y) = cr.add (eval cr x) (eval cr y) := by
  cases x with
  | zero =>
    cases y <;> exact (cr.zero_add _).symm
  | pos a =>
    cases y with
    | zero => exact (cr.add_zero (evalNat cr (a + 1))).symm
    | pos b =>
      change evalNat cr (a + b + 1 + 1) = cr.add (evalNat cr (a + 1)) (evalNat cr (b + 1))
      rw [nat_succ_add_succ, evalNat_add]
    | neg b => exact eval_subNat cr a b
  | neg a =>
    cases y with
    | zero => exact (cr.add_zero (cr.neg (evalNat cr (a + 1)))).symm
    | pos b =>
      change eval cr (subNat b a) = cr.add (cr.neg (evalNat cr (a + 1))) (evalNat cr (b + 1))
      rw [eval_subNat cr b a, cr.add_comm]
    | neg b =>
      change cr.neg (evalNat cr (a + b + 1 + 1)) =
             cr.add (cr.neg (evalNat cr (a + 1))) (cr.neg (evalNat cr (b + 1)))
      rw [nat_succ_add_succ, evalNat_add, cr_neg_add]

private theorem nat_mul_succ_succ (a b : Nat) : (a * b + a + b) + 1 = (a + 1) * (b + 1) := by
  rw [Nat.mul_succ (a + 1) b, Nat.succ_mul a b, Nat.add_assoc (a * b) b (a + 1),
      ← Nat.add_assoc b a 1, Nat.add_comm b a, Nat.add_assoc (a * b) a b, Nat.add_assoc (a * b) (a + b) 1]

private theorem eval_mul {R : Type u} (cr : m177_CommRingCore R) (x y : SInt) :
    eval cr (mul x y) = cr.mul (eval cr x) (eval cr y) := by
  cases x with
  | zero =>
    cases y <;> exact (cr_zero_mul cr _).symm
  | pos a =>
    cases y with
    | zero => exact (cr_mul_zero cr (evalNat cr (a + 1))).symm
    | pos b =>
      change evalNat cr ((a * b + a + b) + 1) = cr.mul (evalNat cr (a + 1)) (evalNat cr (b + 1))
      rw [nat_mul_succ_succ, evalNat_mul]
    | neg b =>
      change cr.neg (evalNat cr ((a * b + a + b) + 1)) =
             cr.mul (evalNat cr (a + 1)) (cr.neg (evalNat cr (b + 1)))
      rw [nat_mul_succ_succ, evalNat_mul, cr_mul_neg]
  | neg a =>
    cases y with
    | zero => exact (cr_mul_zero cr (cr.neg (evalNat cr (a + 1)))).symm
    | pos b =>
      change cr.neg (evalNat cr ((a * b + a + b) + 1)) =
             cr.mul (cr.neg (evalNat cr (a + 1))) (evalNat cr (b + 1))
      rw [nat_mul_succ_succ, evalNat_mul, cr_neg_mul]
    | neg b =>
      change evalNat cr ((a * b + a + b) + 1) =
             cr.mul (cr.neg (evalNat cr (a + 1))) (cr.neg (evalNat cr (b + 1)))
      rw [nat_mul_succ_succ, evalNat_mul, cr_neg_mul_neg]

end SInt

/-! ### 2. Structurally Recursive Sorted Sparse Monomial Normal Form (`Mono` & `NormPoly`) -/

def natCmp : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | a + 1, b + 1 => natCmp a b

private theorem natCmp_eq_imp : ∀ (a b : Nat), natCmp a b = .eq → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Ordering.noConfusion h
  | _ + 1, 0, h => Ordering.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (natCmp_eq_imp a b h)

abbrev Mono := List (Nat × Nat)

def monoCmp : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (i1, e1) :: t1, (i2, e2) :: t2 =>
    match natCmp i1 i2 with
    | .lt => .lt
    | .gt => .gt
    | .eq =>
      match natCmp e1 e2 with
      | .lt => .lt
      | .gt => .gt
      | .eq => monoCmp t1 t2

/-- Structurally recursive insertion of `(i, e)` into a sorted `Mono`. -/
def monoInsert (i e : Nat) : Mono → Mono
  | [] => [(i, e)]
  | (j, f) :: t =>
    match natCmp i j with
    | .lt => (i, e) :: (j, f) :: t
    | .gt => (j, f) :: monoInsert i e t
    | .eq => (i, e + f) :: t

/-- Structurally recursive product of two sorted `Mono`s. -/
def monoMul : Mono → Mono → Mono
  | [], m2 => m2
  | (i, e) :: t, m2 => monoInsert i e (monoMul t m2)

def powR {R : Type u} (cr : m177_CommRingCore R) (x : R) : Nat → R
  | 0 => cr.one
  | n + 1 => cr.mul x (powR cr x n)

private theorem powR_add {R : Type u} (cr : m177_CommRingCore R) (x : R) (a b : Nat) :
    powR cr x (a + b) = cr.mul (powR cr x a) (powR cr x b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact (cr.one_mul (powR cr x b)).symm
  | succ k ih =>
    rw [Nat.succ_add]
    change cr.mul x (powR cr x (k + b)) = cr.mul (cr.mul x (powR cr x k)) (powR cr x b)
    rw [ih, cr.mul_assoc]

def evalMono {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R) : Mono → R
  | [] => cr.one
  | (i, e) :: t => cr.mul (powR cr (env i) e) (evalMono cr env t)

private theorem eval_monoInsert {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R)
    (i e : Nat) : ∀ m : Mono,
    evalMono cr env (monoInsert i e m) = cr.mul (powR cr (env i) e) (evalMono cr env m)
  | [] => rfl
  | (j, f) :: t => by
    unfold monoInsert
    match h : natCmp i j with
    | .lt => rfl
    | .gt =>
      change cr.mul (powR cr (env j) f) (evalMono cr env (monoInsert i e t)) =
             cr.mul (powR cr (env i) e) (cr.mul (powR cr (env j) f) (evalMono cr env t))
      rw [eval_monoInsert cr env i e t, SInt.cr_mul_left_comm]
    | .eq =>
      have hij : i = j := natCmp_eq_imp i j h
      subst hij
      change cr.mul (powR cr (env i) (e + f)) (evalMono cr env t) =
             cr.mul (powR cr (env i) e) (cr.mul (powR cr (env i) f) (evalMono cr env t))
      rw [powR_add, cr.mul_assoc]

private theorem evalMono_mul {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R) :
    ∀ (m1 m2 : Mono), evalMono cr env (monoMul m1 m2) = cr.mul (evalMono cr env m1) (evalMono cr env m2)
  | [], m2 => (cr.one_mul (evalMono cr env m2)).symm
  | (i, e) :: t, m2 => by
    change evalMono cr env (monoInsert i e (monoMul t m2)) =
           cr.mul (cr.mul (powR cr (env i) e) (evalMono cr env t)) (evalMono cr env m2)
    rw [eval_monoInsert, evalMono_mul cr env t m2, cr.mul_assoc]

private theorem monoCmp_eq_imp : ∀ (m1 m2 : Mono), monoCmp m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => Ordering.noConfusion h
  | _ :: _, [], h => Ordering.noConfusion h
  | (i1, e1) :: t1, (i2, e2) :: t2, h => by
    unfold monoCmp at h
    revert h
    match hi : natCmp i1 i2 with
    | .lt => intro h; exact Ordering.noConfusion h
    | .gt => intro h; exact Ordering.noConfusion h
    | .eq =>
      match he : natCmp e1 e2 with
      | .lt => intro h; exact Ordering.noConfusion h
      | .gt => intro h; exact Ordering.noConfusion h
      | .eq =>
        intro h
        have hi' : i1 = i2 := natCmp_eq_imp i1 i2 hi
        have he' : e1 = e2 := natCmp_eq_imp e1 e2 he
        subst hi'; subst he'
        exact congrArg (List.cons (i1, e1)) (monoCmp_eq_imp t1 t2 h)

abbrev NormPoly := List (SInt × Mono)

def normCons (c : SInt) (m : Mono) (p : NormPoly) : NormPoly :=
  match c with
  | .zero => p
  | .pos n => (.pos n, m) :: p
  | .neg n => (.neg n, m) :: p

/-- Structurally recursive insertion of `(c, m)` into a sorted `NormPoly`. -/
def normInsert (c : SInt) (m : Mono) : NormPoly → NormPoly
  | [] => normCons c m []
  | (c2, m2) :: t =>
    match monoCmp m m2 with
    | .lt => normCons c m ((c2, m2) :: t)
    | .gt => (c2, m2) :: normInsert c m t
    | .eq => normCons (SInt.add c c2) m2 t

/-- Structurally recursive sum of two sorted `NormPoly`s. -/
def normAdd : NormPoly → NormPoly → NormPoly
  | [], q => q
  | (c, m) :: t, q => normInsert c m (normAdd t q)

def normNeg : NormPoly → NormPoly
  | [] => []
  | (c, m) :: t => (SInt.negS c, m) :: normNeg t

def normMulTerm (c : SInt) (m : Mono) : NormPoly → NormPoly
  | [] => []
  | (c2, m2) :: t => normInsert (SInt.mul c c2) (monoMul m m2) (normMulTerm c m t)

def normMul : NormPoly → NormPoly → NormPoly
  | [], _ => []
  | (c, m) :: t, q => normAdd (normMulTerm c m q) (normMul t q)

def normPow (p : NormPoly) : Nat → NormPoly
  | 0 => [(SInt.pos 0, [])]
  | n + 1 => normMul p (normPow p n)

def evalNormPoly {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R) : NormPoly → R
  | [] => cr.zero
  | (c, m) :: t => cr.add (cr.mul (SInt.eval cr c) (evalMono cr env m)) (evalNormPoly cr env t)

private theorem eval_normCons {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R)
    (c : SInt) (m : Mono) (p : NormPoly) :
    evalNormPoly cr env (normCons c m p) =
      cr.add (cr.mul (SInt.eval cr c) (evalMono cr env m)) (evalNormPoly cr env p) := by
  cases c with
  | zero =>
    change evalNormPoly cr env p =
      cr.add (cr.mul cr.zero (evalMono cr env m)) (evalNormPoly cr env p)
    rw [SInt.cr_zero_mul, cr.zero_add]
  | pos _ => rfl
  | neg _ => rfl

private theorem eval_normInsert {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R)
    (c : SInt) (m : Mono) : ∀ p : NormPoly,
    evalNormPoly cr env (normInsert c m p) =
      cr.add (cr.mul (SInt.eval cr c) (evalMono cr env m)) (evalNormPoly cr env p)
  | [] => eval_normCons cr env c m []
  | (c2, m2) :: t => by
    unfold normInsert
    match hcmp : monoCmp m m2 with
    | .lt => exact eval_normCons cr env c m ((c2, m2) :: t)
    | .gt =>
      change cr.add (cr.mul (SInt.eval cr c2) (evalMono cr env m2))
                    (evalNormPoly cr env (normInsert c m t)) =
             cr.add (cr.mul (SInt.eval cr c) (evalMono cr env m))
                    (cr.add (cr.mul (SInt.eval cr c2) (evalMono cr env m2)) (evalNormPoly cr env t))
      rw [eval_normInsert cr env c m t, SInt.cr_add_left_comm]
    | .eq =>
      have hm : m = m2 := monoCmp_eq_imp m m2 hcmp
      subst hm
      rw [eval_normCons, SInt.eval_add, cr.right_distrib, cr.add_assoc]
      rfl

private theorem eval_normAdd {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R) :
    ∀ (p q : NormPoly), evalNormPoly cr env (normAdd p q) =
      cr.add (evalNormPoly cr env p) (evalNormPoly cr env q)
  | [], q => (cr.zero_add (evalNormPoly cr env q)).symm
  | (c, m) :: t, q => by
    change evalNormPoly cr env (normInsert c m (normAdd t q)) =
           cr.add (cr.add (cr.mul (SInt.eval cr c) (evalMono cr env m)) (evalNormPoly cr env t))
                  (evalNormPoly cr env q)
    rw [eval_normInsert, eval_normAdd cr env t q, cr.add_assoc]

private theorem eval_normNeg {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R) :
    ∀ p : NormPoly, evalNormPoly cr env (normNeg p) = cr.neg (evalNormPoly cr env p)
  | [] => (SInt.cr_neg_zero cr).symm
  | (c, m) :: t => by
    change cr.add (cr.mul (SInt.eval cr (SInt.negS c)) (evalMono cr env m))
                  (evalNormPoly cr env (normNeg t)) =
           cr.neg (cr.add (cr.mul (SInt.eval cr c) (evalMono cr env m)) (evalNormPoly cr env t))
    rw [SInt.eval_neg, SInt.cr_neg_mul, eval_normNeg cr env t, SInt.cr_neg_add]

private theorem eval_normMulTerm {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R)
    (c : SInt) (m : Mono) :
    ∀ q : NormPoly, evalNormPoly cr env (normMulTerm c m q) =
      cr.mul (cr.mul (SInt.eval cr c) (evalMono cr env m)) (evalNormPoly cr env q)
  | [] => (SInt.cr_mul_zero cr (cr.mul (SInt.eval cr c) (evalMono cr env m))).symm
  | (c2, m2) :: t => by
    change evalNormPoly cr env
             (normInsert (SInt.mul c c2) (monoMul m m2) (normMulTerm c m t)) =
           cr.mul (cr.mul (SInt.eval cr c) (evalMono cr env m))
                  (cr.add (cr.mul (SInt.eval cr c2) (evalMono cr env m2)) (evalNormPoly cr env t))
    rw [eval_normInsert, eval_normMulTerm cr env c m t, SInt.eval_mul, evalMono_mul, cr.left_distrib]
    have hmul :
        cr.mul (cr.mul (SInt.eval cr c) (SInt.eval cr c2))
               (cr.mul (evalMono cr env m) (evalMono cr env m2)) =
        cr.mul (cr.mul (SInt.eval cr c) (evalMono cr env m))
               (cr.mul (SInt.eval cr c2) (evalMono cr env m2)) := by
      calc
        cr.mul (cr.mul (SInt.eval cr c) (SInt.eval cr c2))
               (cr.mul (evalMono cr env m) (evalMono cr env m2))
            = cr.mul (SInt.eval cr c)
                     (cr.mul (SInt.eval cr c2) (cr.mul (evalMono cr env m) (evalMono cr env m2))) := by
                rw [cr.mul_assoc]
        _ = cr.mul (SInt.eval cr c)
                   (cr.mul (evalMono cr env m) (cr.mul (SInt.eval cr c2) (evalMono cr env m2))) := by
                rw [SInt.cr_mul_left_comm cr (SInt.eval cr c2)]
        _ = cr.mul (cr.mul (SInt.eval cr c) (evalMono cr env m))
                   (cr.mul (SInt.eval cr c2) (evalMono cr env m2)) := by
                rw [← cr.mul_assoc]
    rw [hmul]

private theorem eval_normMul {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R) :
    ∀ (p q : NormPoly), evalNormPoly cr env (normMul p q) =
      cr.mul (evalNormPoly cr env p) (evalNormPoly cr env q)
  | [], q => (SInt.cr_zero_mul cr (evalNormPoly cr env q)).symm
  | (c, m) :: t, q => by
    change evalNormPoly cr env (normAdd (normMulTerm c m q) (normMul t q)) =
           cr.mul (cr.add (cr.mul (SInt.eval cr c) (evalMono cr env m)) (evalNormPoly cr env t))
                  (evalNormPoly cr env q)
    rw [eval_normAdd, eval_normMulTerm, eval_normMul cr env t q, cr.right_distrib]

private theorem eval_normPow {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R)
    (p : NormPoly) : ∀ n : Nat,
    evalNormPoly cr env (normPow p n) = powR cr (evalNormPoly cr env p) n
  | 0 => by
    change cr.add (cr.mul (cr.add cr.zero cr.one) cr.one) cr.zero = cr.one
    rw [cr.zero_add, cr.mul_one, cr.add_zero]
  | n + 1 => by
    change evalNormPoly cr env (normMul p (normPow p n)) =
           cr.mul (evalNormPoly cr env p) (powR cr (evalNormPoly cr env p) n)
    rw [eval_normMul, eval_normPow cr env p n]

/-! ### 3. Multivariate Polynomial Expression AST (`PolyExpr`) & Reflective Theorem -/

inductive PolyExpr : Type
  | constZ : SInt → PolyExpr
  | var : Nat → PolyExpr
  | add : PolyExpr → PolyExpr → PolyExpr
  | sub : PolyExpr → PolyExpr → PolyExpr
  | neg : PolyExpr → PolyExpr
  | mul : PolyExpr → PolyExpr → PolyExpr
  | pow : PolyExpr → Nat → PolyExpr

def evalPolyExpr {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R) : PolyExpr → R
  | .constZ c => SInt.eval cr c
  | .var i => env i
  | .add a b => cr.add (evalPolyExpr cr env a) (evalPolyExpr cr env b)
  | .sub a b => cr.sub (evalPolyExpr cr env a) (evalPolyExpr cr env b)
  | .neg a => cr.neg (evalPolyExpr cr env a)
  | .mul a b => cr.mul (evalPolyExpr cr env a) (evalPolyExpr cr env b)
  | .pow a n => powR cr (evalPolyExpr cr env a) n

def normalizePoly : PolyExpr → NormPoly
  | .constZ c => normCons c [] []
  | .var i => [(SInt.pos 0, [(i, 1)])]
  | .add a b => normAdd (normalizePoly a) (normalizePoly b)
  | .sub a b => normAdd (normalizePoly a) (normNeg (normalizePoly b))
  | .neg a => normNeg (normalizePoly a)
  | .mul a b => normMul (normalizePoly a) (normalizePoly b)
  | .pow a n => normPow (normalizePoly a) n

theorem evalPolyExpr_eq_evalNormPoly {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R) :
    ∀ e : PolyExpr, evalPolyExpr cr env e = evalNormPoly cr env (normalizePoly e)
  | .constZ c => by
    change SInt.eval cr c = evalNormPoly cr env (normCons c [] [])
    rw [eval_normCons]
    change SInt.eval cr c = cr.add (cr.mul (SInt.eval cr c) cr.one) cr.zero
    rw [cr.mul_one, cr.add_zero]
  | .var i => by
    change env i = cr.add (cr.mul (cr.add cr.zero cr.one) (cr.mul (cr.mul (env i) cr.one) cr.one)) cr.zero
    rw [cr.zero_add, cr.mul_one, cr.mul_one, cr.one_mul, cr.add_zero]
  | .add a b => by
    change cr.add (evalPolyExpr cr env a) (evalPolyExpr cr env b) =
           evalNormPoly cr env (normAdd (normalizePoly a) (normalizePoly b))
    rw [eval_normAdd, ← evalPolyExpr_eq_evalNormPoly cr env a, ← evalPolyExpr_eq_evalNormPoly cr env b]
  | .sub a b => by
    change cr.sub (evalPolyExpr cr env a) (evalPolyExpr cr env b) =
           evalNormPoly cr env (normAdd (normalizePoly a) (normNeg (normalizePoly b)))
    rw [cr.sub_def, eval_normAdd, eval_normNeg, ← evalPolyExpr_eq_evalNormPoly cr env a,
        ← evalPolyExpr_eq_evalNormPoly cr env b]
  | .neg a => by
    change cr.neg (evalPolyExpr cr env a) = evalNormPoly cr env (normNeg (normalizePoly a))
    rw [eval_normNeg, ← evalPolyExpr_eq_evalNormPoly cr env a]
  | .mul a b => by
    change cr.mul (evalPolyExpr cr env a) (evalPolyExpr cr env b) =
           evalNormPoly cr env (normMul (normalizePoly a) (normalizePoly b))
    rw [eval_normMul, ← evalPolyExpr_eq_evalNormPoly cr env a, ← evalPolyExpr_eq_evalNormPoly cr env b]
  | .pow a n => by
    change powR cr (evalPolyExpr cr env a) n = evalNormPoly cr env (normPow (normalizePoly a) n)
    rw [eval_normPow, ← evalPolyExpr_eq_evalNormPoly cr env a]

theorem poly_eq_of_norm_eq {R : Type u} (cr : m177_CommRingCore R) (env : Nat → R)
    (p q : PolyExpr) (h : normalizePoly p = normalizePoly q) :
    evalPolyExpr cr env p = evalPolyExpr cr env q := by
  rw [evalPolyExpr_eq_evalNormPoly cr env p, evalPolyExpr_eq_evalNormPoly cr env q, h]

/-! ### 4. Five Classic Multi-Variable Identities (Zero-Axiom Reflective Proofs!) -/

private def pVar (i : Nat) : PolyExpr := .var i
private def pSq (e : PolyExpr) : PolyExpr := .mul e e

private theorem brahmagupta_fibonacci {R : Type u} (cr : m177_CommRingCore R) (a b c d : R) :
    cr.mul (cr.add (cr.mul a a) (cr.mul b b)) (cr.add (cr.mul c c) (cr.mul d d)) =
      cr.add (cr.mul (cr.sub (cr.mul a c) (cr.mul b d)) (cr.sub (cr.mul a c) (cr.mul b d)))
             (cr.mul (cr.add (cr.mul a d) (cr.mul b c)) (cr.add (cr.mul a d) (cr.mul b c))) := by
  let env : Nat → R := fun i => match i with | 0 => a | 1 => b | 2 => c | _ => d
  exact poly_eq_of_norm_eq cr env
    (.mul (.add (pSq (pVar 0)) (pSq (pVar 1))) (.add (pSq (pVar 2)) (pSq (pVar 3))))
    (.add (pSq (.sub (.mul (pVar 0) (pVar 2)) (.mul (pVar 1) (pVar 3))))
          (pSq (.add (.mul (pVar 0) (pVar 3)) (.mul (pVar 1) (pVar 2))))) rfl

private def eulerLHS : PolyExpr :=
  .mul (.add (.add (pSq (pVar 0)) (pSq (pVar 1))) (.add (pSq (pVar 2)) (pSq (pVar 3))))
       (.add (.add (pSq (pVar 4)) (pSq (pVar 5))) (.add (pSq (pVar 6)) (pSq (pVar 7))))

private def eulerRHS : PolyExpr :=
  .add (.add (pSq (.sub (.sub (.sub (.mul (pVar 0) (pVar 4)) (.mul (pVar 1) (pVar 5))) (.mul (pVar 2) (pVar 6))) (.mul (pVar 3) (pVar 7))))
             (pSq (.sub (.add (.add (.mul (pVar 0) (pVar 5)) (.mul (pVar 1) (pVar 4))) (.mul (pVar 2) (pVar 7))) (.mul (pVar 3) (pVar 6)))))
       (.add (pSq (.add (.add (.sub (.mul (pVar 0) (pVar 6)) (.mul (pVar 1) (pVar 7))) (.mul (pVar 2) (pVar 4))) (.mul (pVar 3) (pVar 5))))
             (pSq (.add (.sub (.add (.mul (pVar 0) (pVar 7)) (.mul (pVar 1) (pVar 6))) (.mul (pVar 2) (pVar 5))) (.mul (pVar 3) (pVar 4)))))

set_option maxHeartbeats 800000 in
private theorem euler_norm_eq : normalizePoly eulerLHS = normalizePoly eulerRHS := rfl

theorem euler_four_square {R : Type u} (cr : m177_CommRingCore R)
    (a1 a2 a3 a4 b1 b2 b3 b4 : R) :
    let env : Nat → R := fun i => match i with
      | 0 => a1 | 1 => a2 | 2 => a3 | 3 => a4
      | 4 => b1 | 5 => b2 | 6 => b3 | _ => b4
    let qA := PolyExpr.add (PolyExpr.add (pSq (pVar 0)) (pSq (pVar 1)))
                           (PolyExpr.add (pSq (pVar 2)) (pSq (pVar 3)))
    let qB := PolyExpr.add (PolyExpr.add (pSq (pVar 4)) (pSq (pVar 5)))
                           (PolyExpr.add (pSq (pVar 6)) (pSq (pVar 7)))
    let c0 := PolyExpr.sub (PolyExpr.sub (PolyExpr.sub (.mul (pVar 0) (pVar 4)) (.mul (pVar 1) (pVar 5)))
                                         (.mul (pVar 2) (pVar 6))) (.mul (pVar 3) (pVar 7))
    let c1 := PolyExpr.sub (PolyExpr.add (PolyExpr.add (.mul (pVar 0) (pVar 5)) (.mul (pVar 1) (pVar 4)))
                                         (.mul (pVar 2) (pVar 7))) (.mul (pVar 3) (pVar 6))
    let c2 := PolyExpr.add (PolyExpr.add (PolyExpr.sub (.mul (pVar 0) (pVar 6)) (.mul (pVar 1) (pVar 7)))
                                         (.mul (pVar 2) (pVar 4))) (.mul (pVar 3) (pVar 5))
    let c3 := PolyExpr.add (PolyExpr.sub (PolyExpr.add (.mul (pVar 0) (pVar 7)) (.mul (pVar 1) (pVar 6)))
                                         (.mul (pVar 2) (pVar 5))) (.mul (pVar 3) (pVar 4))
    evalPolyExpr cr env (.mul qA qB) =
      evalPolyExpr cr env (.add (.add (pSq c0) (pSq c1)) (.add (pSq c2) (pSq c3))) :=
  poly_eq_of_norm_eq cr _ eulerLHS eulerRHS euler_norm_eq

private def lagrangeLHS : PolyExpr :=
  .mul (.add (.add (pSq (pVar 0)) (pSq (pVar 1))) (pSq (pVar 2)))
       (.add (.add (pSq (pVar 3)) (pSq (pVar 4))) (pSq (pVar 5)))

private def lagrangeRHS : PolyExpr :=
  .add (pSq (.add (.add (.mul (pVar 0) (pVar 3)) (.mul (pVar 1) (pVar 4))) (.mul (pVar 2) (pVar 5))))
       (.add (.add (pSq (.sub (.mul (pVar 1) (pVar 5)) (.mul (pVar 2) (pVar 4))))
                   (pSq (.sub (.mul (pVar 2) (pVar 3)) (.mul (pVar 0) (pVar 5)))))
             (pSq (.sub (.mul (pVar 0) (pVar 4)) (.mul (pVar 1) (pVar 3)))))

private theorem lagrange_norm_eq : normalizePoly lagrangeLHS = normalizePoly lagrangeRHS := rfl

theorem lagrange_identity_3d {R : Type u} (cr : m177_CommRingCore R)
    (a1 a2 a3 b1 b2 b3 : R) :
    let env : Nat → R := fun i => match i with
      | 0 => a1 | 1 => a2 | 2 => a3 | 3 => b1 | 4 => b2 | _ => b3
    let na := PolyExpr.add (.add (pSq (pVar 0)) (pSq (pVar 1))) (pSq (pVar 2))
    let nb := PolyExpr.add (.add (pSq (pVar 3)) (pSq (pVar 4))) (pSq (pVar 5))
    let dot := PolyExpr.add (.add (.mul (pVar 0) (pVar 3)) (.mul (pVar 1) (pVar 4))) (.mul (pVar 2) (pVar 5))
    let cx := PolyExpr.sub (.mul (pVar 1) (pVar 5)) (.mul (pVar 2) (pVar 4))
    let cy := PolyExpr.sub (.mul (pVar 2) (pVar 3)) (.mul (pVar 0) (pVar 5))
    let cz := PolyExpr.sub (.mul (pVar 0) (pVar 4)) (.mul (pVar 1) (pVar 3))
    evalPolyExpr cr env (.mul na nb) =
      evalPolyExpr cr env (.add (pSq dot) (.add (.add (pSq cx) (pSq cy)) (pSq cz))) :=
  poly_eq_of_norm_eq cr _ lagrangeLHS lagrangeRHS lagrange_norm_eq

private def waOne : PolyExpr := .constZ (SInt.pos 0)
private def waDet2 : PolyExpr :=
  let m00 := PolyExpr.sub waOne (.add (.add (.mul (pVar 0) (pVar 6)) (.mul (pVar 1) (pVar 8))) (.mul (pVar 2) (pVar 10)))
  let m01 := PolyExpr.neg (.add (.add (.mul (pVar 0) (pVar 7)) (.mul (pVar 1) (pVar 9))) (.mul (pVar 2) (pVar 11)))
  let m10 := PolyExpr.neg (.add (.add (.mul (pVar 3) (pVar 6)) (.mul (pVar 4) (pVar 8))) (.mul (pVar 5) (pVar 10)))
  let m11 := PolyExpr.sub waOne (.add (.add (.mul (pVar 3) (pVar 7)) (.mul (pVar 4) (pVar 9))) (.mul (pVar 5) (pVar 11)))
  PolyExpr.sub (.mul m00 m11) (.mul m01 m10)

private def waN00 : PolyExpr := .sub waOne (.add (.mul (pVar 6) (pVar 0)) (.mul (pVar 7) (pVar 3)))
private def waN01 : PolyExpr := .neg (.add (.mul (pVar 6) (pVar 1)) (.mul (pVar 7) (pVar 4)))
private def waN02 : PolyExpr := .neg (.add (.mul (pVar 6) (pVar 2)) (.mul (pVar 7) (pVar 5)))
private def waN10 : PolyExpr := .neg (.add (.mul (pVar 8) (pVar 0)) (.mul (pVar 9) (pVar 3)))
private def waN11 : PolyExpr := .sub waOne (.add (.mul (pVar 8) (pVar 1)) (.mul (pVar 9) (pVar 4)))
private def waN12 : PolyExpr := .neg (.add (.mul (pVar 8) (pVar 2)) (.mul (pVar 9) (pVar 5)))
private def waN20 : PolyExpr := .neg (.add (.mul (pVar 10) (pVar 0)) (.mul (pVar 11) (pVar 3)))
private def waN21 : PolyExpr := .neg (.add (.mul (pVar 10) (pVar 1)) (.mul (pVar 11) (pVar 4)))
private def waN22 : PolyExpr := .sub waOne (.add (.mul (pVar 10) (pVar 2)) (.mul (pVar 11) (pVar 5)))

private def waDet3 : PolyExpr :=
  .add (.sub (.mul waN00 (.sub (.mul waN11 waN22) (.mul waN12 waN21)))
             (.mul waN01 (.sub (.mul waN10 waN22) (.mul waN12 waN20))))
       (.mul waN02 (.sub (.mul waN10 waN21) (.mul waN11 waN20)))

set_option maxHeartbeats 1600000 in
private theorem wa_norm_eq : normalizePoly waDet2 = normalizePoly waDet3 := rfl

theorem weinstein_aronszajn_2x3 {R : Type u} (cr : m177_CommRingCore R)
    (a00 a01 a02 a10 a11 a12 b00 b01 b10 b11 b20 b21 : R) :
    let env : Nat → R := fun i => match i with
      | 0 => a00 | 1 => a01 | 2 => a02 | 3 => a10 | 4 => a11 | 5 => a12
      | 6 => b00 | 7 => b01 | 8 => b10 | 9 => b11 | 10 => b20 | _ => b21
    let one := PolyExpr.constZ (SInt.pos 0)
    let m00 := PolyExpr.sub one (.add (.add (.mul (pVar 0) (pVar 6)) (.mul (pVar 1) (pVar 8))) (.mul (pVar 2) (pVar 10)))
    let m01 := PolyExpr.neg (.add (.add (.mul (pVar 0) (pVar 7)) (.mul (pVar 1) (pVar 9))) (.mul (pVar 2) (pVar 11)))
    let m10 := PolyExpr.neg (.add (.add (.mul (pVar 3) (pVar 6)) (.mul (pVar 4) (pVar 8))) (.mul (pVar 5) (pVar 10)))
    let m11 := PolyExpr.sub one (.add (.add (.mul (pVar 3) (pVar 7)) (.mul (pVar 4) (pVar 9))) (.mul (pVar 5) (pVar 11)))
    let det2 := PolyExpr.sub (.mul m00 m11) (.mul m01 m10)
    let n00 := PolyExpr.sub one (.add (.mul (pVar 6) (pVar 0)) (.mul (pVar 7) (pVar 3)))
    let n01 := PolyExpr.neg (.add (.mul (pVar 6) (pVar 1)) (.mul (pVar 7) (pVar 4)))
    let n02 := PolyExpr.neg (.add (.mul (pVar 6) (pVar 2)) (.mul (pVar 7) (pVar 5)))
    let n10 := PolyExpr.neg (.add (.mul (pVar 8) (pVar 0)) (.mul (pVar 9) (pVar 3)))
    let n11 := PolyExpr.sub one (.add (.mul (pVar 8) (pVar 1)) (.mul (pVar 9) (pVar 4)))
    let n12 := PolyExpr.neg (.add (.mul (pVar 8) (pVar 2)) (.mul (pVar 9) (pVar 5)))
    let n20 := PolyExpr.neg (.add (.mul (pVar 10) (pVar 0)) (.mul (pVar 11) (pVar 3)))
    let n21 := PolyExpr.neg (.add (.mul (pVar 10) (pVar 1)) (.mul (pVar 11) (pVar 4)))
    let n22 := PolyExpr.sub one (.add (.mul (pVar 10) (pVar 2)) (.mul (pVar 11) (pVar 5)))
    let det3 := PolyExpr.add
      (.sub (.mul n00 (.sub (.mul n11 n22) (.mul n12 n21)))
            (.mul n01 (.sub (.mul n10 n22) (.mul n12 n20))))
      (.mul n02 (.sub (.mul n10 n21) (.mul n11 n20)))
    evalPolyExpr cr env det2 = evalPolyExpr cr env det3 :=
  poly_eq_of_norm_eq cr _ waDet2 waDet3 wa_norm_eq

abbrev Q4 (R : Type u) := R × R × R × R

private def q4Add {R : Type u} (cr : m177_CommRingCore R) (x y : Q4 R) : Q4 R :=
  (cr.add x.1 y.1, cr.add x.2.1 y.2.1, cr.add x.2.2.1 y.2.2.1, cr.add x.2.2.2 y.2.2.2)

private def q4Sub {R : Type u} (cr : m177_CommRingCore R) (x y : Q4 R) : Q4 R :=
  (cr.sub x.1 y.1, cr.sub x.2.1 y.2.1, cr.sub x.2.2.1 y.2.2.1, cr.sub x.2.2.2 y.2.2.2)

private def q4Conj {R : Type u} (cr : m177_CommRingCore R) (x : Q4 R) : Q4 R :=
  (x.1, cr.neg x.2.1, cr.neg x.2.2.1, cr.neg x.2.2.2)

def q4Mul {R : Type u} (cr : m177_CommRingCore R) (x y : Q4 R) : Q4 R :=
  (cr.sub (cr.sub (cr.sub (cr.mul x.1 y.1) (cr.mul x.2.1 y.2.1)) (cr.mul x.2.2.1 y.2.2.1)) (cr.mul x.2.2.2 y.2.2.2),
   cr.sub (cr.add (cr.add (cr.mul x.1 y.2.1) (cr.mul x.2.1 y.1)) (cr.mul x.2.2.1 y.2.2.2)) (cr.mul x.2.2.2 y.2.2.1),
   cr.add (cr.add (cr.sub (cr.mul x.1 y.2.2.1) (cr.mul x.2.1 y.2.2.2)) (cr.mul x.2.2.1 y.1)) (cr.mul x.2.2.2 y.2.1),
   cr.add (cr.sub (cr.add (cr.mul x.1 y.2.2.2) (cr.mul x.2.1 y.2.2.1)) (cr.mul x.2.2.1 y.2.1)) (cr.mul x.2.2.2 y.1))

def q4Norm {R : Type u} (cr : m177_CommRingCore R) (x : Q4 R) : R :=
  cr.add (cr.add (cr.mul x.1 x.1) (cr.mul x.2.1 x.2.1))
         (cr.add (cr.mul x.2.2.1 x.2.2.1) (cr.mul x.2.2.2 x.2.2.2))

private def q4Dot {R : Type u} (cr : m177_CommRingCore R) (x y : Q4 R) : R :=
  cr.add (cr.add (cr.mul x.1 y.1) (cr.mul x.2.1 y.2.1))
         (cr.add (cr.mul x.2.2.1 y.2.2.1) (cr.mul x.2.2.2 y.2.2.2))

theorem q4Norm_mul {R : Type u} (cr : m177_CommRingCore R) (x y : Q4 R) :
    q4Norm cr (q4Mul cr x y) = cr.mul (q4Norm cr x) (q4Norm cr y) :=
  (euler_four_square cr x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2).symm

private theorem q4Norm_conj {R : Type u} (cr : m177_CommRingCore R) (x : Q4 R) :
    q4Norm cr (q4Conj cr x) = q4Norm cr x := by
  unfold q4Norm q4Conj
  dsimp only
  rw [SInt.cr_neg_mul_neg, SInt.cr_neg_mul_neg, SInt.cr_neg_mul_neg]

private def pQMul (x y : PolyExpr × PolyExpr × PolyExpr × PolyExpr) :
    PolyExpr × PolyExpr × PolyExpr × PolyExpr :=
  (PolyExpr.sub (.sub (.sub (.mul x.1 y.1) (.mul x.2.1 y.2.1)) (.mul x.2.2.1 y.2.2.1)) (.mul x.2.2.2 y.2.2.2),
   PolyExpr.sub (.add (.add (.mul x.1 y.2.1) (.mul x.2.1 y.1)) (.mul x.2.2.1 y.2.2.2)) (.mul x.2.2.2 y.2.2.1),
   PolyExpr.add (.add (.sub (.mul x.1 y.2.2.1) (.mul x.2.1 y.2.2.2)) (.mul x.2.2.1 y.1)) (.mul x.2.2.2 y.2.1),
   PolyExpr.add (.sub (.add (.mul x.1 y.2.2.2) (.mul x.2.1 y.2.2.1)) (.mul x.2.2.1 y.2.1)) (.mul x.2.2.2 y.1))

private def pQDot (x y : PolyExpr × PolyExpr × PolyExpr × PolyExpr) : PolyExpr :=
  PolyExpr.add (.add (.mul x.1 y.1) (.mul x.2.1 y.2.1))
               (.add (.mul x.2.2.1 y.2.2.1) (.mul x.2.2.2 y.2.2.2))

private def pQVar0 : PolyExpr × PolyExpr × PolyExpr × PolyExpr := (pVar 0, pVar 1, pVar 2, pVar 3)
private def pQVar4 : PolyExpr × PolyExpr × PolyExpr × PolyExpr := (pVar 4, pVar 5, pVar 6, pVar 7)
private def pQVar8 : PolyExpr × PolyExpr × PolyExpr × PolyExpr := (pVar 8, pVar 9, pVar 10, pVar 11)
private def pQConj4 : PolyExpr × PolyExpr × PolyExpr × PolyExpr := (pVar 4, .neg (pVar 5), .neg (pVar 6), .neg (pVar 7))
private def pQConj8 : PolyExpr × PolyExpr × PolyExpr × PolyExpr := (pVar 8, .neg (pVar 9), .neg (pVar 10), .neg (pVar 11))

set_option maxHeartbeats 800000 in
private theorem q4_assoc_norm0 :
    normalizePoly (pQMul (pQMul pQVar0 pQVar4) pQVar8).1 =
    normalizePoly (pQMul pQVar0 (pQMul pQVar4 pQVar8)).1 := rfl
set_option maxHeartbeats 800000 in
private theorem q4_assoc_norm1 :
    normalizePoly (pQMul (pQMul pQVar0 pQVar4) pQVar8).2.1 =
    normalizePoly (pQMul pQVar0 (pQMul pQVar4 pQVar8)).2.1 := rfl
set_option maxHeartbeats 800000 in
private theorem q4_assoc_norm2 :
    normalizePoly (pQMul (pQMul pQVar0 pQVar4) pQVar8).2.2.1 =
    normalizePoly (pQMul pQVar0 (pQMul pQVar4 pQVar8)).2.2.1 := rfl
set_option maxHeartbeats 800000 in
private theorem q4_assoc_norm3 :
    normalizePoly (pQMul (pQMul pQVar0 pQVar4) pQVar8).2.2.2 =
    normalizePoly (pQMul pQVar0 (pQMul pQVar4 pQVar8)).2.2.2 := rfl

theorem q4_mul_assoc {R : Type u} (cr : m177_CommRingCore R) (a b c : Q4 R) :
    q4Mul cr (q4Mul cr a b) c = q4Mul cr a (q4Mul cr b c) := by
  let env : Nat → R := fun i => match i with
    | 0 => a.1 | 1 => a.2.1 | 2 => a.2.2.1 | 3 => a.2.2.2
    | 4 => b.1 | 5 => b.2.1 | 6 => b.2.2.1 | 7 => b.2.2.2
    | 8 => c.1 | 9 => c.2.1 | 10 => c.2.2.1 | _ => c.2.2.2
  refine Prod.ext (poly_eq_of_norm_eq cr env _ _ q4_assoc_norm0)
    (Prod.ext (poly_eq_of_norm_eq cr env _ _ q4_assoc_norm1)
      (Prod.ext (poly_eq_of_norm_eq cr env _ _ q4_assoc_norm2)
                (poly_eq_of_norm_eq cr env _ _ q4_assoc_norm3)))

set_option maxHeartbeats 800000 in
private theorem q4_dot_left_norm :
    normalizePoly (pQDot pQVar0 (pQMul pQConj4 pQVar8)) =
    normalizePoly (pQDot (pQMul pQVar4 pQVar0) pQVar8) := rfl

private theorem q4_dot_left_adj {R : Type u} (cr : m177_CommRingCore R) (x s y : Q4 R) :
    q4Dot cr x (q4Mul cr (q4Conj cr s) y) = q4Dot cr (q4Mul cr s x) y := by
  let env : Nat → R := fun i => match i with
    | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2.1 | 3 => x.2.2.2
    | 4 => s.1 | 5 => s.2.1 | 6 => s.2.2.1 | 7 => s.2.2.2
    | 8 => y.1 | 9 => y.2.1 | 10 => y.2.2.1 | _ => y.2.2.2
  exact poly_eq_of_norm_eq cr env _ _ q4_dot_left_norm

set_option maxHeartbeats 800000 in
private theorem q4_dot_right_norm :
    normalizePoly (pQDot (pQMul pQVar0 pQVar8) pQVar4) =
    normalizePoly (pQDot pQVar0 (pQMul pQVar4 pQConj8)) := rfl

private theorem q4_dot_right_adj {R : Type u} (cr : m177_CommRingCore R) (x y r : Q4 R) :
    q4Dot cr (q4Mul cr x r) y = q4Dot cr x (q4Mul cr y (q4Conj cr r)) := by
  let env : Nat → R := fun i => match i with
    | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2.1 | 3 => x.2.2.2
    | 4 => y.1 | 5 => y.2.1 | 6 => y.2.2.1 | 7 => y.2.2.2
    | 8 => r.1 | 9 => r.2.1 | 10 => r.2.2.1 | _ => r.2.2.2
  exact poly_eq_of_norm_eq cr env _ _ q4_dot_right_norm

private theorem q4Norm_sub_add_cancel {R : Type u} (cr : m177_CommRingCore R)
    (a b c d t : R) :
    cr.add (cr.sub (cr.add a b) t) (cr.add (cr.add c d) t) =
      cr.add (cr.add a b) (cr.add c d) := by
  rw [cr.sub_def, cr.add_assoc, SInt.cr_add_left_comm cr (cr.neg t), cr.neg_add_cancel, cr.add_zero]

private theorem q4Norm_sub {R : Type u} (cr : m177_CommRingCore R) (x y : Q4 R) :
    q4Norm cr (q4Sub cr x y) =
      cr.sub (cr.add (q4Norm cr x) (q4Norm cr y)) (cr.add (q4Dot cr x y) (q4Dot cr x y)) := by
  let env : Nat → R := fun i => match i with
    | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2.1 | 3 => x.2.2.2
    | 4 => y.1 | 5 => y.2.1 | 6 => y.2.2.1 | _ => y.2.2.2
  exact poly_eq_of_norm_eq cr env
    (.add (.add (pSq (.sub (pVar 0) (pVar 4))) (pSq (.sub (pVar 1) (pVar 5))))
          (.add (pSq (.sub (pVar 2) (pVar 6))) (pSq (.sub (pVar 3) (pVar 7)))))
    (.sub
      (.add (.add (.add (pSq (pVar 0)) (pSq (pVar 1))) (.add (pSq (pVar 2)) (pSq (pVar 3))))
            (.add (.add (pSq (pVar 4)) (pSq (pVar 5))) (.add (pSq (pVar 6)) (pSq (pVar 7)))))
      (.add (.add (.add (.mul (pVar 0) (pVar 4)) (.mul (pVar 1) (pVar 5)))
                  (.add (.mul (pVar 2) (pVar 6)) (.mul (pVar 3) (pVar 7))))
            (.add (.add (.mul (pVar 0) (pVar 4)) (.mul (pVar 1) (pVar 5)))
                  (.add (.mul (pVar 2) (pVar 6)) (.mul (pVar 3) (pVar 7)))))) rfl

private theorem q4Norm_add {R : Type u} (cr : m177_CommRingCore R) (x y : Q4 R) :
    q4Norm cr (q4Add cr x y) =
      cr.add (cr.add (q4Norm cr x) (q4Norm cr y)) (cr.add (q4Dot cr x y) (q4Dot cr x y)) := by
  let env : Nat → R := fun i => match i with
    | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2.1 | 3 => x.2.2.2
    | 4 => y.1 | 5 => y.2.1 | 6 => y.2.2.1 | _ => y.2.2.2
  exact poly_eq_of_norm_eq cr env
    (.add (.add (pSq (.add (pVar 0) (pVar 4))) (pSq (.add (pVar 1) (pVar 5))))
          (.add (pSq (.add (pVar 2) (pVar 6))) (pSq (.add (pVar 3) (pVar 7)))))
    (.add
      (.add (.add (.add (pSq (pVar 0)) (pSq (pVar 1))) (.add (pSq (pVar 2)) (pSq (pVar 3))))
            (.add (.add (pSq (pVar 4)) (pSq (pVar 5))) (.add (pSq (pVar 6)) (pSq (pVar 7)))))
      (.add (.add (.add (.mul (pVar 0) (pVar 4)) (.mul (pVar 1) (pVar 5)))
                  (.add (.mul (pVar 2) (pVar 6)) (.mul (pVar 3) (pVar 7))))
            (.add (.add (.mul (pVar 0) (pVar 4)) (.mul (pVar 1) (pVar 5)))
                  (.add (.mul (pVar 2) (pVar 6)) (.mul (pVar 3) (pVar 7)))))) rfl

/-- Degen 8-square octonion norm multiplicativity via Cayley–Dickson doubling
    over ANY `m177_CommRingCore R` (fast, zero-axiom, uses `euler_four_square` +
    `q4_dot_left_adj` + `q4_dot_right_adj` + `q4_mul_assoc`). -/
theorem degen_eight_square {R : Type u} (cr : m177_CommRingCore R)
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : R) :
    let p : Q4 R := (a0, a1, a2, a3)
    let q : Q4 R := (a4, a5, a6, a7)
    let r : Q4 R := (b0, b1, b2, b3)
    let s : Q4 R := (b4, b5, b6, b7)
    let u := q4Sub cr (q4Mul cr p r) (q4Mul cr (q4Conj cr s) q)
    let v := q4Add cr (q4Mul cr s p) (q4Mul cr q (q4Conj cr r))
    cr.add (q4Norm cr u) (q4Norm cr v) =
      cr.mul (cr.add (q4Norm cr p) (q4Norm cr q)) (cr.add (q4Norm cr r) (q4Norm cr s)) := by
  intro p q r s u v
  have hdot :
      q4Dot cr (q4Mul cr p r) (q4Mul cr (q4Conj cr s) q) =
      q4Dot cr (q4Mul cr s p) (q4Mul cr q (q4Conj cr r)) := by
    calc
      q4Dot cr (q4Mul cr p r) (q4Mul cr (q4Conj cr s) q)
          = q4Dot cr (q4Mul cr s (q4Mul cr p r)) q := q4_dot_left_adj cr (q4Mul cr p r) s q
      _ = q4Dot cr (q4Mul cr (q4Mul cr s p) r) q := by rw [q4_mul_assoc]
      _ = q4Dot cr (q4Mul cr s p) (q4Mul cr q (q4Conj cr r)) := q4_dot_right_adj cr (q4Mul cr s p) q r
  rw [q4Norm_sub, q4Norm_add, hdot, q4Norm_sub_add_cancel,
      q4Norm_mul, q4Norm_mul, q4Norm_mul, q4Norm_mul, q4Norm_conj, q4Norm_conj,
      cr.left_distrib, cr.right_distrib, cr.right_distrib]
  rw [cr.mul_comm (q4Norm cr s) (q4Norm cr q), cr.mul_comm (q4Norm cr s) (q4Norm cr p)]
  calc
    cr.add (cr.add (cr.mul (q4Norm cr p) (q4Norm cr r)) (cr.mul (q4Norm cr q) (q4Norm cr s)))
           (cr.add (cr.mul (q4Norm cr p) (q4Norm cr s)) (cr.mul (q4Norm cr q) (q4Norm cr r)))
        = cr.add (cr.mul (q4Norm cr p) (q4Norm cr r))
                 (cr.add (cr.mul (q4Norm cr q) (q4Norm cr s))
                         (cr.add (cr.mul (q4Norm cr p) (q4Norm cr s)) (cr.mul (q4Norm cr q) (q4Norm cr r)))) := by
            rw [cr.add_assoc]
    _ = cr.add (cr.mul (q4Norm cr p) (q4Norm cr r))
               (cr.add (cr.mul (q4Norm cr q) (q4Norm cr r))
                       (cr.add (cr.mul (q4Norm cr p) (q4Norm cr s)) (cr.mul (q4Norm cr q) (q4Norm cr s)))) := by
            rw [cr.add_comm (cr.mul (q4Norm cr p) (q4Norm cr s)) (cr.mul (q4Norm cr q) (q4Norm cr r)),
                SInt.cr_add_left_comm cr (cr.mul (q4Norm cr q) (q4Norm cr s)) (cr.mul (q4Norm cr q) (q4Norm cr r))]
            rw [cr.add_comm (cr.mul (q4Norm cr q) (q4Norm cr s)) (cr.mul (q4Norm cr p) (q4Norm cr s))]
    _ = cr.add (cr.add (cr.mul (q4Norm cr p) (q4Norm cr r)) (cr.mul (q4Norm cr q) (q4Norm cr r)))
               (cr.add (cr.mul (q4Norm cr p) (q4Norm cr s)) (cr.mul (q4Norm cr q) (q4Norm cr s))) := by
            rw [← cr.add_assoc]

/-! ### 5. Canonical Zero-Axiom Ring Helpers (`AlgebraStd.Ring`) -/

namespace Ring
theorem add_left_cancel {R : Type u} (cr : m177_CommRingCore R) {a b c : R}
    (h : cr.add a b = cr.add a c) : b = c := SInt.cr_add_left_cancel cr h
theorem neg_unique {R : Type u} (cr : m177_CommRingCore R) {a b : R}
    (h : cr.add a b = cr.zero) : b = cr.neg a := SInt.cr_neg_unique cr h
theorem neg_zero {R : Type u} (cr : m177_CommRingCore R) :
    cr.neg cr.zero = cr.zero := SInt.cr_neg_zero cr
theorem neg_neg {R : Type u} (cr : m177_CommRingCore R) (a : R) :
    cr.neg (cr.neg a) = a := SInt.cr_neg_neg cr a
theorem mul_zero {R : Type u} (cr : m177_CommRingCore R) (a : R) :
    cr.mul a cr.zero = cr.zero := SInt.cr_mul_zero cr a
theorem zero_mul {R : Type u} (cr : m177_CommRingCore R) (a : R) :
    cr.mul cr.zero a = cr.zero := SInt.cr_zero_mul cr a
theorem mul_neg {R : Type u} (cr : m177_CommRingCore R) (a b : R) :
    cr.mul a (cr.neg b) = cr.neg (cr.mul a b) := SInt.cr_mul_neg cr a b
theorem neg_mul {R : Type u} (cr : m177_CommRingCore R) (a b : R) :
    cr.mul (cr.neg a) b = cr.neg (cr.mul a b) := SInt.cr_neg_mul cr a b
theorem neg_mul_neg {R : Type u} (cr : m177_CommRingCore R) (a b : R) :
    cr.mul (cr.neg a) (cr.neg b) = cr.mul a b := SInt.cr_neg_mul_neg cr a b
theorem neg_add {R : Type u} (cr : m177_CommRingCore R) (a b : R) :
    cr.neg (cr.add a b) = cr.add (cr.neg a) (cr.neg b) := SInt.cr_neg_add cr a b
end Ring

/-! ### 6. Reusable Public Standard-Lemma Hub (`AlgebraStd.SharedLemmas`)

Provides polymorphic zero-axiom ring and field helpers over:
- `(C : m177_CommRingCore R)` (`cr_*`)
- `[NonOrderedField K]` (`nof_*`, including `nof_natCast` and homomorphisms)
- `[OrderedField F]` (`of_*`)
so downstream modules never need to re-prove private ring/field helpers. -/

namespace SharedLemmas

-- #### Commutative Ring Core (`m177_CommRingCore`) helpers

theorem cr_mul_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul a C.zero = C.zero :=
  Ring.mul_zero C a

theorem cr_zero_mul {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul C.zero a = C.zero :=
  Ring.zero_mul C a

theorem cr_neg_mul {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) :=
  Ring.neg_mul C a b

theorem cr_mul_neg {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) :=
  Ring.mul_neg C a b

theorem cr_neg_neg {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.neg (C.neg a) = a :=
  Ring.neg_neg C a

theorem cr_sub_self {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.sub a a = C.zero := by
  rw [C.sub_def, C.add_neg_cancel]

theorem cr_mul_sub {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c) := by
  rw [C.sub_def, C.left_distrib, cr_mul_neg, ← C.sub_def]

theorem cr_sub_mul {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul (C.sub a b) c = C.sub (C.mul a c) (C.mul b c) := by
  rw [C.sub_def, C.right_distrib, cr_neg_mul, ← C.sub_def]

theorem cr_add_sub_cancel {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.sub (C.add a b) b = a := by
  rw [C.sub_def, C.add_assoc, C.add_neg_cancel, C.add_zero]

-- #### Non-Ordered Field (`NonOrderedField`) helpers

theorem nof_two_mul {K : Type u} [NonOrderedField K] (a : K) :
    ((1 : K) + 1) * a = a + a := by
  rw [NonOrderedField.add_mul, NonOrderedField.one_mul_lit]

theorem nof_sq_mul {K : Type u} [NonOrderedField K] (a b : K) :
    NonOrderedField.sq (a * b) = NonOrderedField.sq a * NonOrderedField.sq b := by
  unfold NonOrderedField.sq
  exact NonOrderedField.mul_mul_mul_comm a b a b

theorem nof_sq_neg {K : Type u} [NonOrderedField K] (a : K) :
    NonOrderedField.sq (-a) = NonOrderedField.sq a := by
  unfold NonOrderedField.sq
  exact NonOrderedField.neg_mul_neg a a

theorem nof_add_div {K : Type u} [NonOrderedField K] (a b c : K) :
    (a + b) / c = a / c + b / c := by
  rw [NonOrderedField.div_def, NonOrderedField.div_def, NonOrderedField.div_def,
      NonOrderedField.add_mul]

theorem nof_sub_div {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) / c = a / c - b / c := by
  rw [NonOrderedField.div_def, NonOrderedField.div_def, NonOrderedField.div_def,
      NonOrderedField.sub_mul]

theorem nof_sq_div {K : Type u} [NonOrderedField K] (a b : K) (hb : b ≠ 0) :
    NonOrderedField.sq (a / b) = NonOrderedField.sq a / NonOrderedField.sq b := by
  unfold NonOrderedField.sq
  rw [NonOrderedField.div_def, NonOrderedField.div_def, NonOrderedField.mul_mul_mul_comm]
  have hbb : b * b ≠ 0 := by
    intro h0
    have h1 : NonOrderedField.inv b * (b * b) = NonOrderedField.inv b * 0 := by rw [h0]
    rw [← NonOrderedField.mul_assoc, NonOrderedField.inv_mul_cancel hb,
        NonOrderedField.one_mul, NonOrderedField.mul_zero] at h1
    exact hb h1
  have hinv : NonOrderedField.inv b * NonOrderedField.inv b =
      NonOrderedField.inv (b * b) := by
    have hprod : (b * b) * (NonOrderedField.inv b * NonOrderedField.inv b) = (1 : K) := by
      calc (b * b) * (NonOrderedField.inv b * NonOrderedField.inv b)
          = (b * NonOrderedField.inv b) * (b * NonOrderedField.inv b) :=
              NonOrderedField.mul_mul_mul_comm b b (NonOrderedField.inv b) (NonOrderedField.inv b)
        _ = (1 : K) * (1 : K) := by
              change (b * NonOrderedField.inv b) * (b * NonOrderedField.inv b) =
                NonOrderedField.one * NonOrderedField.one
              rw [NonOrderedField.mul_inv_cancel hb]
        _ = (1 : K) := NonOrderedField.mul_one_lit (1 : K)
    have hmul : NonOrderedField.inv (b * b) *
        ((b * b) * (NonOrderedField.inv b * NonOrderedField.inv b)) =
        NonOrderedField.inv (b * b) * (1 : K) := by rw [hprod]
    rw [← NonOrderedField.mul_assoc, NonOrderedField.inv_mul_cancel hbb,
        NonOrderedField.one_mul, NonOrderedField.mul_one_lit] at hmul
    exact hmul
  rw [hinv]

/-- Canonical structural natural-number cast into any `[NonOrderedField K]`. -/
def nof_natCast {K : Type u} [NonOrderedField K] : Nat → K
  | 0 => 0
  | n + 1 => nof_natCast n + 1

theorem nof_natCast_add {K : Type u} [NonOrderedField K] (a b : Nat) :
    nof_natCast (K := K) (a + b) = nof_natCast a + nof_natCast b := by
  induction b with
  | zero => exact (NonOrderedField.add_zero (nof_natCast (K := K) a)).symm
  | succ k ih =>
    change nof_natCast (K := K) (a + k) + 1 = nof_natCast a + (nof_natCast k + 1)
    rw [ih, NonOrderedField.add_assoc]

theorem nof_natCast_mul {K : Type u} [NonOrderedField K] (a b : Nat) :
    nof_natCast (K := K) (a * b) = nof_natCast a * nof_natCast b := by
  induction b with
  | zero => exact (NonOrderedField.mul_zero (nof_natCast (K := K) a)).symm
  | succ k ih =>
    change nof_natCast (K := K) (a * k + a) = nof_natCast a * (nof_natCast k + 1)
    rw [nof_natCast_add, ih, NonOrderedField.mul_add, NonOrderedField.mul_one_lit]

-- #### Ordered Field (`OrderedField`) helpers

theorem of_mul_lt_mul_of_pos_left {F : Type u} [OrderedField F]
    {a b c : F} (h : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  have h1 : (0 : F) < b - a := by
    rw [sub_eq_add_neg]
    have hx := OrderedField.add_lt_add_left h (-a)
    rw [neg_add_cancel, add_comm (-a) b] at hx
    exact hx
  have h2 : (0 : F) < c * (b - a) := OrderedField.mul_pos hc h1
  rw [mul_sub, sub_eq_add_neg] at h2
  have h3 := OrderedField.add_lt_add_left h2 (c * a)
  rw [add_zero, add_comm (c * b) (-(c * a)), ← add_assoc, add_neg_cancel, zero_add] at h3
  exact h3

theorem of_mul_lt_mul_of_pos_right {F : Type u} [OrderedField F]
    {a b c : F} (h : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact of_mul_lt_mul_of_pos_left h hc

theorem of_inv_pos {F : Type u} [OrderedField F] {a : F} (ha : (0 : F) < a) :
    (0 : F) < inv a :=
  inv_pos ha

theorem of_mul_inv_rev {F : Type u} [OrderedField F] (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv b * inv a := by
  have hab : a * b ≠ 0 := by
    intro h0
    have h1 : inv b * (inv a * (a * b)) = inv b * (inv a * 0) := by rw [h0]
    rw [← mul_assoc (inv a) a b, inv_mul_cancel ha, one_mul,
        inv_mul_cancel hb, mul_zero, mul_zero] at h1
    exact ne_of_gt OrderedField.zero_lt_one h1
  have h1 : (a * b) * (inv b * inv a) = 1 := by
    calc (a * b) * (inv b * inv a)
        = a * ((b * inv b) * inv a) := by rw [mul_assoc a b _, mul_assoc b (inv b) _]
      _ = a * (1 * inv a) := by rw [mul_inv_cancel hb]
      _ = a * inv a := by rw [one_mul]
      _ = 1 := mul_inv_cancel ha
  have h2 : inv (a * b) * ((a * b) * (inv b * inv a)) = inv (a * b) * 1 := by rw [h1]
  rw [← mul_assoc, inv_mul_cancel hab, one_mul, mul_one] at h2
  exact h2.symm

end SharedLemmas

end AlgebraStd

end AxiomaticCircuits
