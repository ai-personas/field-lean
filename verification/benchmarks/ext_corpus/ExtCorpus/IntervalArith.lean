import ExtCorpus.StateCalc
namespace ExtCorpus.IntervalArith
structure NatInterval where
  lo : Nat
  hi : Nat
  valid : lo ≤ hi

def contains (iv : NatInterval) (x : Nat) : Prop := iv.lo ≤ x ∧ x ≤ iv.hi

def addIv (a b : NatInterval) : NatInterval where
  lo := a.lo + b.lo
  hi := a.hi + b.hi
  valid := Nat.add_le_add a.valid b.valid

theorem addIv_sound (a b : NatInterval) {x y : Nat}
    (hx : contains a x) (hy : contains b y) : contains (addIv a b) (x + y) :=
  ⟨Nat.add_le_add hx.1 hy.1, Nat.add_le_add hx.2 hy.2⟩

theorem shiftIv_contains (iv : NatInterval) (k : Nat) {x : Nat} (hx : contains iv x) :
    contains (addIv iv ⟨k, k, Nat.le_refl k⟩) (x + k) :=
  addIv_sound iv ⟨k, k, Nat.le_refl k⟩ hx ⟨Nat.le_refl k, Nat.le_refl k⟩

theorem state_step_interval_sound (iv : NatInterval) (es : List ExtCorpus.DigraphDeg.Edge)
    (m : ExtCorpus.Mat2Nat.Mat2) :
    contains iv iv.lo ∧ ((ExtCorpus.StateCalc.stepMatDeg es).run m).2 = m :=
  ⟨⟨Nat.le_refl iv.lo, iv.valid⟩, ExtCorpus.StateCalc.stepMatDeg_preserves_state es m⟩
end ExtCorpus.IntervalArith
