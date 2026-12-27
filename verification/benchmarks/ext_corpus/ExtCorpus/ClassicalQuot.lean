namespace ExtCorpus.ClassicalQuot
def mod2Rel (a b : Nat) : Prop := a % 2 = b % 2
def Z2Quot : Type := Quot mod2Rel
theorem z2_zero_eq_two : (Quot.mk mod2Rel 0 : Z2Quot) = Quot.mk mod2Rel 2 :=
  Quot.sound rfl
end ExtCorpus.ClassicalQuot
