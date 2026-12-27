namespace ExtCorpus.ModParity
inductive Parity where
  | even : Parity
  | odd : Parity

def flipParity : Parity → Parity
  | .even => .odd
  | .odd => .even

def parityOf : Nat → Parity
  | 0 => .even
  | n + 1 => flipParity (parityOf n)

def addParity : Parity → Parity → Parity
  | .even, p => p
  | .odd, p => flipParity p

theorem flip_flip (p : Parity) : flipParity (flipParity p) = p := by
  cases p <;> rfl

theorem parityOf_add : ∀ (a b : Nat), parityOf (a + b) = addParity (parityOf a) (parityOf b)
  | 0, b => by rw [Nat.zero_add]; rfl
  | a + 1, b => by
    rw [Nat.succ_add]
    show flipParity (parityOf (a + b)) = addParity (flipParity (parityOf a)) (parityOf b)
    rw [parityOf_add a b]
    cases parityOf a with
    | even => rfl
    | odd => exact flip_flip (parityOf b)
end ExtCorpus.ModParity
