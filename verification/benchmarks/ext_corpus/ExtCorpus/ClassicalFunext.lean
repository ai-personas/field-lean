namespace ExtCorpus.ClassicalFunext
theorem double_swap_fn (f : Nat → Nat → Nat) : (fun x y => f x y) = f := by
  funext x y
  rfl
end ExtCorpus.ClassicalFunext
