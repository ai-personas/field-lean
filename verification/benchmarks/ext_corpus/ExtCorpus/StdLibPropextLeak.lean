namespace ExtCorpus.StdLibPropextLeak
/-- Pure `rw`-only proof with zero `simp`/`Classical` in user code, yet stock `Init`'s
    `List.length_append` silently injects `propext` into the transitive kernel cone! -/
theorem hidden_stdlib_propext_leak {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  rw [List.length_append]
end ExtCorpus.StdLibPropextLeak
