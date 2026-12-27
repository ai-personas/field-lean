namespace ExtCorpus.ClassicalChoice
noncomputable def chooseWitness {α : Type} (h : Nonempty α) : α :=
  Classical.choice h
theorem classical_em_check (P : Prop) : P ∨ ¬ P :=
  Classical.em P
end ExtCorpus.ClassicalChoice
