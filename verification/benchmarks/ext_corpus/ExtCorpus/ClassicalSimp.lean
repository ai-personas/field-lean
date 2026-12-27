namespace ExtCorpus.ClassicalSimp
theorem list_map_id_simp {α : Type} (xs : List α) : (xs.map fun x => x) = xs := by
  simp
end ExtCorpus.ClassicalSimp
