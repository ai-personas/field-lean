import ExtCorpus.PeanoArith
import ExtCorpus.BinTree
import ExtCorpus.ListAlg
import ExtCorpus.InsertionSort
import ExtCorpus.MonoidHom
import ExtCorpus.Mat2Nat
import ExtCorpus.ModParity
import ExtCorpus.Binomial
import ExtCorpus.DigraphDeg
import ExtCorpus.StateCalc
import ExtCorpus.IntervalArith

namespace ExtCorpus.CleanAll
theorem ext_clean_corpus_entry (iv : ExtCorpus.IntervalArith.NatInterval) (k : Nat) :
    ExtCorpus.IntervalArith.contains
      (ExtCorpus.IntervalArith.addIv iv ⟨k, k, Nat.le_refl k⟩) (iv.lo + k) :=
  ExtCorpus.IntervalArith.shiftIv_contains iv k ⟨Nat.le_refl iv.lo, iv.valid⟩
end ExtCorpus.CleanAll
