import ExtCorpus.ListAlg
namespace ExtCorpus.InsertionSort
def insertOrd (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertOrd x ys

def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insertOrd x (isort xs)

theorem length_insertOrd (x : Nat) : ∀ ys : List Nat, (insertOrd x ys).length = ys.length + 1
  | [] => rfl
  | y :: ys => by
    unfold insertOrd
    split
    · rfl
    · show (y :: insertOrd x ys).length = (y :: ys).length + 1
      rw [List.length_cons, length_insertOrd x ys, List.length_cons]

theorem length_isort : ∀ xs : List Nat, (isort xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    show (insertOrd x (isort xs)).length = (x :: xs).length
    rw [length_insertOrd, length_isort xs, List.length_cons]

def sortTree (t : ExtCorpus.BinTree.Tree Nat) : List Nat :=
  isort (ExtCorpus.ListAlg.inorder t)

theorem length_sortTree (t : ExtCorpus.BinTree.Tree Nat) :
    (sortTree t).length = ExtCorpus.BinTree.size t := by
  unfold sortTree
  rw [length_isort, ExtCorpus.ListAlg.length_inorder]
end ExtCorpus.InsertionSort
