import ExtCorpus.BinTree
namespace ExtCorpus.ListAlg
theorem len_append {α : Type} : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys => by
    show (_ :: (xs ++ ys)).length = (_ :: xs).length + ys.length
    rw [List.length_cons, List.length_cons, len_append xs ys, Nat.succ_add]

def inorder {α : Type} : ExtCorpus.BinTree.Tree α → List α
  | .leaf => []
  | .node l x r => inorder l ++ (x :: inorder r)

theorem length_inorder {α : Type} : ∀ t : ExtCorpus.BinTree.Tree α, (inorder t).length = ExtCorpus.BinTree.size t
  | .leaf => rfl
  | .node l x r => by
    show (inorder l ++ (x :: inorder r)).length = 1 + ExtCorpus.BinTree.size l + ExtCorpus.BinTree.size r
    rw [len_append, List.length_cons, length_inorder l, length_inorder r]
    rw [Nat.add_comm (ExtCorpus.BinTree.size r) 1, ← Nat.add_assoc, Nat.add_comm (ExtCorpus.BinTree.size l) 1]

def revAcc {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

theorem revAcc_length {α : Type} : ∀ (xs acc : List α), (revAcc xs acc).length = xs.length + acc.length
  | [], acc => (Nat.zero_add acc.length).symm
  | x :: xs, acc => by
    show (revAcc xs (x :: acc)).length = (x :: xs).length + acc.length
    rw [revAcc_length xs (x :: acc), List.length_cons, List.length_cons]
    rw [Nat.add_succ, Nat.succ_add]
end ExtCorpus.ListAlg
