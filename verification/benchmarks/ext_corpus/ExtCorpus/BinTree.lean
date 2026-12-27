import ExtCorpus.PeanoArith
namespace ExtCorpus.BinTree
inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

def mirror {α : Type} : Tree α → Tree α
  | .leaf => .leaf
  | .node l x r => .node (mirror r) x (mirror l)

def size {α : Type} : Tree α → Nat
  | .leaf => 0
  | .node l _ r => 1 + size l + size r

theorem mirror_involutive {α : Type} : ∀ t : Tree α, mirror (mirror t) = t
  | .leaf => rfl
  | .node l x r => by
    show Tree.node (mirror (mirror l)) x (mirror (mirror r)) = Tree.node l x r
    rw [mirror_involutive l, mirror_involutive r]

theorem size_mirror {α : Type} : ∀ t : Tree α, size (mirror t) = size t
  | .leaf => rfl
  | .node l _ r => by
    show 1 + size (mirror r) + size (mirror l) = 1 + size l + size r
    rw [size_mirror l, size_mirror r, Nat.add_assoc, Nat.add_comm (size r) (size l), ← Nat.add_assoc]

theorem tree_tri_bound {α : Type} (t : Tree α) :
    2 * ExtCorpus.PeanoArith.triSum (size t) = size t * (size t + 1) :=
  ExtCorpus.PeanoArith.two_mul_triSum (size t)
end ExtCorpus.BinTree
