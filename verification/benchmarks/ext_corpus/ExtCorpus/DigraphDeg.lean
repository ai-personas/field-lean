import ExtCorpus.InsertionSort
import ExtCorpus.Binomial
namespace ExtCorpus.DigraphDeg
structure Edge where
  src : Nat
  dst : Nat

def sumOutDeg : List Edge → Nat
  | [] => 0
  | _ :: es => 1 + sumOutDeg es

def sumInDeg : List Edge → Nat
  | [] => 0
  | _ :: es => 1 + sumInDeg es

def reverseEdges : List Edge → List Edge
  | [] => []
  | e :: es => ⟨e.dst, e.src⟩ :: reverseEdges es

theorem handshake_directed : ∀ es : List Edge, sumOutDeg es = es.length ∧ sumInDeg es = es.length
  | [] => ⟨rfl, rfl⟩
  | _ :: es =>
    let ih := handshake_directed es
    ⟨by show 1 + sumOutDeg es = es.length + 1; rw [ih.1, Nat.add_comm],
     by show 1 + sumInDeg es = es.length + 1; rw [ih.2, Nat.add_comm]⟩

theorem reverseEdges_involutive : ∀ es : List Edge, reverseEdges (reverseEdges es) = es
  | [] => rfl
  | ⟨u, v⟩ :: es => by
    show Edge.mk u v :: reverseEdges (reverseEdges es) = Edge.mk u v :: es
    rw [reverseEdges_involutive es]

theorem len_map_src : ∀ es : List Edge, (es.map Edge.src).length = es.length
  | [] => rfl
  | _ :: es => congrArg Nat.succ (len_map_src es)

def sortedEdgeSrcs (es : List Edge) : List Nat :=
  ExtCorpus.InsertionSort.isort (es.map Edge.src)

theorem length_sortedEdgeSrcs (es : List Edge) :
    (sortedEdgeSrcs es).length + ExtCorpus.Binomial.choose es.length es.length = es.length + 1 := by
  unfold sortedEdgeSrcs
  rw [ExtCorpus.InsertionSort.length_isort, len_map_src, ExtCorpus.Binomial.choose_self]
end ExtCorpus.DigraphDeg
