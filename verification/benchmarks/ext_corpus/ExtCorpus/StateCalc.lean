import ExtCorpus.Mat2Nat
import ExtCorpus.DigraphDeg
namespace ExtCorpus.StateCalc
structure State (σ α : Type) where
  run : σ → α × σ

def pureS {σ α : Type} (a : α) : State σ α := ⟨fun s => (a, s)⟩

def bindS {σ α β : Type} (m : State σ α) (f : α → State σ β) : State σ β :=
  ⟨fun s => let r := m.run s; (f r.1).run r.2⟩

theorem bindS_pure_left {σ α β : Type} (a : α) (f : α → State σ β) (s : σ) :
    (bindS (pureS a) f).run s = (f a).run s := rfl

theorem bindS_assoc_run {σ α β γ : Type} (m : State σ α) (f : α → State σ β) (g : β → State σ γ) (s : σ) :
    (bindS (bindS m f) g).run s = (bindS m (fun x => bindS (f x) g)).run s := rfl

def stepMatDeg (es : List ExtCorpus.DigraphDeg.Edge) : State ExtCorpus.Mat2Nat.Mat2 Nat :=
  ⟨fun m => (ExtCorpus.Mat2Nat.trace2 m + ExtCorpus.DigraphDeg.sumOutDeg es,
             ExtCorpus.Mat2Nat.mul2 m ExtCorpus.Mat2Nat.Mat2.one)⟩

theorem stepMatDeg_preserves_state (es : List ExtCorpus.DigraphDeg.Edge) (m : ExtCorpus.Mat2Nat.Mat2) :
    ((stepMatDeg es).run m).2 = m :=
  ExtCorpus.Mat2Nat.mul2_id_right m
end ExtCorpus.StateCalc
