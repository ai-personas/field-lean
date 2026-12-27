namespace ExtCorpus.MonoidHom
structure RawMonoid (M : Type) where
  op : M → M → M
  e : M
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  left_id : ∀ a, op e a = a
  right_id : ∀ a, op a e = a

def natAddMonoid : RawMonoid Nat where
  op := Nat.add
  e := 0
  assoc := Nat.add_assoc
  left_id := Nat.zero_add
  right_id := Nat.add_zero

structure RawMonoidHom {A B : Type} (MA : RawMonoid A) (MB : RawMonoid B) where
  toFun : A → B
  map_e : toFun MA.e = MB.e
  map_op : ∀ x y, toFun (MA.op x y) = MB.op (toFun x) (toFun y)

def compHom {A B C : Type} {MA : RawMonoid A} {MB : RawMonoid B} {MC : RawMonoid C}
    (g : RawMonoidHom MB MC) (f : RawMonoidHom MA MB) : RawMonoidHom MA MC where
  toFun := fun a => g.toFun (f.toFun a)
  map_e := by show g.toFun (f.toFun MA.e) = MC.e; rw [f.map_e, g.map_e]
  map_op := fun x y => by show g.toFun (f.toFun (MA.op x y)) = MC.op (g.toFun (f.toFun x)) (g.toFun (f.toFun y)); rw [f.map_op x y, g.map_op (f.toFun x) (f.toFun y)]

def mpow {M : Type} (MM : RawMonoid M) (x : M) : Nat → M
  | 0 => MM.e
  | k + 1 => MM.op (mpow MM x k) x

theorem hom_preserves_mpow {A B : Type} {MA : RawMonoid A} {MB : RawMonoid B}
    (f : RawMonoidHom MA MB) (x : A) :
    ∀ k : Nat, f.toFun (mpow MA x k) = mpow MB (f.toFun x) k
  | 0 => f.map_e
  | k + 1 => by
    show f.toFun (MA.op (mpow MA x k) x) = MB.op (mpow MB (f.toFun x) k) (f.toFun x)
    rw [f.map_op, hom_preserves_mpow f x k]
end ExtCorpus.MonoidHom
