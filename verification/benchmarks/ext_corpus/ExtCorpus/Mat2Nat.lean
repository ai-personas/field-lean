import ExtCorpus.MonoidHom
namespace ExtCorpus.Mat2Nat
structure Mat2 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

def mul2 (m1 m2 : Mat2) : Mat2 :=
  ⟨m1.a * m2.a + m1.b * m2.c,
   m1.a * m2.b + m1.b * m2.d,
   m1.c * m2.a + m1.d * m2.c,
   m1.c * m2.b + m1.d * m2.d⟩

def add2 (m1 m2 : Mat2) : Mat2 :=
  ⟨m1.a + m2.a, m1.b + m2.b, m1.c + m2.c, m1.d + m2.d⟩

def Mat2.zero : Mat2 := ⟨0, 0, 0, 0⟩

instance : OfNat Mat2 0 := ⟨Mat2.zero⟩
instance : OfNat Mat2 1 := ⟨Mat2.one⟩

def trace2 (m : Mat2) : Nat := m.a + m.d

def mat2AddMonoid : ExtCorpus.MonoidHom.RawMonoid Mat2 where
  op := add2
  e := Mat2.zero
  assoc := fun ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ ⟨a3, b3, c3, d3⟩ => by
    dsimp [add2]
    rw [Nat.add_assoc a1 a2 a3, Nat.add_assoc b1 b2 b3, Nat.add_assoc c1 c2 c3, Nat.add_assoc d1 d2 d3]
  left_id := fun ⟨a1, b1, c1, d1⟩ => by
    dsimp [add2, Mat2.zero]
    rw [Nat.zero_add a1, Nat.zero_add b1, Nat.zero_add c1, Nat.zero_add d1]
  right_id := fun ⟨_, _, _, _⟩ => rfl

def traceAddHom : ExtCorpus.MonoidHom.RawMonoidHom mat2AddMonoid ExtCorpus.MonoidHom.natAddMonoid where
  toFun := trace2
  map_e := rfl
  map_op := fun x y => by
    show (x.a + y.a) + (x.d + y.d) = (x.a + x.d) + (y.a + y.d)
    rw [Nat.add_assoc x.a y.a (x.d + y.d), ← Nat.add_assoc y.a x.d y.d,
        Nat.add_comm y.a x.d, Nat.add_assoc x.d y.a y.d, ← Nat.add_assoc x.a x.d (y.a + y.d)]

theorem mul2_id_right : ∀ m : Mat2, mul2 m Mat2.one = m
  | ⟨a, b, c, d⟩ => by
    dsimp [mul2, Mat2.one]
    rw [Nat.mul_one a, Nat.mul_one b, Nat.zero_add b, Nat.mul_one c, Nat.mul_one d, Nat.zero_add d]

theorem trace2_comm (x y : Mat2) : trace2 (mul2 x y) = trace2 (mul2 y x) := by
  show (x.a * y.a + x.b * y.c) + (x.c * y.b + x.d * y.d) =
       (y.a * x.a + y.b * x.c) + (y.c * x.b + y.d * x.d)
  rw [Nat.mul_comm x.a y.a, Nat.mul_comm x.b y.c, Nat.mul_comm x.c y.b, Nat.mul_comm x.d y.d]
  rw [Nat.add_assoc (y.a * x.a) (y.c * x.b) (y.b * x.c + y.d * x.d)]
  rw [← Nat.add_assoc (y.c * x.b) (y.b * x.c) (y.d * x.d)]
  rw [Nat.add_comm (y.c * x.b) (y.b * x.c)]
  rw [Nat.add_assoc (y.b * x.c) (y.c * x.b) (y.d * x.d)]
  rw [← Nat.add_assoc (y.a * x.a) (y.b * x.c) (y.c * x.b + y.d * x.d)]
end ExtCorpus.Mat2Nat
