namespace ExtCorpus.PeanoArith
theorem nat_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.add_succ, Nat.mul_succ, Nat.mul_succ, ih, Nat.add_assoc]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, nat_mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + triSum n

theorem two_mul_triSum : ∀ n : Nat, 2 * triSum n = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
    show 2 * ((n + 1) + triSum n) = (n + 1) * (n + 2)
    rw [nat_mul_add 2 (n + 1) (triSum n), two_mul_triSum n]
    rw [← nat_add_mul 2 n (n + 1), Nat.add_comm 2 n, Nat.mul_comm (n + 2) (n + 1)]

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_pos : ∀ n : Nat, 0 < fib (n + 1)
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.lt_of_lt_of_le (fib_pos n) (Nat.le_add_right _ _)
end ExtCorpus.PeanoArith
