import ExtCorpus.ModParity
namespace ExtCorpus.Binomial
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_gt_zero : ∀ (n k : Nat), n < k → choose n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, 0, h => nomatch h
  | n + 1, k + 1, h => by
    have hk : n < k := Nat.lt_of_succ_lt_succ h
    have hk1 : n < k + 1 := Nat.lt_trans hk (Nat.lt_succ_self k)
    show choose n k + choose n (k + 1) = 0
    rw [choose_gt_zero n k hk, choose_gt_zero n (k + 1) hk1]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    show choose n n + choose n (n + 1) = 1
    rw [choose_self n, choose_gt_zero n (n + 1) (Nat.lt_succ_self n)]

theorem parity_choose_self (n : Nat) :
    ExtCorpus.ModParity.parityOf (choose n n) = .odd := by
  rw [choose_self n]
  rfl
end ExtCorpus.Binomial
