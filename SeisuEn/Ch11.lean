import Mathlib

/-! Chapter 11  Wilson's Theorem -/

namespace Ch11

-- 11.1 The remainder of (p − 1)! divided by p
#eval (List.range' 2 12).map
  (fun n ↦ (n, (n - 1).factorial % n))

-- 11.4 Pairs whose product is 1 mod 11
#eval (List.range' 1 10).map (fun x ↦
  (x, (List.range' 1 10).find? (x * · % 11 = 1)))

-- 11.6 Only ±1 are their own inverses
theorem sq_eq_one_zmod (p : ℕ) [Fact p.Prime]
    (x : ZMod p) (h : x ^ 2 = 1) :
    x = 1 ∨ x = -1 := by
  have : (x - 1) * (x + 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp this with h₁ | h₂
  · left
    linear_combination h₁
  · right
    linear_combination h₂

-- Not prime: there are others besides ±1
example :
    (3 : ZMod 8) ^ 2 = 1 ∧ (5 : ZMod 8) ^ 2 = 1 := by
  decide

-- 11.7 Mathlib's answer
example (p : ℕ) [Fact p.Prime] :
    ((p - 1).factorial : ZMod p) = -1 :=
  ZMod.wilsons_lemma p

-- 11.8 Conversely: (n − 1)! ≡ −1 forces n prime
example (n : ℕ) (hn : n ≠ 1) :
    n.Prime ↔ ((n - 1).factorial : ZMod n) = -1 :=
  Nat.prime_iff_fac_equiv_neg_one hn

end Ch11
