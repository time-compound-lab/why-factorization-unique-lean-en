import Mathlib

/-! Chapter 2  Bezout's Identity -/

namespace Ch02

-- 2.1 240 and 46
#eval Nat.gcd 240 46

example : (240 : ℤ) * (-9) + 46 * 47 = 2 := by
  norm_num

-- 2.6 Running Euclid's algorithm backward
theorem bezout (a b : ℕ) :
    ∃ x y : ℤ, a * x + b * y = Nat.gcd a b := by
  induction a, b using Nat.gcd.induction with
  | H0 n =>
    exact ⟨0, 1, by simp⟩
  | H1 m n hm ih =>
    obtain ⟨x, y, h⟩ := ih
    refine ⟨y - (n / m : ℕ) * x, x, ?_⟩
    rw [Nat.gcd_rec m n, ← h]
    have hn :
        (n : ℤ) = (n % m : ℕ) + m * (n / m : ℕ) := by
      exact_mod_cast (Nat.mod_add_div n m).symm
    rw [hn]
    ring

-- 2.7 Mathlib's answer
example (a b : ℤ) :
    (Int.gcd a b : ℤ) = a * a.gcdA b + b * a.gcdB b :=
  Int.gcd_eq_gcd_ab a b

#eval Int.gcdA 240 46
#eval Int.gcdB 240 46

end Ch02
