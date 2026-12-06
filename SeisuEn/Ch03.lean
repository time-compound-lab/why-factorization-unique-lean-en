import Mathlib

/-! Chapter 3  Euclid's Lemma -/

namespace Ch03

-- 3.3 Not prime: need not divide either factor
example : 6 ∣ 4 * 9 ∧ ¬ 6 ∣ 4 ∧ ¬ 6 ∣ 9 := by
  decide

-- 3.4 Mathlib's definition of a prime
example (p : ℕ) :
    p.Prime ↔ 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p :=
  Nat.prime_def

-- 3.6 Euclid's lemma (using Bezout)
theorem euclid_lemma (p a b : ℕ) (hp : p.Prime)
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  right
  have hcop : Nat.gcd p a = 1 :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr ha
  -- Bezout's identity (as bezout in Ch. 2)
  have hxy := Nat.gcd_eq_gcd_ab p a
  rw [hcop, Nat.cast_one] at hxy
  set x := Nat.gcdA p a
  set y := Nat.gcdB p a
  have h' : (p : ℤ) ∣ a * b := by exact_mod_cast h
  have key : (b : ℤ) = p * (b * x) + a * b * y := by
    linear_combination (b : ℤ) * hxy
  have : (p : ℤ) ∣ b := by
    rw [key]
    exact dvd_add (dvd_mul_right _ _)
      (dvd_mul_of_dvd_left h' _)
  exact_mod_cast this

-- 3.8 The two kinds of "prime" agree
example (p : ℕ) : p.Prime ↔ Prime p :=
  Nat.prime_iff

example (p : ℕ) : Prime p ↔
    p ≠ 0 ∧ ¬ IsUnit p ∧
      ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b := by
  rfl

-- 3.7 Mathlib's answer
example (p a b : ℕ) (hp : p.Prime) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b :=
  hp.dvd_mul.mp h

end Ch03
