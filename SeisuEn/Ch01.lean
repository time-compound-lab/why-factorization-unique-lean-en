import Mathlib

/-! Chapter 1  The Remainder of a Division -/

namespace Ch01

-- 1.1 Dividing −7 by 2
#eval (-7 : ℤ) / 2
#eval (-7 : ℤ) % 2

example : (-7 : ℤ) / 2 = -4 ∧ (-7 : ℤ) % 2 = 1 := by
  decide

-- 1.6 Division in C and Java (rounds toward 0)
#eval Int.tdiv (-7) 2
#eval Int.tmod (-7) 2

-- 1.5 Quotient and remainder exist (Mathlib)
example (a b : ℤ) : b * (a / b) + a % b = a :=
  Int.mul_ediv_add_emod a b

example (a b : ℤ) (hb : b ≠ 0) : 0 ≤ a % b :=
  Int.emod_nonneg a hb

example (a b : ℤ) (hb : 0 < b) : a % b < b :=
  Int.emod_lt_of_pos a hb

-- 1.6 Quotient and remainder are unique
theorem div_unique (b q r q' r' : ℤ) (hb : 0 < b)
    (hr : 0 ≤ r ∧ r < b) (hr' : 0 ≤ r' ∧ r' < b)
    (h : b * q + r = b * q' + r') :
    q = q' ∧ r = r' := by
  have key : b * (q - q') = r' - r := by linarith
  have hq : q = q' := by
    rcases lt_trichotomy q q' with hlt | heq | hgt
    · have : q - q' ≤ -1 := by omega
      nlinarith
    · exact heq
    · have : 1 ≤ q - q' := by omega
      nlinarith
  subst hq
  exact ⟨rfl, by linarith⟩

-- 1.7 Lean's / and % are that unique answer
theorem ediv_is_it (a b q r : ℤ) (hb : 0 < b)
    (hr : 0 ≤ r ∧ r < b) (h : a = b * q + r) :
    a / b = q ∧ a % b = r := by
  apply div_unique b (a / b) (a % b) q r hb
  · exact ⟨Int.emod_nonneg a hb.ne',
      Int.emod_lt_of_pos a hb⟩
  · exact hr
  · rw [Int.mul_ediv_add_emod]
    exact h

end Ch01
