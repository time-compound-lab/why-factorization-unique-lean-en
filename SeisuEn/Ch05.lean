import Mathlib

/-! Chapter 5  Can We Compute with ≡ Like = ? -/

namespace Ch05

-- 5.1 The definition of congruence
example (n a b : ℤ) : a ≡ b [ZMOD n] ↔ n ∣ b - a :=
  Int.modEq_iff_dvd

-- 5.3 Addition is preserved
theorem add_cong (n a b c d : ℤ) (h₁ : a ≡ b [ZMOD n])
    (h₂ : c ≡ d [ZMOD n]) : a + c ≡ b + d [ZMOD n] := by
  rw [Int.modEq_iff_dvd] at *
  have : b + d - (a + c) = (b - a) + (d - c) := by ring
  rw [this]
  exact dvd_add h₁ h₂

-- 5.4 So is multiplication (add and subtract)
theorem mul_cong (n a b c d : ℤ)
    (h₁ : a ≡ b [ZMOD n]) (h₂ : c ≡ d [ZMOD n]) :
    a * c ≡ b * d [ZMOD n] := by
  rw [Int.modEq_iff_dvd] at *
  have : b * d - a * c =
      b * (d - c) + (b - a) * c := by
    ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right h₂ _)
    (dvd_mul_of_dvd_left h₁ _)

-- 5.5 Division fails
example :
    2 * 3 ≡ 2 * 1 [ZMOD 4] ∧ ¬ 3 ≡ 1 [ZMOD 4] := by
  decide

-- 5.7 Coprime: we may divide
theorem cancel (n a b c : ℤ) (hc : IsCoprime c n)
    (h : c * a ≡ c * b [ZMOD n]) :
    a ≡ b [ZMOD n] := by
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨u, v, huv⟩ := hc
  have key : b - a =
      u * (c * b - c * a) + n * (v * (b - a)) := by
    linear_combination (a - b) * huv
  rw [key]
  exact dvd_add (dvd_mul_of_dvd_right h _)
    (dvd_mul_right _ _)

-- 5.8 Mathlib: divide the modulus by the gcd too
example (m a b c : ℤ) (hm : 0 < m)
    (h : c * a ≡ c * b [ZMOD m]) :
    a ≡ b [ZMOD m / Int.gcd m c] :=
  Int.ModEq.cancel_left_div_gcd hm h

end Ch05
