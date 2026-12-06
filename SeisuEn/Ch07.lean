import Mathlib

/-! Chapter 7  Inverses -/

namespace Ch07

-- 7.1 Dividing by 3 mod 7
example : (3 : ZMod 7) * 5 = 1 := by
  decide

-- Mod 6, nothing times 2 gives 1
example : ∀ x : ZMod 6, 2 * x ≠ 1 := by
  decide

-- 7.5 An inverse exists exactly when coprime
theorem inv_iff (n a : ℤ) :
    (∃ b, a * b ≡ 1 [ZMOD n]) ↔ IsCoprime a n := by
  constructor
  · rintro ⟨b, hb⟩
    rw [Int.modEq_iff_dvd] at hb
    obtain ⟨k, hk⟩ := hb
    exact ⟨b, k, by linarith⟩
  · rintro ⟨u, v, huv⟩
    refine ⟨u, ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨v, by linarith⟩

-- 7.6 IsCoprime and gcd
example (a n : ℤ) : IsCoprime a n ↔ Int.gcd a n = 1 :=
  Int.isCoprime_iff_gcd_eq_one

-- 7.7 Mod a prime, we can divide by any nonzero
example (p : ℕ) [Fact p.Prime] (a : ZMod p)
    (ha : a ≠ 0) : a * a⁻¹ = 1 :=
  mul_inv_cancel₀ ha

end Ch07
