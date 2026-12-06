import Mathlib

/-! Chapter 10  Euler's Theorem and RSA -/

namespace Ch10

-- 10.2 Marcus's exercise: n = 33, e = 3, d = 7
#eval (3 * 7) % ((3 - 1) * (11 - 1))
#eval [2, 3, 6, 11].map (fun m ↦ m ^ 3 % 33)
#eval [8, 27, 18, 11].map (fun c ↦ c ^ 7 % 33)

-- 10.4 Euler doesn't apply, yet m comes back
#eval (2 ^ 20 % 33, 11 ^ 20 % 33)
#eval (List.range 33).all (fun m ↦ m ^ 21 % 33 == m)

-- 10.4 With the same prime twice, it fails
#eval (3 ^ 5 % 9, 6 ^ 5 % 9)

-- 10.5 Mod p, m comes back, zero or not
theorem pow_mod_p (p : ℕ) [Fact p.Prime] (m : ZMod p)
    (k : ℕ) : m ^ (k * (p - 1) + 1) = m := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [pow_succ, pow_mul',
      ZMod.pow_card_sub_one_eq_one hm, one_pow,
      one_mul]

-- 10.6 Decrypting gives back the message
-- continued: paste below pow_mod_p above
theorem rsa (p q : ℕ) [hp : Fact p.Prime]
    [hq : Fact q.Prime] (hpq : p ≠ q) (m e d k : ℕ)
    (hed : e * d = k * ((p - 1) * (q - 1)) + 1) :
    (m : ℤ) ^ (e * d) ≡ m [ZMOD p * q] := by
  have h₁ : (m : ℤ) ^ (e * d) ≡ m [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [hed, show k * ((p - 1) * (q - 1)) =
      k * (q - 1) * (p - 1) by ring]
    exact pow_mod_p p _ _
  have h₂ : (m : ℤ) ^ (e * d) ≡ m [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [hed, show k * ((p - 1) * (q - 1)) =
      k * (p - 1) * (q - 1) by ring]
    exact pow_mod_p q _ _
  have hcop : IsCoprime (p : ℤ) q :=
    Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_primes hp.out hq.out).mpr hpq)
  -- crt_unique from Ch. 9 (mul_dvd in Mathlib)
  rw [Int.modEq_iff_dvd] at *
  exact hcop.mul_dvd h₁ h₂

-- 10.7 Euler's theorem (Mathlib)
example (n : ℕ) (x : (ZMod n)ˣ) : x ^ n.totient = 1 :=
  ZMod.pow_totient x

example : Nat.totient 33 = 20 := by
  decide

end Ch10
