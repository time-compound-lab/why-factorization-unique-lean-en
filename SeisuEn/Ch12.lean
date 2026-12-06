import Mathlib

/-! Chapter 12  Infinitely Many Primes 4k+3 -/

namespace Ch12

-- 12.1 Numbers that are 3 mod 4, and their primes
#eval (List.range' 3 8 4).map Nat.primeFactorsList

-- 12.4 A product of numbers that are 1 mod 4
--      is 1 mod 4
example (a b : ℕ) (ha : a % 4 = 1) (hb : b % 4 = 1) :
    a * b % 4 = 1 := by
  rw [Nat.mul_mod, ha, hb]

-- 12.5 A 4k+3 number has a 4k+3 prime factor
theorem exists_prime_three (n : ℕ) (hn : n % 4 = 3) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hp : n.Prime
    · exact ⟨n, hp, dvd_refl n, hn⟩
    obtain ⟨a, ha, ha2, han⟩ :=
      Nat.exists_dvd_of_not_prime2 (by omega) hp
    obtain ⟨b, rfl⟩ := ha
    have hab : a % 4 = 3 ∨ b % 4 = 3 := by
      have h := Nat.mul_mod a b 4
      rw [hn] at h
      have : a % 4 < 4 := Nat.mod_lt a (by norm_num)
      have : b % 4 < 4 := Nat.mod_lt b (by norm_num)
      interval_cases ha4 : a % 4 <;>
        interval_cases hb4 : b % 4 <;> omega
    rcases hab with h3 | h3
    · obtain ⟨p, hp, hpa, hp3⟩ := ih a han h3
      exact ⟨p, hp, dvd_mul_of_dvd_left hpa b, hp3⟩
    · have hb : b < a * b := by
        have : 0 < b := by
          rcases Nat.eq_zero_or_pos b with h | h
          · simp [h] at hn
          · exact h
        nlinarith
      obtain ⟨p, hp, hpb, hp3⟩ := ih b hb h3
      exact ⟨p, hp, dvd_mul_of_dvd_right hpb a, hp3⟩

-- 12.6 There are infinitely many 4k+3 primes
-- continued: paste below exists_prime_three above
theorem infinite_three (N : ℕ) :
    ∃ p, N < p ∧ p.Prime ∧ p % 4 = 3 := by
  have hf := Nat.factorial_pos N
  obtain ⟨p, hp, hdvd, h3⟩ :=
    exists_prime_three (4 * N.factorial - 1)
      (by omega)
  refine ⟨p, ?_, hp, h3⟩
  by_contra hle
  push Not at hle
  have h₁ : p ∣ 4 * N.factorial :=
    dvd_mul_of_dvd_right
      (Nat.dvd_factorial hp.pos hle) 4
  have h₂ : p ∣ 1 := by
    have := Nat.dvd_sub h₁ hdvd
    rwa [show 4 * N.factorial - (4 * N.factorial - 1)
      = 1 by omega] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp h₂)

-- 12.7 The same trick fails for 4k+1
example : 21 % 4 = 1 ∧ 21 = 3 * 7 ∧
    3 % 4 = 3 ∧ 7 % 4 = 3 := by
  decide

-- 12.8 Mathlib: Dirichlet's theorem
example (n : ℕ) :
    ∃ p > n, p.Prime ∧ (p : ZMod 4) = 3 :=
  Nat.forall_exists_prime_gt_and_eq_mod (by decide) n

example (n : ℕ) :
    ∃ p, p.Prime ∧ n < p ∧ p ≡ 1 [MOD 4] :=
  Nat.exists_prime_gt_modEq_one n (by norm_num)

end Ch12
