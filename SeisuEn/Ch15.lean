import Mathlib

/-! Chapter 15  The Two-Squares Theorem -/

namespace Ch15

-- 15.1 Primes that are a sum of two squares
#eval (List.range 60).filter Nat.Prime |>.map
  (fun p ↦ (p, p % 4, (List.range 8).filterMap
    (fun a ↦ (List.range 8).find?
      (fun b ↦ a ≤ b ∧ a ^ 2 + b ^ 2 = p)
      |>.map (fun b ↦ (a, b)))))

example : 13 = 2 ^ 2 + 3 ^ 2 := by
  norm_num

-- 15.3 p ≡ 3 (mod 4) is not a sum of two squares
example : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by
  decide

open GaussianInt

-- 15.5 If p ∣ x² + 1, p is not prime in ℤ[i]
theorem not_prime_gauss (p : ℕ) (hp : 1 < p) (x : ℤ)
    (hx : (p : ℤ) ∣ x ^ 2 + 1) :
    ¬ Prime (p : GaussianInt) := by
  intro hpr
  obtain ⟨k, hk⟩ := hx
  have h : (p : GaussianInt) ∣ ⟨x, 1⟩ * ⟨x, -1⟩ := by
    refine ⟨k, ?_⟩
    apply Zsqrtd.ext
    · simp
      linear_combination hk
    · simp
  have h1 : ¬ (p : ℤ) ∣ 1 := by
    intro hd
    have : p ∣ 1 := by exact_mod_cast hd
    have := Nat.le_of_dvd one_pos this
    omega
  rcases hpr.dvd_or_dvd h with ⟨c, hc⟩ | ⟨c, hc⟩
  · have := congrArg Zsqrtd.im hc
    simp at this
    exact h1 ⟨c.im, this⟩
  · have := congrArg Zsqrtd.im hc
    simp at this
    exact h1 ⟨-c.im, by linarith⟩

-- 15.6 The two-squares theorem
-- continued: paste below not_prime_gauss above
theorem two_squares (p : ℕ) [hp : Fact p.Prime]
    (hp1 : p % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  -- Ch. 13: −1 is a square mod p
  obtain ⟨y, hy⟩ :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr
      (by omega)
  have hx : (p : ℤ) ∣ (y.val : ℤ) ^ 2 + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination -hy
  -- Ch. 14: in ℤ[i], irreducible means prime
  have hirr : ¬ Irreducible (p : GaussianInt) := by
    rw [irreducible_iff_prime]
    exact not_prime_gauss p hp.out.one_lt _ hx
  exact sq_add_sq_of_nat_prime_of_not_irreducible
    p hirr

-- 15.8 Mathlib's answer
example (p : ℕ) [Fact p.Prime] (hp : p % 4 ≠ 3) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p :=
  Nat.Prime.sq_add_sq hp

-- Column: Zagier's one-sentence proof, p = 13
def triples (p : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range p).flatMap fun x ↦
    (List.range p).flatMap fun y ↦
      (List.range p).filterMap fun z ↦
        if 0 < y ∧ 0 < z ∧ x ^ 2 + 4 * y * z = p
        then some (x, y, z) else none

def zagier : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (x, y, z) =>
    if x + z < y then (x + 2 * z, z, y - x - z)
    else if x < 2 * y then (2 * y - x, y, x + z - y)
    else (x - 2 * y, x + z - y, y)

#eval triples 13
#eval (triples 13).map zagier
#eval (triples 29).length

end Ch15
