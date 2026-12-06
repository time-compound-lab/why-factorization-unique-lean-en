import Mathlib

/-! Chapter 13  When −1 Is a Square mod p -/

namespace Ch13

-- 13.1 Solutions of x² ≡ −1 (mod p)
#eval (List.range' 2 20).filter Nat.Prime |>.map
  (fun p ↦ (p, (List.range p).filter
    (fun x ↦ (x ^ 2 + 1) % p = 0)))

example : (5 : ZMod 13) ^ 2 = -1 := by
  decide

example : ∀ x : ZMod 7, x ^ 2 ≠ -1 := by
  decide

-- 13.5 If p ≡ 3 (mod 4), −1 is not a square
theorem mod_four_of_sq (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (x : ZMod p) (hx : x ^ 2 = -1) :
    p % 4 = 1 := by
  have h2 : 2 < p := by
    have := hp.out.two_le
    omega
  have : Fact (2 < p) := ⟨h2⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : (1 : ZMod p) = 0 := by
      linear_combination hx
    exact one_ne_zero this
  have hodd : p % 2 = 1 :=
    Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hf := ZMod.pow_card_sub_one_eq_one hx0
  rw [show p - 1 = 2 * ((p - 1) / 2) by omega,
    pow_mul, hx] at hf
  rcases Nat.even_or_odd ((p - 1) / 2) with
    ⟨k, hk⟩ | ⟨k, hk⟩
  · omega
  · rw [hk, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul] at hf
    exact absurd hf ZMod.neg_one_ne_one

-- 13.6 Mathlib's answer (both directions)
example (p : ℕ) [Fact p.Prime] :
    IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 :=
  ZMod.exists_sq_eq_neg_one_iff

-- 13.7 Building x from Wilson: ((p − 1)/2)!
#eval (List.range' 2 40).filter
  (fun p ↦ p.Prime ∧ p % 4 = 1) |>.map
  (fun p ↦ (p, ((p - 1) / 2).factorial % p))

example : (Nat.factorial 6 : ZMod 13) ^ 2 = -1 := by
  decide

end Ch13
