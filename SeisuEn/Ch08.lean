import Mathlib

/-! Chapter 8  Fermat's Little Theorem -/

namespace Ch08

-- 8.1 Times 3 rearranges 1 to 6 (mod 7)
#eval (List.range' 1 6).map (fun x ↦ 3 * x % 7)

-- Times 2 does not rearrange (mod 6)
#eval (List.range' 1 5).map (fun x ↦ 2 * x % 6)

example : (3 : ZMod 7) ^ 6 = 1 := by
  decide

-- 8.6 It's just a rearrangement
theorem fermat (p : ℕ) [Fact p.Prime]
    (a : (ZMod p)ˣ) :
    a ^ (p - 1) = 1 := by
  have hinj : Function.Injective (fun x ↦ a * x) :=
    mul_right_injective a
  have hperm : ∏ x : (ZMod p)ˣ, a * x =
      ∏ x : (ZMod p)ˣ, x :=
    Fintype.prod_bijective (fun x ↦ a * x)
      hinj.bijective_of_finite _ _ (fun _ ↦ rfl)
  rw [Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ZMod.card_units p] at hperm
  exact mul_eq_right.mp hperm

-- 8.7 Mathlib's answer
example (p : ℕ) [Fact p.Prime] (a : ZMod p)
    (ha : a ≠ 0) : a ^ (p - 1) = 1 :=
  ZMod.pow_card_sub_one_eq_one ha

example : (3 : ZMod 7) ^ 6 = 1 := by
  decide

-- 8.8 Without a prime, it can fail
example : (2 : ZMod 9) ^ 8 ≠ 1 := by
  decide

-- A composite that slips past Fermat's test
example :
    561 = 3 * 11 * 17 ∧ (2 : ZMod 561) ^ 560 = 1 := by
  decide +kernel

end Ch08
