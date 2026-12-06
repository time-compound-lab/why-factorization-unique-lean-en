import Mathlib

/-! Introduction -/

namespace Ch00

-- The minimum of Lean
example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  use x + 1
  linarith

example (h : ∃ n : ℕ, 10 < n) : ∃ m : ℕ, 9 < m := by
  obtain ⟨n, hn⟩ := h
  use n
  omega

-- Dividing is a kind of ∃ too
example (a b : ℤ) (h : a ∣ b) : a ∣ 3 * b := by
  obtain ⟨c, hc⟩ := h
  use 3 * c
  rw [hc]
  ring

end Ch00
