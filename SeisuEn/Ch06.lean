import Mathlib

/-! Chapter 6  ℤ/nℤ -/

namespace Ch06

-- 6.3 Treating congruent numbers as the same
def modSetoid (n : ℤ) : Setoid ℤ where
  r a b := a ≡ b [ZMOD n]
  iseqv := ⟨fun _ ↦ Int.ModEq.refl _,
    fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

def Zn (n : ℤ) : Type := Quotient (modSetoid n)

-- 6.4 Multiplication: independent of representatives
def Zn.mul {n : ℤ} : Zn n → Zn n → Zn n :=
  Quotient.map₂ (· * ·) (by
    intro a b hab c d hcd
    exact Int.ModEq.mul hab hcd)

-- 6.5 Depends on representatives: mod 4 to mod 6
example : ¬ ∀ a b : ℤ,
    a ≡ b [ZMOD 4] → a ≡ b [ZMOD 6] := by
  intro h
  have := h 0 4 (by decide)
  revert this
  decide

-- Halving: mod 4, depends on representatives
example :
    (2 : ℤ) ≡ 6 [ZMOD 4] ∧
    ¬ (1 : ℤ) ≡ 3 [ZMOD 4] := by
  decide

-- 6.6 What we treat as the same is equal
-- continued: paste below Zn above
example (n a b : ℤ) (h : a ≡ b [ZMOD n]) :
    (Quotient.mk (modSetoid n) a : Zn n) =
      Quotient.mk (modSetoid n) b :=
  Quotient.sound h

-- 6.7 Mathlib's ZMod
example : (3 : ZMod 4) * 3 = 1 := by
  decide

example : (6 : ZMod 4) = 2 := by
  decide

example (n : ℕ) (a b : ℤ) :
    (a : ZMod n) = b ↔ a ≡ b [ZMOD n] :=
  ZMod.intCast_eq_intCast_iff a b n

end Ch06
