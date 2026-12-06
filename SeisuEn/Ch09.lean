import Mathlib

/-! Chapter 9  The Chinese Remainder Theorem -/

namespace Ch09

-- 9.1 Leaves 2 when divided by 3, 3 by 5,
--     and 2 by 7
example : 23 % 3 = 2 ∧ 23 % 5 = 3 ∧ 23 % 7 = 2 := by
  decide

#eval (List.range 105).filter
  (fun x ↦ x % 3 = 2 ∧ x % 5 = 3 ∧ x % 7 = 2)

-- 9.5 Building a solution
theorem crt_exists (m n a b : ℤ) (h : IsCoprime m n) :
    ∃ x, x ≡ a [ZMOD m] ∧ x ≡ b [ZMOD n] := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨a * v * n + b * u * m, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨(a - b) * u,
      by linear_combination (-a) * huv⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨(b - a) * v,
      by linear_combination (-b) * huv⟩

-- 9.6 The solution is unique mod mn
theorem crt_unique (m n x y : ℤ) (h : IsCoprime m n)
    (hm : x ≡ y [ZMOD m]) (hn : x ≡ y [ZMOD n]) :
    x ≡ y [ZMOD m * n] := by
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨j, hj⟩ := hm
  obtain ⟨k, hk⟩ := hn
  refine ⟨u * k + v * j, ?_⟩
  linear_combination -(y - x) * huv + u * m * hk
    + v * n * hj

-- 9.6 Not coprime: not unique
example : (0 : ℤ) ≡ 12 [ZMOD 4] ∧
    (0 : ℤ) ≡ 12 [ZMOD 6] ∧
    ¬ (0 : ℤ) ≡ 12 [ZMOD 24] := by
  decide

-- 9.7 Mathlib's answer
example (m n : ℕ) (h : m.Coprime n) :
    ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h

/-! Column  What Year Is Jordan in College? -/

-- Leap years
def isLeap (y : ℕ) : Bool :=
  y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

-- Day of the week (0 is Sunday, 3 is Wednesday)
def weekday (y m d : ℕ) : ℕ :=
  let t := [0, 3, 2, 5, 0, 3, 5, 1, 4, 6, 2, 4]
  let y := if m < 3 then y - 1 else y
  (y + y / 4 - y / 100 + y / 400 + t[m - 1]! + d) % 7

#eval weekday 2000 1 1
#eval [isLeap 1900, isLeap 2000, isLeap 2024]

-- continued: paste below isLeap and weekday above
def fits (y : ℕ) : Bool :=
  weekday (y - 1) 5 13 == 3 &&
    weekday (y - 1) 10 21 == 3 &&
    weekday y 4 21 == 3 && y % 4 == 0

#eval (List.range' 1896 604).filter fits

example :
    (List.range' 1896 604).filter fits = [2100] := by
  decide +kernel

end Ch09
