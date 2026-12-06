import Mathlib

/-! Chapter 14  The Gaussian Integers -/

namespace Ch14

-- 14.1 In ℤ[i], 5 splits
example : (5 : GaussianInt) = ⟨2, 1⟩ * ⟨2, -1⟩ := by
  decide

example : (3 : GaussianInt) = ⟨3, 0⟩ ∧
    (⟨1, 2⟩ : GaussianInt) * ⟨1, -2⟩ = 5 := by
  decide

-- 14.3 The norm preserves multiplication
example (z : GaussianInt) :
    z.norm = z.re * z.re + z.im * z.im := by
  simp [Zsqrtd.norm_def]

example (z w : GaussianInt) :
    (z * w).norm = z.norm * w.norm :=
  Zsqrtd.norm_mul z w

-- 14.4 The remainder has smaller norm
example (x y : GaussianInt) (hy : y ≠ 0) :
    (x % y).norm < y.norm :=
  GaussianInt.norm_mod_lt x hy

-- 14.5 So factorization is unique in ℤ[i] too
example : EuclideanDomain GaussianInt := inferInstance

example : UniqueFactorizationMonoid GaussianInt :=
  inferInstance

-- 14.6 In ℤ[√−5], 6 factors in two ways
example : (6 : ℤ√(-5)) = 2 * 3 ∧
    (6 : ℤ√(-5)) = ⟨1, 1⟩ * ⟨1, -1⟩ := by
  decide

-- 14.7 2 does not divide 1 + √−5
example : ¬ (2 : ℤ√(-5)) ∣ ⟨1, 1⟩ := by
  rintro ⟨c, hc⟩
  have h := congrArg Zsqrtd.re hc
  simp at h
  omega

-- 14.8 2 cannot be split further
theorem norm_ne_two (z : ℤ√(-5)) : z.norm ≠ 2 := by
  intro hz
  simp [Zsqrtd.norm_def] at hz
  have hb : z.im = 0 := by
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  rw [hb] at hz
  have : z.re ≤ 1 := by nlinarith
  have : -1 ≤ z.re := by nlinarith
  interval_cases z.re <;> omega

-- continued: paste below norm_ne_two above
theorem two_irreducible :
    Irreducible (2 : ℤ√(-5)) := by
  have h4 : (2 : ℤ√(-5)).norm = 4 := by
    simp [Zsqrtd.norm_def]
  have hu : ∀ z : ℤ√(-5), z.norm = 1 → IsUnit z :=
    fun z h ↦
      (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mp h
  refine ⟨fun h ↦ ?_, fun x y hxy ↦ ?_⟩
  · have :=
      (Zsqrtd.norm_eq_one_iff' (by norm_num) 2).mpr h
    omega
  have hn := congrArg Zsqrtd.norm hxy
  rw [Zsqrtd.norm_mul, h4] at hn
  have hx := Zsqrtd.norm_nonneg (by norm_num) x
  have hy := Zsqrtd.norm_nonneg (by norm_num) y
  have h2x := norm_ne_two x
  have : x.norm ≤ 4 :=
    Int.le_of_dvd (by norm_num) ⟨y.norm, hn⟩
  interval_cases hxn : x.norm
  · omega
  · exact .inl (hu x hxn)
  · omega
  · omega
  · exact .inr (hu y (by omega))

-- 14.9 The remainder does not get smaller
example (q : ℤ√(-5)) : 6 ≤ (⟨1, 1⟩ - 2 * q).norm := by
  have h₁ : 1 ≤ (1 - 2 * q.re) ^ 2 := by
    rcases le_or_gt q.re 0 with h | h <;> nlinarith
  have h₂ : 1 ≤ (1 - 2 * q.im) ^ 2 := by
    rcases le_or_gt q.im 0 with h | h <;> nlinarith
  simp [Zsqrtd.norm_def]
  nlinarith

end Ch14
