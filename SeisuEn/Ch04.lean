import Mathlib

/-! Chapter 4  Unique Factorization -/

namespace Ch04

-- 4.1 The world of numbers that are 1 mod 4
def HPrime (n : ℕ) : Prop :=
  n % 4 = 1 ∧ n ≠ 1 ∧
    ∀ m ∈ Finset.range (n + 1),
      m % 4 = 1 → m ∣ n → m = 1 ∨ m = n

instance (n : ℕ) : Decidable (HPrime n) := by
  unfold HPrime
  infer_instance

example : HPrime 9 ∧ HPrime 21 ∧ HPrime 49 := by
  decide

example : 9 * 49 = 441 ∧ 21 * 21 = 441 := by
  decide

-- 4.3 In this world, Euclid's lemma breaks
example : 21 ∣ 9 * 49 ∧ ¬ 21 ∣ 9 ∧ ¬ 21 ∣ 49 := by
  decide

-- 4.6 A prime dividing a product of primes
theorem mem_of_dvd_prod (p : ℕ) (hp : p.Prime) :
    ∀ l : List ℕ, (∀ q ∈ l, q.Prime) →
      p ∣ l.prod → p ∈ l := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [List.prod_nil, Nat.dvd_one] at h
    exact absurd h hp.one_lt.ne'
  | cons q l ih =>
    intro hl h
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hq | hrest
    · have hq' : q.Prime := hl q (by simp)
      have : p = q :=
        (Nat.prime_dvd_prime_iff_eq hp hq').mp hq
      simp [this]
    · have := ih
        (fun r hr ↦ hl r (by simp [hr])) hrest
      simp [this]

-- 4.7 Factorization is unique up to order
-- continued: paste below mem_of_dvd_prod above
theorem factor_unique :
    ∀ l₁ l₂ : List ℕ, (∀ p ∈ l₁, p.Prime) →
      (∀ q ∈ l₂, q.Prime) →
      l₁.prod = l₂.prod → l₁.Perm l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ h₂ h
    cases l₂ with
    | nil => rfl
    | cons q l₂ =>
      have hq : q ∣ 1 := by
        rw [List.prod_nil] at h
        rw [h, List.prod_cons]
        exact dvd_mul_right q _
      exact absurd (Nat.dvd_one.mp hq)
        (h₂ q (by simp)).one_lt.ne'
  | cons p l₁ ih =>
    intro l₂ h₁ h₂ h
    have hp : p.Prime := h₁ p (by simp)
    have hmem : p ∈ l₂ := by
      apply mem_of_dvd_prod p hp l₂ h₂
      rw [← h, List.prod_cons]
      exact dvd_mul_right p _
    have hperm := List.perm_cons_erase hmem
    have hprod : l₁.prod = (l₂.erase p).prod := by
      rw [hperm.prod_eq, List.prod_cons,
        List.prod_cons] at h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    have := ih (l₂.erase p)
      (fun q hq ↦ h₁ q (by simp [hq]))
      (fun q hq ↦ h₂ q (List.mem_of_mem_erase hq))
      hprod
    exact (this.cons p).trans hperm.symm

-- 4.8 Mathlib's answer
example (n : ℕ) (l : List ℕ) (h₁ : l.prod = n)
    (h₂ : ∀ p ∈ l, p.Prime) :
    l.Perm n.primeFactorsList :=
  Nat.primeFactorsList_unique h₁ h₂

#eval Nat.primeFactorsList 441

end Ch04
