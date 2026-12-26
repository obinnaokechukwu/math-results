module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import TwoTapes.Schedule
public import EventualInternalDepthNat
public import NormalizedEpochAccounting
public import NormalizedDyadicEpochPrefix

@[expose] public section

namespace TwoTapes.Schedule

/-- Combine paid whole dyadic epochs with the common schedule inside
each epoch. The abstract invoices and energy bounds are premises. -/
theorem normalizedScheduledDyadicPrefix {ι : Type*} :
    ∃ J : ℕ, 2 ^ 25 ≤ J ∧
      ∀ (S T k : ℕ) (cost H : ℕ → ℕ) (s : ℕ → ℕ → ℕ)
        (nodes : ℕ → Finset ι) (level : ℕ → ι → ℕ)
        (failed : ℕ → ι → Bool) (energy : ℕ → ι → ℝ) (Λ₀ : ℝ),
        0 ≤ Λ₀ → 2 ^ S ≤ T →
        (∀ j : ℕ, J ≤ j → j ≤ S →
          s j 0 = j ∧ s j (H j) = 0 ∧
            (∀ l : ℕ, l < H j →
              0 < s j l ∧ s j (l + 1) + decrement (s j l) = s j l)) →
        (∀ j : ℕ, J ≤ j → j ≤ S → ∀ i ∈ nodes j,
          level j i < H j ∧ 0 ≤ energy j i) →
        (∀ j : ℕ, J ≤ j → j ≤ S →
          (nodes j).sum (energy j) ≤ (k : ℝ) * ((2 ^ j : ℕ) : ℝ)) →
        (∀ j : ℕ, J ≤ j → j ≤ S →
          let e (i : ι) : ℕ := s j (level j i)
          let b (i : ι) : ℕ := arity (e i)
          let L (i : ι) : ℕ := 2 ^ e i
          let debit (i : ι) : ℝ := ((b i * L i : ℕ) : ℝ)
          (∀ i ∈ nodes j, failed j i = true →
            debit i ≤ ((b i ^ 4 : ℕ) : ℝ) * energy j i) ∧
          (cost j : ℝ) ≤ Λ₀ *
            (((2 ^ j : ℕ) : ℝ) * ((H j : ℝ) + 2) +
              (nodes j).sum (fun i => if failed j i then debit i else 0))) →
        (Nat.log 2 S : ℝ) * (Finset.range (S + 1)).sum (fun j => (cost j : ℝ)) ≤
          (Nat.log 2 S : ℝ) *
              (Finset.range (S + 1)).sum (fun j => if j < J then (cost j : ℝ) else 0) +
            2 * (Λ₀ * (14 + 256 * (k : ℝ))) * (T : ℝ) * (S : ℝ) := by
  obtain ⟨S₀, _, hDepth⟩ := eventualInternalDepthNat
  let J : ℕ := max (2 ^ 25) S₀
  have hCut : 2 ^ 25 ≤ J := Nat.le_max_left _ _
  refine ⟨J, hCut, ?_⟩
  intro S T k cost H s nodes level failed energy Λ₀ hΛ hT
    hSchedule hMember hEnergy hInvoice
  apply normalizedDyadicEpochPrefix S T J k cost Λ₀ hΛ hT
  intro j hjJ hjS
  obtain ⟨hStart, hEnd, hStep⟩ := hSchedule j hjJ hjS
  have jDeep : S₀ ≤ j := (Nat.le_max_right (2 ^ 25) S₀).trans hjJ
  have hHeight : (Nat.log 2 j + 1) * H j ≤ 12 * j := by
    rw [Nat.mul_comm (Nat.log 2 j + 1) (H j)]
    exact hDepth j (H j) (s j) jDeep hStart hEnd hStep
  -- Each internal node uses an exponent on this same descending chain.
  have below : ∀ l : ℕ, l ≤ H j → s j l ≤ j := by
    intro l
    induction l with
    | zero =>
      intro _
      exact Nat.le_of_eq hStart
    | succ l ih =>
      intro hl
      have hBefore : l < H j := Nat.lt_of_succ_le hl
      have hFall : s j (l + 1) ≤ s j l := calc
        _ ≤ s j (l + 1) + decrement (s j l) := Nat.le_add_right _ _
        _ = s j l := (hStep l hBefore).2
      exact hFall.trans (ih (Nat.le_of_lt hBefore))
  let e (i : ι) : ℕ := s j (level j i)
  let L (i : ι) : ℕ := 2 ^ e i
  have hExponent : ∀ i ∈ nodes j, e i ≤ j := by
    intro i hi
    exact below (level j i) (Nat.le_of_lt (hMember j hjJ hjS i hi).1)
  have hNonneg : ∀ i ∈ nodes j, 0 ≤ energy j i := by
    intro i hi
    exact (hMember j hjJ hjS i hi).2
  have hPaid := hInvoice j hjJ hjS
  exact TwoTapes.normalizedEpochAccounting j (2 ^ j) (H j) k (cost j) Λ₀
    (nodes j) e L (failed j) (energy j)
    (hCut.trans hjJ) hHeight hΛ hExponent hNonneg (hEnergy j hjJ hjS)
    hPaid.1 hPaid.2

end TwoTapes.Schedule
