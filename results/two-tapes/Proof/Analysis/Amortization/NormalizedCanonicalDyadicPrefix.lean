module

public import CanonicalFiniteDyadicSchedule
public import NormalizedScheduledDyadicPrefix

@[expose] public section

namespace TwoTapes.Schedule

/-- Fix the canonical schedule and its finite census before charging any
epoch. The cost conclusion still requires the abstract invoices and energies. -/
theorem normalizedCanonicalDyadicPrefix {ι : Type*} :
    let s (j : ℕ) : ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ) j (fun _ x => x - decrement x)
    ∃ H : ℕ → ℕ,
      (∀ j : ℕ, H j ≤ j ∧ s j 0 = j ∧ s j (H j) = 0 ∧
        (∀ l : ℕ, l < H j →
          0 < s j l ∧ s j (l + 1) + decrement (s j l) = s j l) ∧
        (∀ l : ℕ, l ≤ H j →
          (2 : ℕ) ^ (j - s j l) * 2 ^ (s j l) = 2 ^ j) ∧
        (∀ l : ℕ, l < H j →
          (2 : ℕ) ^ (j - s j (l + 1)) = 2 ^ (j - s j l) * arity (s j l)) ∧
        (2 : ℕ) ^ (j - s j (H j)) = 2 ^ j) ∧
      (∃ J : ℕ, 2 ^ 25 ≤ J ∧
        ∀ (S T k : ℕ) (cost : ℕ → ℕ)
          (nodes : ℕ → Finset ι) (level : ℕ → ι → ℕ)
          (failed : ℕ → ι → Bool) (energy : ℕ → ι → ℝ) (Λ₀ : ℝ),
          0 ≤ Λ₀ → 2 ^ S ≤ T →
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
              2 * (Λ₀ * (14 + 256 * (k : ℝ))) * (T : ℝ) * (S : ℝ)) := by
  let s (j : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) j (fun _ x => x - decrement x)
  let H (j : ℕ) : ℕ := Classical.choose (canonicalFiniteDyadicSchedule j)
  have hCert (j : ℕ) := Classical.choose_spec (canonicalFiniteDyadicSchedule j)
  refine ⟨H, hCert, ?_⟩
  obtain ⟨J, hJ, hBound⟩ := normalizedScheduledDyadicPrefix (ι := ι)
  refine ⟨J, hJ, ?_⟩
  intro S T k cost nodes level failed energy Λ₀ hΛ hT hMember hEnergy hInvoice
  exact hBound S T k cost H s nodes level failed energy Λ₀ hΛ hT
    (fun j _ _ => ⟨(hCert j).2.1, (hCert j).2.2.1, (hCert j).2.2.2.1⟩)
    hMember hEnergy hInvoice

end TwoTapes.Schedule
