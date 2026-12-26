module

public import NormalizedCanonicalDyadicPrefix
public import CanonicalTaggedEnergy

@[expose] public section

namespace TwoTapes.Schedule

/-- Abstract canonical prefix accounting with local, distinct energy tags. -/
theorem normalizedCanonicalTaggedDyadicPrefix {ι : Type} :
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
          (tag : ℕ → ι → Σ _ : ℕ, ℕ) (sample : ℕ → ℕ → Fin k → ℝ)
          (failed : ℕ → ι → Bool) (energy : ℕ → ι → ℝ) (Λ₀ : ℝ),
          0 ≤ Λ₀ → 2 ^ S ≤ T →
          (∀ j : ℕ, J ≤ j → j ≤ S → ∀ i ∈ nodes j,
            level j i < H j ∧ 0 ≤ energy j i) →
          (∀ j : ℕ, J ≤ j → j ≤ S →
            let rows (h : ℕ) := (2 : ℕ) ^ (j - s j h)
            let width (h : ℕ) := (2 : ℕ) ^ s j h
            let D (w q : ℕ) (i : Fin k) : ℝ :=
              (Finset.range w).sum (fun t => sample j (q * w + t) i)
            let d (h q r : ℕ) (i : Fin k) : ℝ :=
              D (width (h + 1)) (q * arity (s j h) + r) i
            let μ (h q : ℕ) (i : Fin k) : ℝ :=
              (Finset.range (arity (s j h))).sum (fun r => d h q r i) / (arity (s j h) : ℝ)
            let E (h q : ℕ) : ℝ :=
              ((Finset.range (arity (s j h))).sum (fun r =>
                (Finset.univ : Finset (Fin k)).sum (fun i => (d h q r i - μ h q i) ^ 2))) /
                (width (h + 1) : ℝ)
            Set.InjOn (tag j) (↑(nodes j) : Set ι) ∧
            (∀ t < (2 : ℕ) ^ j, ∀ i : Fin k, (sample j t i) ^ 2 ≤ 1) ∧
            (∀ i ∈ nodes j, (tag j i).1 = level j i ∧
              (tag j i).2 < rows (tag j i).1 ∧
              energy j i ≤ E (tag j i).1 (tag j i).2)) →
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
  obtain ⟨H, hCert, J, hCut, hBound⟩ := normalizedCanonicalDyadicPrefix (ι := ι)
  refine ⟨H, hCert, J, hCut, ?_⟩
  intro S T k cost nodes level tag sample failed energy Λ₀ hΛ hT hMember hTagged hInvoice
  have hEnergy : ∀ j : ℕ, J ≤ j → j ≤ S →
      (nodes j).sum (energy j) ≤ (k : ℝ) * ((2 ^ j : ℕ) : ℝ) := by
    intro j hjJ hjS
    have tagged := hTagged j hjJ hjS
    -- Here the energy estimate covers the entire epoch of length 2^j.
    have hNoTail : ∀ t : ℕ, (2 : ℕ) ^ j ≤ t → t < (2 : ℕ) ^ j →
        ∀ i : Fin k, sample j t i = 0 := by
      intro t ht hlt _
      exact False.elim ((Nat.not_lt_of_ge ht) hlt)
    refine canonicalTaggedEnergy_le (nodes j) (tag j) (energy j) j k ((2 : ℕ) ^ j)
      (H j) (sample j) (Nat.le_refl _) tagged.2.1 hNoTail tagged.1
      (hCert j).2.2.1 (fun h hh => ((hCert j).2.2.2.1 h hh).1) ?_
    intro i hi
    have hiTag := tagged.2.2 i hi
    have hiLevel : (tag j i).1 < H j := by
      rw [hiTag.1]
      exact (hMember j hjJ hjS i hi).1
    exact ⟨hiLevel, hiTag.2.1, hiTag.2.2⟩
  exact hBound S T k cost nodes level failed energy Λ₀ hΛ hT hMember hEnergy hInvoice

end TwoTapes.Schedule
