module

public import CanonicalDyadicGridEnergyPrefixBound

@[expose] public section

namespace TwoTapes.Schedule

/-- Distinct supplied tags inherit the energy bound on the canonical grid. -/
theorem canonicalTaggedEnergy_le {ι : Type} (nodes : Finset ι)
    (tag : ι → Σ _ : ℕ, ℕ) (energy : ι → ℝ)
    (S k T H : ℕ) (v : ℕ → Fin k → ℝ)
    (hT : T ≤ (2 : ℕ) ^ S)
    (hUnit : ∀ t : ℕ, t < T → ∀ i : Fin k, (v t i) ^ 2 ≤ 1)
    (hTail : ∀ t : ℕ, T ≤ t → t < (2 : ℕ) ^ S → ∀ i : Fin k, v t i = 0)
    (hTag : Set.InjOn tag (↑nodes : Set ι)) :
    let s : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) S (fun _ x => x - decrement x)
    let rows (h : ℕ) := (2 : ℕ) ^ (S - s h)
    let width (h : ℕ) := (2 : ℕ) ^ s h
    let D (w q : ℕ) (i : Fin k) : ℝ :=
      (Finset.range w).sum (fun t => v (q * w + t) i)
    let d (h q r : ℕ) (i : Fin k) : ℝ :=
      D (width (h + 1)) (q * arity (s h) + r) i
    let μ (h q : ℕ) (i : Fin k) : ℝ :=
      (Finset.range (arity (s h))).sum (fun r => d h q r i) / (arity (s h) : ℝ)
    let E (h q : ℕ) : ℝ :=
      ((Finset.range (arity (s h))).sum (fun r =>
        (Finset.univ : Finset (Fin k)).sum (fun i => (d h q r i - μ h q i) ^ 2))) /
        (width (h + 1) : ℝ)
    s H = 0 → (∀ h < H, 0 < s h) →
      (∀ i ∈ nodes, (tag i).1 < H ∧ (tag i).2 < rows (tag i).1 ∧
        energy i ≤ E (tag i).1 (tag i).2) →
      nodes.sum energy ≤ (k : ℝ) * (T : ℝ) := by
  let s : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) S (fun _ x => x - decrement x)
  let rows (h : ℕ) := (2 : ℕ) ^ (S - s h)
  let width (h : ℕ) := (2 : ℕ) ^ s h
  let heads : Finset (Fin k) := Finset.univ
  let D (w q : ℕ) (i : Fin k) : ℝ :=
    (Finset.range w).sum (fun t => v (q * w + t) i)
  let d (h q r : ℕ) (i : Fin k) : ℝ :=
    D (width (h + 1)) (q * arity (s h) + r) i
  let μ (h q : ℕ) (i : Fin k) : ℝ :=
    (Finset.range (arity (s h))).sum (fun r => d h q r i) / (arity (s h) : ℝ)
  let E (h q : ℕ) : ℝ :=
    ((Finset.range (arity (s h))).sum (fun r => heads.sum (fun i => (d h q r i - μ h q i) ^ 2))) /
      (width (h + 1) : ℝ)
  change s H = 0 → (∀ h < H, 0 < s h) →
    (∀ i ∈ nodes, (tag i).1 < H ∧ (tag i).2 < rows (tag i).1 ∧
      energy i ≤ E (tag i).1 (tag i).2) →
    nodes.sum energy ≤ (k : ℝ) * (T : ℝ)
  intro hZero hPositive hValid
  obtain ⟨H₀, _, hZero₀, hPositive₀, hCap⟩ :=
    canonicalDyadicGridEnergy_prefix_le S k T v hT hUnit hTail
  have hSame : H = H₀ := Nat.le_antisymm
    (Nat.le_of_not_gt (fun hlt => (Nat.ne_of_gt (hPositive H₀ hlt)) hZero₀))
    (Nat.le_of_not_gt (fun hlt => (Nat.ne_of_gt (hPositive₀ H hlt)) hZero))
  have hBound : (Finset.range H).sum (fun h => (Finset.range (rows h)).sum (E h)) ≤
      (k : ℝ) * (T : ℝ) := by
    rw [hSame]
    exact hCap
  let allTags : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range H).sigma (fun h => Finset.range (rows h))
  let value (p : Σ _ : ℕ, ℕ) : ℝ := E p.1 p.2
  have hNonneg (p : Σ _ : ℕ, ℕ) : 0 ≤ value p :=
    div_nonneg
      (Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun i _ => sq_nonneg (d p.1 p.2 r i - μ p.1 p.2 i))))
      (Nat.cast_nonneg (width (p.1 + 1)))
  have hSubset : nodes.image tag ⊆ allTags := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have h := hValid i hi
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2.1⟩
  calc
    nodes.sum energy ≤ nodes.sum (fun i => value (tag i)) :=
      Finset.sum_le_sum (fun i hi => (hValid i hi).2.2)
    _ = (nodes.image tag).sum value := (Finset.sum_image (f := value) hTag).symm
    _ ≤ allTags.sum value := Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun p _ _ => hNonneg p)
    _ = (Finset.range H).sum (fun h => (Finset.range (rows h)).sum (E h)) :=
      Finset.sum_sigma (Finset.range H) (fun h => Finset.range (rows h)) value
    _ ≤ (k : ℝ) * (T : ℝ) := hBound

end TwoTapes.Schedule
