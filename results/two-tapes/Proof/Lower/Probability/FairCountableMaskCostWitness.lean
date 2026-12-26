module

public import FairPrefixCompact
public import FairFiniteMaskCoverCost

@[expose] public section

namespace FairPrefixMasks

/-- A countable cover by actual finite masks contains an initial finite
cover; the finite normalized numerator already pays the target mass.
This is a discrete premeasure lower bound, not an assumed law. -/
theorem countable_mask_cover_has_finite_cost_witness {n : Nat} (m : Mask n)
    (depth : Nat → Nat) (p : (i : Nat) → Mask (depth i))
    (cover : ∀ x : Nat → Bool, eval m x 0 = true → ∃ i, eval (p i) x 0 = true) :
    ∃ N, (∀ x : Nat → Bool, eval m x 0 = true → ∃ i < N, eval (p i) x 0 = true) ∧
      let D := boundedCoverDepth depth n N
      count m * 2^(D-n) ≤ (List.ofFn (fun i : Fin N =>
        count (p i) * 2^(D-depth i))).sum := by
  obtain ⟨N, finite⟩ := FairPrefixCompact.depth_local_countable_cover_has_finite_prefix
    (fun x => eval m x 0 = true)
    (fun i x => eval (p i) x 0 = true) n depth
    (fun x y h => by
      have eq := eval_congr m x y 0 (fun j hj => by simpa only [Nat.zero_add] using h j hj)
      rw [eq])
    (fun i x y h => by
      have eq := eval_congr (p i) x y 0 (fun j hj => by simpa only [Nat.zero_add] using h j hj)
      rw [eq])
    cover
  exact ⟨N, finite, count_le_finite_common_depth_cost m depth p N finite⟩

end FairPrefixMasks
