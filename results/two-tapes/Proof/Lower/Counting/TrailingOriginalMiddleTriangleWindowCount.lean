module

public import BalancedRateWindows
public import FiniteCountAlgebra

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.BalancedRateWindows TwoTapes.WindowList
open scoped BigOperators

/-- The literal middle-child triangle gives disjoint original word
windows. Capacity is the actual bound on each accepted label, not a
claim that any decoder succeeds. The parameter scale is the original
unit multiplied by the number of leaves in this child. -/
theorem original_middle_triangle_windows_disjoint
    {N a scale q : Nat} (before base j : Nat) (lo : a ≤ j) (hi : j < 3 * a)
    (labels : Fin q → Nat) (distinctLabels : Function.Injective labels)
    (legal : ∀ z, let first := labelWindowStart before (4 * a) scale base j (labels z)
      first < N ∧ first + a * scale ≤ N) :
    DisjointWindows (fun z : Fin q =>
      (⟨⟨labelWindowStart before (4 * a) scale base j (labels z), (legal z).1⟩,
        (legal z).2⟩ : WindowStart N (a * scale))) := by
  intro z z' different
  have unequal : labels z ≠ labels z' := fun h => different (distinctLabels h)
  rcases Nat.lt_trichotomy (labels z) (labels z') with h | h | h
  · exact Or.inl (middle_labels_separate_windows before a scale base j (labels z) (labels z') lo hi h)
  · exact False.elim (unequal h)
  · exact Or.inr (middle_labels_separate_windows before a scale base j (labels z') (labels z) lo hi h)

/-- Count the genuine coordinatewise label box on the original parent
label vector. This only takes the product of actual one-coordinate
eligible label populations; it assumes neither independent decoder
success nor uniform bounds on those populations. -/
theorem original_parent_label_box_count
    {κ r : Nat} (accepted : Fin κ → Fin r → Prop) :
    countWhere (fun labels : Fin κ → Fin r => ∀ i, accepted i (labels i)) =
      ∏ i, countWhere (accepted i) := by
  exact countWhere_forall accepted

end TwoTapes.TrailingInput
