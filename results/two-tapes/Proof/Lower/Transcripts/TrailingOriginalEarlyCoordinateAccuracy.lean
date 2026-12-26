module

public import TrailingOriginalSelectedWholeError

@[expose] public section

/-! An accurate tuple sequence gives a genuine selected-window match. -/

namespace TwoTapes.StagedDecoder

def coordinateErrorCount {ν : Nat} (got wanted : Fin ν → Bool) : Nat :=
  (List.ofFn fun k => if got k = wanted k then 0 else 1).sum

private theorem sum_fin_pointwise_le {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    (List.ofFn f).sum ≤ (List.ofFn g).sum := by
  induction n with
  | zero => simp [List.ofFn_zero]
  | succ n ih =>
    simp only [List.ofFn_succ, List.sum_cons]
    exact Nat.add_le_add (h 0) (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

/-- One wrong coordinate is a real tuple error. No independence of
coordinates or simultaneous multiple simulation successes is assumed. -/
theorem selected_coordinate_errors_le_tuple_errors {ν κ : Nat}
    (got wanted : Fin ν → Fin κ → Bool) (i : Fin κ) :
    coordinateErrorCount (fun k => got k i) (fun k => wanted k i) ≤ tupleErrorCount got wanted := by
  classical
  unfold coordinateErrorCount tupleErrorCount
  apply sum_fin_pointwise_le
  intro k
  by_cases h : got k = wanted k
  · have hi := congrFun h i
    simp [h, hi]
  · by_cases hi : got k i = wanted k i <;> simp [h, hi]

end TwoTapes.StagedDecoder
