module
public import SharpSparseBases.AlgorithmPivotCandidate
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

private theorem pivot_flat_length {A B:Type*} (xs:List A) (f:A→List B) (K:ℕ)
    (h:∀ a∈xs,(f a).length≤K) : (xs.flatMap f).length≤xs.length*K := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul]
    simpa [Nat.add_comm] using Nat.add_le_add (h a (by simp)) (ih (fun x hx=>h x (by simp [hx])))

theorem pivotTrials_length_bound {d R N C:ℕ} {Z : Fin d→Type} [∀ i,DecidableEq (Z i)]
    (order:∀i,List (Z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (costMid:Fin d→ℚ) (costLast:ℚ) :
    (allPivotTrials order E remaining costMid costLast).length≤
      (remaining.card+1)*((∏ i,(order i).length)*(R*(R-1))) := by
  unfold allPivotTrials
  apply le_trans (pivot_flat_length _ _ ((∏ i,(order i).length)*(R*(R-1))) ?_) (by simp)
  intro v hv
  apply le_trans (pivot_flat_length _ _ (R*(R-1)) ?_) (by rw [enumeratePi_length])
  intro z hz
  apply le_trans (pivot_flat_length _ _ (R-1) ?_) (by simp)
  intro p hp
  exact (List.length_filterMap_le _ _).trans_eq (List.length_range)

end SharpSparseBases.Algorithm
