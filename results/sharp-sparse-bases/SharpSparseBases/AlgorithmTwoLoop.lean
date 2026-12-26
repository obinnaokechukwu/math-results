module
public import SharpSparseBases.AlgorithmTwoSelect
import Mathlib.Tactic

/-! # Deterministic complete two-factor sample via actual conditional score.
The loop appends one selected draw while updating its column count. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {N : ℕ}

def selectedCountWord (rows : List (Fin N→ColumnKind))
    (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (weight : ℚ) (k : ℕ) :
    (l : ℕ)→(Fin N→ℕ)→Option (Fin l→Fin N)
  | 0,_=>some (fun i=>Fin.elim0 i)
  | l+1,f=>do
    let j ← chooseCountStep rows pairs weight l k f
    let w ← selectedCountWord rows pairs weight k l (bumpCount f j)
    pure (Fin.cons j w)

theorem coeffCountScore_zero (hN : 0<N) (rows : List (Fin N→ColumnKind))
    (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (weight : ℚ) (k : ℕ) (f : Fin N→ℕ) :
    coeffCountScore rows pairs weight 0 k f = completedCountScore rows pairs weight k f := by
  rw [coeffCountScore_mean hN]
  have h (w : Fin 0→Fin N) : occurrenceCount w = fun _=>0 := by
    funext i
    simp [occurrenceCount]
  simp [h]

theorem selectedCountWord_preserves (hN : 0<N) (rows : List (Fin N→ColumnKind))
    (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (weight : ℚ) (k l : ℕ) (f : Fin N→ℕ) :
    ∃ w, selectedCountWord rows pairs weight k l f=some w ∧
      coeffCountScore rows pairs weight l k f ≤
      completedCountScore rows pairs weight k (fun i=>f i+occurrenceCount w i) := by
  induction l generalizing f with
  | zero=>
    refine ⟨fun i=>Fin.elim0 i,rfl,?_⟩
    rw [coeffCountScore_zero hN]
    have h (i : Fin N) : occurrenceCount (fun j : Fin 0=>Fin.elim0 j) i=0 := by simp [occurrenceCount]
    simp [h]
  | succ l ih=>
    obtain ⟨j,hj,hscore⟩:=chooseCountStep_preserves hN rows pairs weight l k f
    obtain ⟨w,hw,hle⟩:=ih (bumpCount f j)
    refine ⟨Fin.cons j w,?_,?_⟩
    · simp [selectedCountWord,hj,hw]
    · apply hscore.trans
      convert hle using 1
      congr 1
      funext i
      rw [occurrenceCount_cons]
      unfold bumpCount
      omega

end SharpSparseBases.Algorithm
