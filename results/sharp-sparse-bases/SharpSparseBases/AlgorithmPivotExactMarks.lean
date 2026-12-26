module
public import SharpSparseBases.AlgorithmPivotCandidate
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm
variable {d R N C : ℕ} {Z : Fin d→Type} [∀ i,DecidableEq (Z i)]

/-- The actual pivot trial counts all served marks, not just certified
selected witnesses, because the middle lists are singletons. -/
theorem pivotCandidate_marks_exact (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (F : Finset (GridCell (Fin R) (Fin N) Z)) (z : GridTuple Z) (p : Fin R) (s : ℕ)
    (costMid : Fin d→ℚ) (costLast : ℚ) (t : Trial (Fin C) (GridBox R N Z))
    (ht:pivotCandidate E F z p s costMid costLast=some t) (a:Fin C) :
    a∈t.marks ↔ boxCovers E t.box a := by
  refine ⟨(pivotCandidate_covers _ _ _ _ _ _ _ _ ht).2 a,?_⟩
  simp only [pivotCandidate] at ht
  split at ht
  · simp at ht
  · simp only [Option.some.injEq] at ht
    subst t
    intro ha
    obtain ⟨x,hx,z',hz,y,hy,he⟩:=ha
    have hzz : z'=z := by funext i; exact Finset.mem_singleton.mp (hz i)
    subst z'
    exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,Finset.mem_filter.mpr ⟨hx,he⟩⟩⟩⟩

end SharpSparseBases.Algorithm
