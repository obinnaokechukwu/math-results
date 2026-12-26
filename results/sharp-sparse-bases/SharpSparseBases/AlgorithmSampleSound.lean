module
public import SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)]

omit [∀ i,Fintype (Z i)] in
theorem checkedCandidate_sound {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g) (hN:0<N)
    (l mult k t:ℕ) (costMid:Fin d→ℚ) (costLast:ℚ)
    (q:Trial (Fin C) (GridBox R N Z)) (hq:checkedCandidate E G hN l mult k t costMid costLast=some q) :
    q.cost=gridBoxCost costMid costLast q.box ∧ ∀ c∈q.marks,boxCovers E q.box c := by
  simp only [checkedCandidate] at hq
  split at hq
  · exact sampledCandidate_covers _ _ _ _ _ _ _ _ _ _ hq
  · simp at hq

theorem sampledLengthsTrial_sound (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (seed:∀i,Z i) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A v:ℕ)
    (r:Finset (Fin C)) (b:Fin d→ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ)
    (q:Trial (Fin C) (GridBox R N Z)) (hq:q∈sampledLengthsTrial order horder seed E globalN A v r b hN costMid costLast) :
    q.cost=gridBoxCost costMid costLast q.box ∧ q.marks⊆r ∧ ∀ c∈q.marks,boxCovers E q.box c := by
  simp only [sampledLengthsTrial] at hq
  split at hq
  · simp at hq
  · split at hq
    · simp at hq
    · obtain ⟨l,_,hq⟩:=List.mem_flatMap.mp hq
      obtain ⟨k,_,hq⟩:=List.mem_flatMap.mp hq
      obtain ⟨t,_,ht⟩:=List.mem_filterMap.mp hq
      have h:=checkedCandidate_sound _ _ _ _ _ _ _ _ _ _ ht
      refine ⟨h.1,?_,?_⟩
      · intro c hc
        obtain ⟨x,hx,z,hz,y,hy,he⟩:=h.2 c hc
        by_contra hn
        simp [restrictRemaining,hn] at he
      · intro c hc
        obtain ⟨x,hx,z,hz,y,hy,he⟩:=h.2 c hc
        refine ⟨x,hx,z,hz,y,hy,?_⟩
        by_cases hn:c∈r
        · simpa [restrictRemaining,hn] using he
        · simp [restrictRemaining,hn] at he

theorem allSampleTrials_sound (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (seed:∀i,Z i) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A:ℕ)
    (r:Finset (Fin C)) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ)
    (q:Trial (Fin C) (GridBox R N Z)) (hq:q∈allSampleTrials order horder seed E globalN A r hN costMid costLast) :
    q.cost=gridBoxCost costMid costLast q.box ∧ q.marks⊆r ∧ ∀ c∈q.marks,boxCovers E q.box c := by
  unfold allSampleTrials at hq
  obtain ⟨v,_,hq⟩:=List.mem_flatMap.mp hq
  obtain ⟨b,_,hq⟩:=List.mem_flatMap.mp hq
  exact sampledLengthsTrial_sound _ _ _ _ _ _ _ _ _ _ _ _ _ hq

end SharpSparseBases.Algorithm
