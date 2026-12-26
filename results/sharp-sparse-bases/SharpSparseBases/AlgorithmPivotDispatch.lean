module
public import SharpSparseBases.AlgorithmPivotComplete
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C : ℕ} {Z : Fin d→Type} [∀ i,DecidableEq (Z i)]

theorem pivotTrials_sound (order : ∀ i,List (Z i))
    (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining : Finset (Fin C))
    (costMid : Fin d→ℚ) (costLast : ℚ) (t:Trial (Fin C) (GridBox R N Z))
    (ht:t∈allPivotTrials order E remaining costMid costLast) :
    t.cost=gridBoxCost costMid costLast t.box ∧ t.marks⊆remaining ∧
      ∀ a∈t.marks,boxCovers E t.box a := by
  unfold allPivotTrials at ht
  obtain ⟨v,_,ht⟩:=List.mem_flatMap.mp ht
  obtain ⟨z,_,ht⟩:=List.mem_flatMap.mp ht
  obtain ⟨p,_,ht⟩:=List.mem_flatMap.mp ht
  obtain ⟨s,_,hs⟩:=List.mem_filterMap.mp ht
  have hc:=pivotCandidate_covers _ _ _ _ _ _ _ t hs
  refine ⟨hc.1,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,z,hz,y,hy,he⟩:=hc.2 a ha
    by_contra hn
    simp [restrictRemaining,hn] at he
  · intro a ha
    obtain ⟨x,hx,z,hz,y,hy,he⟩:=hc.2 a ha
    refine ⟨x,hx,z,hz,y,hy,?_⟩
    by_cases hn:a∈remaining
    · simpa [restrictRemaining,hn] using he
    · simp [restrictRemaining,hn] at he

/-- Any favorable actual class-pivot source case is included in the trial
list with the exact displayed cost per covered mark. -/
theorem pivotTrials_favorable (order : ∀ i,List (Z i)) (horder:∀ i a,a∈order i)
    (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining : Finset (Fin C))
    (hL:PartialGridLatin (restrictRemaining E remaining))
    (v:ℕ) (hv:v≤remaining.card) (z:GridTuple Z) (p:Fin R) (s:ℕ) (hs:0<s) (hs':s≤R-1)
    (S:Finset (Fin R)) (hS:S.card=s) (hne:∀ x∈S,x≠p)
    (H W r:ℝ) (hH:0<H) (hW:0≤W)
    (hgood:∀ x∈S,H/2≤(pivotIntersection (dyadicClass (restrictRemaining E remaining) v) z p x:ℝ))
    (hr:(rawPivotColumns (dyadicClass (restrictRemaining E remaining) v) p z).card≤r)
    (costMid:Fin d→ℚ) (costLast:ℚ) (hm0:∀i,0≤costMid i) (hl0:0≤costLast)
    (hm:∀i,(costMid i:ℝ)≤W) (hl:(costLast:ℝ)≤W) :
    ∃ t:Trial (Fin C) (GridBox R N Z),t∈allPivotTrials order E remaining costMid costLast ∧
      t.marks.Nonempty ∧ (t.cost:ℝ)≤(t.marks.card:ℝ)*(4/H*((s:ℝ)+W*(d+r/s))) := by
  have hF : dyadicClass (restrictRemaining E remaining) v⊆MarkedCells (restrictRemaining E remaining) :=
    Finset.filter_subset _ _
  obtain ⟨t,ht,hu,hc⟩:=pivotCandidate_complete (restrictRemaining E remaining) hL _ hF z p s hs hs' S hS hne H W r hH hW hgood hr costMid costLast hm0 hl0 hm hl
  exact ⟨t,pivotTrials_complete order horder E remaining costMid costLast v s hv z p hs hs' t ht,hu,hc⟩

end SharpSparseBases.Algorithm
