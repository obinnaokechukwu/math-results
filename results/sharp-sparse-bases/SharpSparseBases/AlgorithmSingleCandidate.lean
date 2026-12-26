module
public import SharpSparseBases.AlgorithmPivotCandidate
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)]

def singleBox (p:GridCell (Fin R) (Fin N) Z) : GridBox R N Z :=
  ⟨{p.1},fun i=>{p.2.1 i},{p.2.2}⟩

def singleTrial (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (costMid:Fin d→ℚ) (costLast:ℚ) (p:GridCell (Fin R) (Fin N) Z) :
    Trial (Fin C) (GridBox R N Z) :=
  ⟨singleBox p,Marks E p,gridBoxCost costMid costLast (singleBox p)⟩

theorem singleTrial_cost (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (costMid:Fin d→ℚ) (costLast:ℚ) (p:GridCell (Fin R) (Fin N) Z) :
    (singleTrial E costMid costLast p).cost=1+∑ i,costMid i+costLast := by
  simp [singleTrial,gridBoxCost,singleBox]

theorem singleTrial_marks_exact (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (costMid:Fin d→ℚ) (costLast:ℚ) (p:GridCell (Fin R) (Fin N) Z) (a:Fin C) :
    a∈(singleTrial E costMid costLast p).marks ↔ boxCovers E (singleBox p) a := by
  constructor
  · intro h
    exact ⟨p.1,Finset.mem_singleton_self _,p.2.1,fun i=>Finset.mem_singleton_self _,p.2.2,
      Finset.mem_singleton_self _,(Finset.mem_filter.mp h).2⟩
  · rintro ⟨x,hx,z,hz,y,hy,hcell⟩
    have he : z=p.2.1 := by funext i; exact Finset.mem_singleton.mp (hz i)
    rw [Finset.mem_singleton.mp hx,he,Finset.mem_singleton.mp hy] at hcell
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcell⟩

def allSingleTrials (order:∀i,List (Z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (costMid:Fin d→ℚ) (costLast:ℚ) :
    List (Trial (Fin C) (GridBox R N Z)) :=
  let E':=restrictRemaining E remaining
  (List.ofFn fun p:Fin R=>p).flatMap fun x=>
    (enumeratePi d Z order).flatMap fun z=>
      (List.ofFn fun y:Fin N=>y).filterMap fun y=>
        if (Marks E' (x,z,y)).Nonempty then some (singleTrial E' costMid costLast (x,z,y)) else none

theorem singleTrials_complete (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
    (costMid:Fin d→ℚ) (costLast:ℚ) (p:GridCell (Fin R) (Fin N) Z)
    (hp:p∈MarkedCells (restrictRemaining E remaining)) :
    singleTrial (restrictRemaining E remaining) costMid costLast p∈allSingleTrials order E remaining costMid costLast := by
  obtain ⟨x,z,y⟩:=p
  unfold allSingleTrials
  refine List.mem_flatMap.mpr ⟨x,List.mem_ofFn.mpr ⟨x,rfl⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨z,(enumeratePi_mem order z).mpr (fun i=>horder i (z i)),?_⟩
  exact List.mem_filterMap.mpr ⟨y,List.mem_ofFn.mpr ⟨y,rfl⟩,by simp [(mem_MarkedCells_iff _ _).mp hp]⟩

theorem singleTrials_sound (order:∀i,List (Z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (costMid:Fin d→ℚ) (costLast:ℚ)
    (t:Trial (Fin C) (GridBox R N Z)) (ht:t∈allSingleTrials order E remaining costMid costLast) :
    t.cost=gridBoxCost costMid costLast t.box ∧ t.marks⊆remaining ∧ t.marks.Nonempty ∧
      ∀ a∈t.marks,boxCovers E t.box a := by
  unfold allSingleTrials at ht
  obtain ⟨x,_,ht⟩:=List.mem_flatMap.mp ht
  obtain ⟨z,_,ht⟩:=List.mem_flatMap.mp ht
  obtain ⟨y,_,hy⟩:=List.mem_filterMap.mp ht
  split at hy
  · rename_i h
    simp only [Option.some.injEq] at hy
    subst t
    have hsub : Marks (restrictRemaining E remaining) (x,z,y)⊆remaining := by
      intro a ha
      by_contra hn
      have hc:=(Finset.mem_filter.mp ha).2
      simp [restrictRemaining,hn] at hc
    refine ⟨rfl,hsub,h,?_⟩
    intro a ha
    exact (singleTrial_marks_exact E costMid costLast (x,z,y) a).mp
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [restrictRemaining,hsub ha] using (Finset.mem_filter.mp ha).2⟩)
  · simp at hy

theorem singleTrials_fallback (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (hE:∀a,(E a).Nonempty)
    (remaining:Finset (Fin C)) (hr:remaining.Nonempty) (costMid:Fin d→ℚ) (costLast:ℚ) :
    ∃ t∈allSingleTrials order E remaining costMid costLast,0<(newlyServed remaining t).card := by
  obtain ⟨a,ha⟩:=hr
  obtain ⟨p,hp⟩:=hE a
  have hpa:p∈restrictRemaining E remaining a := by simp [restrictRemaining,ha,hp]
  have hcell:p∈MarkedCells (restrictRemaining E remaining) := Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hpa⟩
  let t:=singleTrial (restrictRemaining E remaining) costMid costLast p
  refine ⟨t,singleTrials_complete order horder E remaining costMid costLast p hcell,Finset.card_pos.mpr ?_⟩
  exact ⟨a,Finset.mem_inter.mpr ⟨ha,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpa⟩⟩⟩

end SharpSparseBases.Algorithm
