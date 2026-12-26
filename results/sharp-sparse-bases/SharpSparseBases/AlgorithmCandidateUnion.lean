module
public import SharpSparseBases.AlgorithmSingleCandidate
public import SharpSparseBases.AlgorithmPivotDispatch
public import SharpSparseBases.AlgorithmOrderedThinning
import Mathlib.Tactic

/-! Actual current marks and the unified source candidate list. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)]

def exactBoxMarks (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (B:GridBox R N Z) : Finset (Fin C) :=
  remaining.filter fun a=>((E a).filter fun p=>p.1∈B.rows ∧ (∀i,p.2.1 i∈B.middle i) ∧ p.2.2∈B.last).Nonempty

theorem exactBoxMarks_iff (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (B:GridBox R N Z) (a:Fin C) :
    a∈exactBoxMarks E remaining B ↔ a∈remaining ∧ boxCovers E B a := by
  constructor
  · intro h
    obtain ⟨ha,⟨⟨x,z,y⟩,hp⟩⟩:=Finset.mem_filter.mp h
    obtain ⟨he,hx,hz,hy⟩:=Finset.mem_filter.mp hp
    exact ⟨ha,x,hx,z,hz,y,hy,he⟩
  · rintro ⟨ha,x,hx,z,hz,y,hy,he⟩
    exact Finset.mem_filter.mpr ⟨ha,⟨(x,z,y),Finset.mem_filter.mpr ⟨he,hx,hz,hy⟩⟩⟩

def recountTrial (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (costMid:Fin d→ℚ) (costLast:ℚ)
    (t:Trial (Fin C) (GridBox R N Z)) : Trial (Fin C) (GridBox R N Z) :=
  ⟨t.box,exactBoxMarks E remaining t.box,gridBoxCost costMid costLast t.box⟩

theorem recountTrial_sound (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (costMid:Fin d→ℚ) (costLast:ℚ)
    (t:Trial (Fin C) (GridBox R N Z)) :
    (recountTrial E remaining costMid costLast t).cost=gridBoxCost costMid costLast t.box ∧
      (∀ a,a∈(recountTrial E remaining costMid costLast t).marks ↔ a∈remaining ∧ boxCovers E t.box a) :=
  ⟨rfl,exactBoxMarks_iff E remaining t.box⟩

theorem recountTrial_improves (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (costMid:Fin d→ℚ) (costLast:ℚ)
    (t:Trial (Fin C) (GridBox R N Z)) (hc:t.cost=gridBoxCost costMid costLast t.box)
    (hcost:0≤t.cost) (hmarks:∀a∈t.marks,boxCovers E t.box a)
    (hp:0<(newlyServed remaining t).card) :
    0<(newlyServed remaining (recountTrial E remaining costMid costLast t)).card ∧
      ratio remaining (recountTrial E remaining costMid costLast t)≤ratio remaining t := by
  have hsub : newlyServed remaining t⊆newlyServed remaining (recountTrial E remaining costMid costLast t) := by
    intro a ha
    obtain ⟨h1,h2⟩:=Finset.mem_inter.mp ha
    exact Finset.mem_inter.mpr ⟨h1,(exactBoxMarks_iff E remaining t.box a).mpr ⟨h1,hmarks a h2⟩⟩
  have hcard:=Finset.card_le_card hsub
  refine ⟨hp.trans_le hcard,?_⟩
  unfold ratio
  rw [show (recountTrial E remaining costMid costLast t).cost=t.cost from hc.symm]
  exact div_le_div_of_nonneg_left hcost (by exact_mod_cast hp) (by exact_mod_cast hcard)

section ActualUnion
variable [∀ i,Fintype (Z i)]

def allSourceTrials (order:∀i,List (Z i)) (horder:∀i a,a∈order i) (seed:∀ i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A:ℕ) (hN:0<N)
    (costMid:Fin d→ℚ) (costLast:ℚ) (remaining:Finset (Fin C)) :
    List (Trial (Fin C) (GridBox R N Z)) :=
  (allSampleTrials order horder seed E globalN A remaining hN costMid costLast ++
    allPivotTrials order E remaining costMid costLast ++
    allSingleTrials order E remaining costMid costLast).map (recountTrial E remaining costMid costLast)

omit [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)] in
theorem sourceTrial_cost_nonneg (costMid:Fin d→ℚ) (costLast:ℚ) (hm:∀i,0≤costMid i) (hl:0≤costLast)
    (B:GridBox R N Z) : 0≤gridBoxCost costMid costLast B := by
  unfold gridBoxCost
  exact add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun i _=>mul_nonneg (hm i) (by positivity))) (mul_nonneg hl (by positivity))

theorem allSourceTrials_sound (order:∀i,List (Z i)) (horder:∀i a,a∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A:ℕ) (hN:0<N)
    (costMid:Fin d→ℚ) (costLast:ℚ) (r:Finset (Fin C))
    (t:Trial (Fin C) (GridBox R N Z)) (ht:t∈allSourceTrials order horder seed E globalN A hN costMid costLast r) :
    t.cost=gridBoxCost costMid costLast t.box ∧ (∀ a,a∈t.marks ↔ a∈r ∧ boxCovers E t.box a) := by
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp ht
  exact recountTrial_sound E r costMid costLast q

theorem allSourceTrials_fallback (order:∀i,List (Z i)) (horder:∀i a,a∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (hE:∀ a,(E a).Nonempty)
    (globalN A:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ) (r:Finset (Fin C)) (hr:r.Nonempty) :
    ∃ t∈allSourceTrials order horder seed E globalN A hN costMid costLast r,
      0<(newlyServed r t).card := by
  obtain ⟨t,ht,hpos⟩:=singleTrials_fallback order horder E hE r hr costMid costLast
  have hsound:=singleTrials_sound order E r costMid costLast t ht
  let q:=recountTrial E r costMid costLast t
  refine ⟨q,List.mem_map.mpr ⟨t,by simp [ht],rfl⟩,?_⟩
  obtain ⟨a,ha⟩:=Finset.card_pos.mp hpos
  obtain ⟨h1,h2⟩:=Finset.mem_inter.mp ha
  exact Finset.card_pos.mpr ⟨a,Finset.mem_inter.mpr ⟨h1,(exactBoxMarks_iff E r t.box a).mpr ⟨h1,hsound.2.2.2 a h2⟩⟩⟩

theorem allSourceTrials_includes_ratio (order:∀i,List (Z i)) (horder:∀i a,a∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A:ℕ) (hN:0<N)
    (costMid:Fin d→ℚ) (costLast:ℚ) (r:Finset (Fin C))
    (t:Trial (Fin C) (GridBox R N Z))
    (ht:t∈allSampleTrials order horder seed E globalN A r hN costMid costLast ∨
      t∈allPivotTrials order E r costMid costLast ∨ t∈allSingleTrials order E r costMid costLast)
    (hc:t.cost=gridBoxCost costMid costLast t.box) (hcost:0≤t.cost)
    (hmarks:∀a∈t.marks,boxCovers E t.box a) (hp:0<(newlyServed r t).card) :
    ∃ q∈allSourceTrials order horder seed E globalN A hN costMid costLast r,
      0<(newlyServed r q).card ∧ ratio r q≤ratio r t := by
  refine ⟨recountTrial E r costMid costLast t,List.mem_map.mpr ⟨t,by simpa using ht,rfl⟩,?_⟩
  exact recountTrial_improves E r costMid costLast t hc hcost hmarks hp

end ActualUnion
end SharpSparseBases.Algorithm
