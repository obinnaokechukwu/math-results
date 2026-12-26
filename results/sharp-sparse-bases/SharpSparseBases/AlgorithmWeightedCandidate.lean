module
public import SharpSparseBases.AlgorithmWeightedOutcome
public import SharpSparseBases.AlgorithmRowTrim
public import SharpSparseBases.AlgorithmTrials
import all SharpSparseBases.WeightedGreedy
import all SharpSparseBases.WeightedGrid
import all SharpSparseBases.WitnessGreedy
import Mathlib.Tactic

/-! # Actual weighted sampled candidate on the retained source grid.
Every returned mark is certified by an actual retained input incidence
inside the returned box; costs count distinct alphabet values. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
open WeightedGreedy
variable {d R N C : ℕ} {b : Fin d→ℕ} {Z : Fin d→Type}
  [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)]

structure GridBox (R N : ℕ) (Z : Fin d→Type) where
  rows : Finset (Fin R)
  middle : ∀ i,Finset (Z i)
  last : Finset (Fin N)

def boxCovers (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (box : GridBox R N Z) (c : Fin C) : Prop :=
  ∃ x∈box.rows,∃ z : GridTuple Z,(∀ i,z i∈box.middle i) ∧
    ∃ y∈box.last,(x,z,y)∈E c

def gridMarks {F : Finset (GridCell (Fin R) (Fin N) Z)} {g : GridDraw Z b}
    (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G : RetainedGrid F g)
    (x : Fin R) (y : Fin N) : Finset (Fin C) :=
  Finset.univ.filter fun c=>y∈GridMarkedColumns E G x c

def sampleBox (g : GridDraw Z b) {l : ℕ} (Y : WeightedMarked.Sample N l)
    (rows : Finset (Fin R)) : GridBox R N Z :=
  ⟨rows,fun i=>Finset.univ.image (g i),Finset.univ.image Y⟩

def gridBoxCost (costMid : Fin d→ℚ) (costLast : ℚ) (box : GridBox R N Z) : ℚ :=
  box.rows.card+∑ i,costMid i*(box.middle i).card+costLast*box.last.card

omit [∀ i,Fintype (Z i)] in
theorem sampled_marks_cover {F : Finset (GridCell (Fin R) (Fin N) Z)} {g : GridDraw Z b}
    (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G : RetainedGrid F g)
    {l : ℕ} (Y : WeightedMarked.Sample N l) (rows : Finset (Fin R)) :
    ∀ c∈coveredRows (fun x=>rowCover (GridRowColumns G x) (gridMarks E G x) Y) rows,
      boxCovers E (sampleBox g Y rows) c := by
  intro c hc
  obtain ⟨x,hx,hc⟩:=Finset.mem_biUnion.mp hc
  obtain ⟨j,hj,hj'⟩:=Finset.mem_biUnion.mp hc
  have he : Y j∈GridMarkedColumns E G x c := (Finset.mem_filter.mp hj').2
  obtain ⟨p,hp,hy⟩:=Finset.mem_image.mp he
  have hcell: (x,gridValue g p.1,p.2)∈E c := (Finset.mem_filter.mp hp).2
  refine ⟨x,hx,gridValue g p.1,?_,Y j,?_,?_⟩
  · intro i
    exact Finset.mem_image.mpr ⟨p.1 i,Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · simpa only [←hy] using hcell

def sampledCandidate {F : Finset (GridCell (Fin R) (Fin N) Z)} {g : GridDraw Z b}
    (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G : RetainedGrid F g)
    (hN : 0<N) (ε : ℚ) (l mult k : ℕ) (costMid : Fin d→ℚ) (costLast : ℚ) :
    Option (Trial (Fin C) (GridBox R N Z)) :=
  (weightedOutcome hN ε l mult k (GridRowColumns G) (gridMarks E G)).map fun (Y,rows)=>
    let box:=sampleBox g Y rows
    ⟨box,coveredRows (fun x=>rowCover (GridRowColumns G x) (gridMarks E G x) Y) rows,
      gridBoxCost costMid costLast box⟩

omit [∀ i,Fintype (Z i)] in
theorem sampledCandidate_covers {F : Finset (GridCell (Fin R) (Fin N) Z)} {g : GridDraw Z b}
    (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G : RetainedGrid F g)
    (hN : 0<N) (ε : ℚ) (l mult k : ℕ) (costMid : Fin d→ℚ) (costLast : ℚ)
    (t : Trial (Fin C) (GridBox R N Z))
    (ht : sampledCandidate E G hN ε l mult k costMid costLast=some t) :
    t.cost=gridBoxCost costMid costLast t.box ∧ ∀ c∈t.marks,boxCovers E t.box c := by
  unfold sampledCandidate at ht
  cases he : weightedOutcome hN ε l mult k (GridRowColumns G) (gridMarks E G) with
  | none=>simp [he] at ht
  | some p=>
    obtain ⟨Y,rows⟩:=p
    simp [he] at ht
    subst t
    exact ⟨rfl,sampled_marks_cover E G Y rows⟩

end SharpSparseBases.Algorithm
