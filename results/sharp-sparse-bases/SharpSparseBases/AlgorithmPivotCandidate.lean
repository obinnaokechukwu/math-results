module
public import SharpSparseBases.AlgorithmTopRows
public import SharpSparseBases.AlgorithmSampleTrials
public import SharpSparseBases.WeightedPivotBridge
import Mathlib.Tactic

/-! Actual pivot candidate from explicit occupied columns and carried marks.
The chosen row and tuple define a physical common-neighborhood experiment. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C : ℕ} {Z : Fin d→Type}
  [∀ i,DecidableEq (Z i)]

def pivotIntersection (F : Finset (GridCell (Fin R) (Fin N) Z))
    (z : GridTuple Z) (p x : Fin R) : ℕ :=
  (rawPivotColumns F p z∩rawPivotColumns F x z).card

def pivotColumnMarks (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (z : GridTuple Z)
    (rows : Finset (Fin R)) (y : Fin N) : Finset (Fin C) :=
  Finset.univ.filter fun c=>(rows.filter fun x=>(x,z,y)∈E c).Nonempty

def chosenColumns : List (Fin N)→List Bool→Finset (Fin N)
  | y::ys,true::bs=>insert y (chosenColumns ys bs)
  | _::ys,false::bs=>chosenColumns ys bs
  | _,_=>∅

theorem chosenColumns_subset (ys : List (Fin N)) (bs : List Bool) :
    chosenColumns ys bs⊆ys.toFinset := by
  induction ys generalizing bs with
  | nil=>simp [chosenColumns]
  | cons y ys ih=>
    cases bs with
    | nil=>simp [chosenColumns]
    | cons b bs=>
      cases b <;> simp [chosenColumns] <;> grind [List.mem_toFinset]

def pivotMarksOf (marks : Fin N→Finset (Fin C)) (ys : Finset (Fin N)) : Finset (Fin C) :=
  ys.biUnion marks

theorem realized_columns (marks : Fin N→Finset (Fin C)) (w c : ℚ) (U : Finset (Fin C))
    (ys : List (Fin N)) (bs : List Bool) (hn:ys.Nodup) :
    pivotRealized c U (ys.map fun y=>(w,marks y)) bs =
      (c+w*(chosenColumns ys bs).card,U∪pivotMarksOf marks (chosenColumns ys bs)) := by
  induction ys generalizing c U bs with
  | nil=>simp [pivotRealized,chosenColumns,pivotMarksOf]
  | cons y ys ih=>
    have hh := List.nodup_cons.mp hn
    cases bs with
    | nil=>simp [pivotRealized,chosenColumns,pivotMarksOf]
    | cons b bs=>
      cases b
      · simpa [pivotRealized,chosenColumns] using ih c U bs hh.2
      · have hnot : y∉chosenColumns ys bs := fun h=>hh.1 (List.mem_toFinset.mp (chosenColumns_subset ys bs h))
        simp [pivotRealized,chosenColumns,ih _ _ _ hh.2,Finset.card_insert_of_notMem hnot,pivotMarksOf,Finset.union_assoc]
        ring

def pivotCandidate (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (F : Finset (GridCell (Fin R) (Fin N) Z)) (z : GridTuple Z) (p : Fin R) (s : ℕ)
    (costMid : Fin d→ℚ) (costLast : ℚ) : Option (Trial (Fin C) (GridBox R N Z)) :=
  let rows:=topRows (pivotIntersection F z p) p s
  let ys:=(rawPivotColumns F p z).sort (·≤·)
  let marks:=pivotColumnMarks E z rows
  let cs:=ys.map fun y=>(costLast,marks y)
  let c:ℚ:=rows.card+∑ i,costMid i
  let prob:ℚ:=1/s
  if s=0 ∨ s>R-1 ∨ pivotCoverage prob ∅ cs≤0 then none else
    let cols:=chosenColumns ys (pivotSelect prob c ∅ cs)
    let box:GridBox R N Z:=⟨rows,fun i=>{z i},cols⟩
    some ⟨box,pivotMarksOf marks cols,gridBoxCost costMid costLast box⟩

theorem pivotCandidate_covers (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (F : Finset (GridCell (Fin R) (Fin N) Z)) (z : GridTuple Z) (p : Fin R) (s : ℕ)
    (costMid : Fin d→ℚ) (costLast : ℚ) (t : Trial (Fin C) (GridBox R N Z))
    (ht:pivotCandidate E F z p s costMid costLast=some t) :
    t.cost=gridBoxCost costMid costLast t.box ∧ ∀ c∈t.marks,boxCovers E t.box c := by
  simp only [pivotCandidate] at ht
  split at ht
  · simp at ht
  · simp only [Option.some.injEq] at ht
    subst t
    refine ⟨rfl,?_⟩
    intro c hc
    obtain ⟨y,hy,hc⟩:=Finset.mem_biUnion.mp hc
    obtain ⟨x,hx⟩:=(Finset.mem_filter.mp hc).2
    obtain ⟨hrow,hcell⟩:=Finset.mem_filter.mp hx
    exact ⟨x,hrow,z,fun i=>Finset.mem_singleton_self _,y,hy,hcell⟩

def allPivotTrials (order : ∀ i,List (Z i)) (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining : Finset (Fin C)) (costMid : Fin d→ℚ) (costLast : ℚ) :
    List (Trial (Fin C) (GridBox R N Z)) :=
  let E':=restrictRemaining E remaining
  (List.range (remaining.card+1)).flatMap fun v=>
    let F:=dyadicClass E' v
    (enumeratePi d Z order).flatMap fun z=>
      (List.ofFn fun p : Fin R=>p).flatMap fun p=>
        (List.range (R-1)).filterMap fun s=>pivotCandidate E' F z p (s+1) costMid costLast

theorem pivotTrials_complete (order : ∀ i,List (Z i)) (horder:∀ i a,a∈order i)
    (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining : Finset (Fin C))
    (costMid : Fin d→ℚ) (costLast : ℚ) (v s : ℕ) (hv:v≤remaining.card)
    (z:GridTuple Z) (p:Fin R) (hs:0<s) (hs':s≤R-1) (t:Trial (Fin C) (GridBox R N Z))
    (ht:pivotCandidate (restrictRemaining E remaining) (dyadicClass (restrictRemaining E remaining) v)
      z p s costMid costLast=some t) : t∈allPivotTrials order E remaining costMid costLast := by
  unfold allPivotTrials
  refine List.mem_flatMap.mpr ⟨v,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨z,(enumeratePi_mem order z).mpr (fun i=>horder i (z i)),?_⟩
  refine List.mem_flatMap.mpr ⟨p,List.mem_ofFn.mpr ⟨p,rfl⟩,?_⟩
  exact List.mem_filterMap.mpr ⟨s-1,List.mem_range.mpr (by omega),by simpa [show s-1+1=s by omega] using ht⟩

end SharpSparseBases.Algorithm
