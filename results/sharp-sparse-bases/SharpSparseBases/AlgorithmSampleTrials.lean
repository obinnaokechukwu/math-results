module
public import SharpSparseBases.AlgorithmEnumerate
public import SharpSparseBases.AlgorithmGridChoice
public import SharpSparseBases.AlgorithmWeightedCandidate
import all SharpSparseBases.WeightedGrid
import Mathlib.Tactic

/-! # Literal sampled trial enumeration for a multiplicity class.
All source list lengths, k and integer greedy thresholds are enumerated.
Invalid trimming/empty class and nonpositive means are skipped.
Alphabet orders are explicit input lists. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C : ℕ} {Z : Fin d→Type}
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)]

def slotsOrder (b : Fin d→ℕ) : List (GridSlot b) :=
  (List.ofFn (fun i : Fin d=>i)).flatMap fun i=>List.ofFn (fun j : Fin (b i)=>⟨i,j⟩)

theorem slotsOrder_complete (b : Fin d→ℕ) (s : GridSlot b) : s∈slotsOrder b := by
  obtain ⟨i,j⟩:=s
  exact List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩

def siteOrder (b : Fin d→ℕ) (N : ℕ) : List (GridIndex b×Fin N) :=
  (enumIndex b).flatMap fun p=>List.ofFn fun y=>(p,y)

theorem siteOrder_complete (b : Fin d→ℕ) (N : ℕ) (p : GridIndex b×Fin N) :
    p∈siteOrder b N := by
  exact List.mem_flatMap.mpr ⟨p.1,enumIndex_complete b p.1,List.mem_ofFn.mpr ⟨p.2,rfl⟩⟩

theorem siteOrder_nodup (b : Fin d→ℕ) (N : ℕ) : (siteOrder b N).Nodup := by
  unfold siteOrder
  rw [List.nodup_flatMap]
  refine ⟨fun p _=>List.nodup_ofFn.mpr fun _ _ he=>congrArg Prod.snd he,?_⟩
  apply (enumIndex_nodup b).imp
  intro p q hne z hp hq
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hp
  obtain ⟨j,hj⟩:=List.mem_ofFn.mp hq
  exact hne (congrArg Prod.fst (hi.trans hj.symm))

/-- Integer ceiling root by explicit finite scan. This is polynomial in
the stated explicit-alphabet regime (not in log N). -/
def ceilRoot (k n : ℕ) : ℕ :=
  ((List.range (n+1)).find? fun x=>decide (n≤x^k)).getD n

def restrictRemaining (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining : Finset (Fin C)) : Fin C→Finset (GridCell (Fin R) (Fin N) Z) :=
  fun c=>if c∈remaining then E c else ∅

def lengthOrders (d r : ℕ) : List (Fin d→ℕ) :=
  enumeratePi d (fun _=>ℕ) (fun _=> (List.range r).map (·+1))

theorem lengthOrders_complete (d r : ℕ) (b : Fin d→ℕ)
    (h : ∀ i,1≤b i ∧ b i≤r) : b∈lengthOrders d r := by
  rw [lengthOrders,enumeratePi_mem]
  intro i
  have hi:=h i
  refine List.mem_map.mpr ⟨b i-1,List.mem_range.mpr (by omega),by omega⟩

def checkedCandidate {F : Finset (GridCell (Fin R) (Fin N) Z)} {g : GridDraw Z b}
    (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G : RetainedGrid F g)
    (hN : 0<N) (l mult k t : ℕ) (costMid : Fin d→ℚ) (costLast : ℚ) :
    Option (Trial (Fin C) (GridBox R N Z)) :=
  if 0<Jmean l mult k (GridRowColumns G) (gridMarks E G) ∧
     0<Kmean l k (GridRowColumns G) (gridMarks E G) then
    sampledCandidate E G hN (1-(t:ℚ)/(mult*k:ℚ)) l mult k costMid costLast
  else none

def sampledLengthsTrial (order : ∀ i,List (Z i)) (_horder : ∀ i a,a∈order i)
    (seedValue : ∀ i,Z i) (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (globalN A v : ℕ) (remaining : Finset (Fin C)) (b : Fin d→ℕ)
    (hN : 0<N) (costMid : Fin d→ℚ) (costLast : ℚ) :
    List (Trial (Fin C) (GridBox R N Z)) :=
  let r := remaining.card
  let E' := restrictRemaining E remaining
  let F := dyadicClass E' v
  let mult := 2^v
  let P := 32*A*(v+1)^2
  let T := r*∏ i,b i
  let T0 := T/(mult*P)
  let a := 8*(d+2)
  let B : ℚ := ((T/(2*ceilRoot (4*(d+2)) globalN):ℕ):ℚ)^a
  if F=∅ ∨ T0=0 then [] else
    let g := gridChoose (fun s=>order s.1) (slotsOrder b) F fullGridSupport
      (fullGridSeed (fun i _=>seedValue i)) a B ((R:ℚ)*T)
    let S := retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
    let G := trimGrid S (siteOrder b N) T0
    if goodRows S T0=∅ then [] else
      (List.range r).flatMap fun l0=>
        let l:=l0+1
        (List.range (min l r-1)).flatMap fun k0=>
          let k:=k0+2
          (List.range (2*mult*k)).filterMap fun t0=>
            checkedCandidate E' G hN l mult k (t0+1) costMid costLast

def allSampleTrials (order : ∀ i,List (Z i)) (horder : ∀ i a,a∈order i)
    (seedValue : ∀ i,Z i) (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (globalN A : ℕ) (remaining : Finset (Fin C)) (hN : 0<N)
    (costMid : Fin d→ℚ) (costLast : ℚ) : List (Trial (Fin C) (GridBox R N Z)) :=
  (List.range (remaining.card+1)).flatMap fun v=>
    (lengthOrders d remaining.card).flatMap fun b=>
      sampledLengthsTrial order horder seedValue E globalN A v remaining b hN costMid costLast

end SharpSparseBases.Algorithm
