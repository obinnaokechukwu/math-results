module
public import WindowTexActualCausalReachedSlotPathMaterial
public import UpperPhysicalClockTreeFold
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Schedule

/-- Join the two already attained causal paths at their actual shared state.
The edge index and datum are preserved literally, including the suffix's
parent-relative index. Both parent and child clock sums therefore split at
the same attained seam, with no election of another run or receipt. -/
theorem texActualAttainedCausalPathSpliceMaterial {X D : Type}
    (cut remaining : Nat) (before after : Nat → X) (firstData lastData : Nat → D)
    (E : Nat → X → X → D → Prop)
    (seam : after 0=before cut)
    (firstEdges : ∀ j<cut,E j (before j) (before (j+1)) (firstData j))
    (lastEdges : ∀ j<remaining,E (cut+j) (after j) (after (j+1)) (lastData j)) :
    let path := fun j => if j≤cut then before j else after (j-cut)
    let data := fun j => if j<cut then firstData j else lastData (j-cut)
    (∀ j≤cut,path j=before j) ∧
    (∀ j,path (cut+j)=after j) ∧
    (∀ j<cut,data j=firstData j) ∧
    (∀ j,data (cut+j)=lastData j) ∧
    (∀ j<cut+remaining,E j (path j) (path (j+1)) (data j)) ∧
    (∀ cost:D→Nat,clockSum (fun j=>cost (data j)) cut=clockSum (fun j=>cost (firstData j)) cut) ∧
    (∀ (cost:D→Nat) n,
      clockSum (fun j=>cost (data j)) (cut+n)=
      clockSum (fun j=>cost (firstData j)) cut+clockSum (fun j=>cost (lastData j)) n) := by
  intro path data
  have firstPath (j : Nat) (hj : j≤cut) : path j=before j := ite_eq_left hj
  have lastPath (j : Nat) : path (cut+j)=after j := by
    by_cases same : j=0
    · subst j
      simpa only [Nat.add_zero] using (firstPath cut le_rfl).trans seam.symm
    · have away : ¬cut+j≤cut := by omega
      have index : cut+j-cut=j := by omega
      change (if cut+j≤cut then before (cut+j) else after (cut+j-cut))=after j
      rw [ite_eq_right away,index]
  have firstDatum (j : Nat) (hj:j<cut) : data j=firstData j := ite_eq_left hj
  have lastDatum (j : Nat) : data (cut+j)=lastData j := by
    have away : ¬cut+j<cut := by omega
    have index : cut+j-cut=j := by omega
    change (if cut+j<cut then firstData (cut+j) else lastData (cut+j-cut))=lastData j
    rw [ite_eq_right away,index]
  have edges (j : Nat) (hj:j<cut+remaining) : E j (path j) (path (j+1)) (data j) := by
    by_cases early:j<cut
    · rw [firstPath j early.le,firstPath (j+1) (by omega),firstDatum j early]
      exact firstEdges j early
    · let l:=j-cut
      have index:cut+l=j := by dsimp [l]; omega
      have live:l<remaining := by omega
      have nextIndex:j+1=cut+(l+1) := by omega
      rw [nextIndex,lastPath (l+1),←index,lastPath l,lastDatum l]
      exact lastEdges l live
  have firstClock (cost:D→Nat) (n:Nat) (hn:n≤cut) :
      clockSum (fun j=>cost (data j)) n=clockSum (fun j=>cost (firstData j)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [clockSum,ih (by omega),firstDatum n (by omega)]
  have lastClock (cost:D→Nat) (n:Nat) :
      clockSum (fun j=>cost (data j)) (cut+n)=
      clockSum (fun j=>cost (firstData j)) cut+clockSum (fun j=>cost (lastData j)) n := by
    induction n with
    | zero => simpa only [Nat.add_zero,clockSum] using firstClock cost cut le_rfl
    | succ n ih =>
      have index:cut+(n+1)=cut+n+1:=by omega
      rw [index,clockSum,ih,lastDatum n,clockSum]
      omega
  exact ⟨firstPath,lastPath,firstDatum,lastDatum,edges,fun cost=>firstClock cost cut le_rfl,lastClock⟩

end TwoTapes.Physical.Preparation
