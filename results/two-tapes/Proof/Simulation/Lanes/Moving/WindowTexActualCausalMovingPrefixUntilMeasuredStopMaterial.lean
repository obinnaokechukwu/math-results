module
public import WindowTexActualAttainedCausalPathSpliceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The attained moving prefix, before and after its actual final quiet
continuation. That continuation consumes no child index; the last actual
edge alone is replaced by its measured extension. All earlier edges and
data are retained, including their real relative child witnesses. -/
def TexActualCausalMovingStoppedPrefixMaterial {X D F:Type} (slots:Nat)
    (initial:X) (M Stop:Nat→ X→ Prop) (E:Nat→ X→ X→ D→ Prop)
    (Quiet:Nat→ X→ X→ F→ Prop) (Patch:Nat→ D→ F→ D→ Prop):Prop :=
  ∃ (cut:Nat) (oldPath path:Nat→ X) (oldData data:Nat→ D) (retire:F),
    0<cut∧cut≤slots∧oldPath 0=initial∧path 0=initial∧
    M cut (oldPath cut)∧
    (∀j<cut,E j (oldPath j) (oldPath (j+1)) (oldData j))∧
    Quiet cut (oldPath cut) (path cut) retire∧Stop cut (path cut)∧
    (∀j<cut,path j=oldPath j)∧
    (∀j<cut-1,data j=oldData j)∧
    Patch (cut-1) (oldData (cut-1)) retire (data (cut-1))∧
    (∀j<cut,E j (path j) (path (j+1)) (data j))

/-- Starting from the one already attained first recursive edge, keep
calling only the currently attained moving callback. An actual success
adds precisely one child edge; an actual failure or terminal reanchor
adds only its quiet continuation onto the preceding edge. The finite
remaining slot count strictly decreases on every success. No future path,
completed child, or existence of a future failure is an input. -/
theorem texActualCausalMovingPrefixUntilMeasuredStopMaterial {X D F:Type}
    (slots:Nat) (slotsPos:0<slots) (initial first:X) (firstDatum fill:D)
    (M Stop:Nat→ X→ Prop) (E:Nat→ X→ X→ D→ Prop)
    (Quiet:Nat→ X→ X→ F→ Prop) (Patch:Nat→ D→ F→ D→ Prop)
    (firstEdge:E 0 initial first firstDatum) (firstInv:M 1 first)
    (advance:∀ j,0<j→ j≤slots→ ∀ x,M j x→
      (∃ y retire,Quiet j x y retire∧Stop j y)∨
      (j<slots∧∃ y d,E j x y d∧M (j+1) y))
    (appendQuiet:∀ j,0<j→ ∀ p x y d retire,
      E (j-1) p x d→ Quiet j x y retire→
      ∃ d',E (j-1) p y d'∧Patch (j-1) d retire d') :
    TexActualCausalMovingStoppedPrefixMaterial slots initial M Stop E Quiet Patch :=by
  have extend (fuel:Nat):∀ j,0<j→ j≤slots→ fuel=slots-j→
      ∀ (path:Nat→ X)(data:Nat→ D),path 0=initial→ M j (path j)→
      (∀i<j,E i (path i) (path (i+1)) (data i))→
      TexActualCausalMovingStoppedPrefixMaterial slots initial M Stop E Quiet Patch :=by
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro j pos cap eq path data origin inv edges
      rcases advance j pos cap (path j) inv with stop|success
      · obtain ⟨y,retire,quiet,stopped⟩:=stop
        have prev:j-1+1=j:=by omega
        have edge:E (j-1) (path (j-1)) (path j) (data (j-1)):=by
          have h:=edges (j-1) (by omega)
          rw [prev] at h
          exact h
        obtain ⟨d,actual,patch⟩:=appendQuiet j pos (path (j-1)) (path j) y (data (j-1)) retire edge quiet
        let newPath:=fun i=>if i=j then y else path i
        let newData:=fun i=>if i=j-1 then d else data i
        have priorPath (i:Nat)(hi:i<j):newPath i=path i:=ite_eq_right (Nat.ne_of_lt hi)
        have priorData (i:Nat)(hi:i<j-1):newData i=data i:=ite_eq_right (Nat.ne_of_lt hi)
        have finalPath:newPath j=y:=ite_eq_left rfl
        have finalData:newData (j-1)=d:=ite_eq_left rfl
        have newEdges (i:Nat)(hi:i<j):E i (newPath i) (newPath (i+1)) (newData i):=by
          by_cases last:i=j-1
          · subst i
            rw [priorPath _ (by omega),prev,finalPath,finalData]
            exact actual
          · have early:i<j-1:=by omega
            rw [priorPath i hi,priorPath (i+1) (by omega),priorData i early]
            exact edges i hi
        refine ⟨j,path,newPath,data,newData,retire,pos,cap,origin,?_,inv,edges,?_,?_,priorPath,priorData,?_,newEdges⟩
        · exact (priorPath 0 pos).trans origin
        · rw [finalPath]; exact quiet
        · rw [finalPath]; exact stopped
        · rw [finalData]; exact patch
      · obtain ⟨live,y,d,edge,nextInv⟩:=success
        let newPath:=fun i=>if i=j+1 then y else path i
        let newData:=fun i=>if i=j then d else data i
        have priorPath (i:Nat)(hi:i≤j):newPath i=path i:=ite_eq_right (by omega)
        have priorData (i:Nat)(hi:i<j):newData i=data i:=ite_eq_right (Nat.ne_of_lt hi)
        have finalPath:newPath (j+1)=y:=ite_eq_left rfl
        have finalData:newData j=d:=ite_eq_left rfl
        have newEdges (i:Nat)(hi:i<j+1):E i (newPath i) (newPath (i+1)) (newData i):=by
          by_cases last:i=j
          · subst i
            rw [priorPath j le_rfl,finalPath,finalData]
            exact edge
          · have early:i<j:=by omega
            rw [priorPath i early.le,priorPath (i+1) (by omega),priorData i early]
            exact edges i early
        have less:slots-(j+1)<fuel:=by omega
        exact ih (slots-(j+1)) less (j+1) (by omega) (by omega) rfl newPath newData
          ((priorPath 0 (Nat.zero_le _)).trans origin) (by rw [finalPath]; exact nextInv) newEdges
  let path:=fun i=>if i=0 then initial else first
  let data:=fun i=>if i=0 then firstDatum else fill
  exact extend (slots-1) 1 (by decide) slotsPos rfl path data rfl firstInv
    (fun i hi=>by
      have eq:i=0:=by omega
      subst i
      exact firstEdge)

/-- Invoke the genuine late suffix callback only at the actual stopped
state produced by the previous measured moving prefix. The event witness
and replaced last datum are retained for the failure-gap/tariff ledger,
and every late edge is indexed by its original parent slot. -/
theorem texActualCausalMovingLateDispatchMaterial {X D F:Type}
    (slots:Nat) (initial:X)
    (M Stop:Nat→ X→ Prop) (Final:X→ Prop) (E:Nat→ X→ X→ D→ Prop)
    (Quiet:Nat→ X→ X→ F→ Prop) (Patch:Nat→ D→ F→ D→ Prop)
    (moving:TexActualCausalMovingStoppedPrefixMaterial slots initial M Stop E Quiet Patch)
    (late:∀ cut,cut≤slots→ ∀ x,Stop cut x→
      ∃ (path:Nat→ X)(data:Nat→ D),path 0=x∧Final (path (slots-cut))∧
        (∀j<slots-cut,E (cut+j) (path j) (path (j+1)) (data j))) :
    ∃ (cut:Nat)(oldPath before after:Nat→ X)(oldData firstData lastData:Nat→ D)(retire:F),
      0<cut∧cut≤slots∧oldPath 0=initial∧before 0=initial∧
      M cut (oldPath cut)∧(∀j<cut,E j (oldPath j) (oldPath (j+1)) (oldData j))∧
      Quiet cut (oldPath cut) (before cut) retire∧Stop cut (before cut)∧
      (∀j<cut,before j=oldPath j)∧(∀j<cut-1,firstData j=oldData j)∧
      Patch (cut-1) (oldData (cut-1)) retire (firstData (cut-1))∧
      (∀j<cut,E j (before j) (before (j+1)) (firstData j))∧
      after 0=before cut∧Final (after (slots-cut))∧
      (∀j<slots-cut,E (cut+j) (after j) (after (j+1)) (lastData j)) :=by
  obtain ⟨cut,oldPath,before,oldData,firstData,retire,pos,cap,oldOrigin,origin,inv,oldEdges,quiet,stop,pathHeld,dataHeld,patch,edges⟩:=moving
  obtain ⟨after,lastData,seam,final,lateEdges⟩:=late cut cap (before cut) stop
  exact ⟨cut,oldPath,before,after,oldData,firstData,lastData,retire,pos,cap,oldOrigin,origin,inv,oldEdges,quiet,stop,pathHeld,dataHeld,patch,edges,seam,final,lateEdges⟩

end TwoTapes.Physical.Preparation
