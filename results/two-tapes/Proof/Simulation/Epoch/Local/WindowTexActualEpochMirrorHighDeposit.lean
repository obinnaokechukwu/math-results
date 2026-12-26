module
public import WindowTexActualEpochClearGuidesOnMeasuredRows
public import WindowTexActualEpochRecordLeftGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Temporary initial-preparation mirror-high selector. It uses
two already chosen outer fields in conjunction. The ordinary
stationary/W record-left and the W high guide never coincide.
This selector is erased by one genuine subsequent paid cleanup
at the mirror high before the first window child. -/
def texEpochMirrorHighMarker {b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) : Bool :=
  texEpochRecordLeftRead hg w && texEpochLaneGuideRead D hg w (Fin.last k)

def texEpochMirrorHighStamp {b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) (last : Bool) :
    Fin (TexEpochRecordGuideSize r*b) :=
  texEpochRecordLeftPut hg
    (texEpochLaneGuidePutAll D hg w (fun j=>decide (j=Fin.last k) && last)) last

theorem texEpochMirrorHighStampFields {b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) (last : Bool) :
    let y:=texEpochMirrorHighStamp D hg w last
    texEpochMirrorHighMarker D hg y=last ∧ texEpochRecordLeftRead hg y=last ∧
    (∀ j,texEpochLaneGuideRead D hg y j=(decide (j=Fin.last k) && last)) ∧
    stationarySlotOld (texEpochRecordGuidePos hg) y=stationarySlotOld (texEpochRecordGuidePos hg) w := by
  intro y
  let mid:=texEpochLaneGuidePutAll D hg w (fun j=>decide (j=Fin.last k) && last)
  have guide:=texEpochLaneGuidePutAllFields D hg w (fun j=>decide (j=Fin.last k) && last)
  have edge:=texEpochRecordLeftPutFields hg mid last
  have edgeGuide : texEpochRecordGuideRead hg y=texEpochRecordGuideRead hg mid := edge.2.1
  have edgeLeft : texEpochRecordLeftRead hg y=last := edge.1
  have kept (j : Fin (k+1)) :
      texEpochLaneGuideRead D hg y j=texEpochLaneGuideRead D hg mid j := by
    unfold texEpochLaneGuideRead
    rw [edgeGuide]
  have all (j : Fin (k+1)) :
      texEpochLaneGuideRead D hg y j=(decide (j=Fin.last k) && last) :=
    (kept j).trans (guide.1 j)
  refine ⟨?_,edge.1,all,edge.2.2.trans guide.2.2.1⟩
  unfold texEpochMirrorHighMarker
  rw [edgeLeft,all]
  rw [show decide (Fin.last k=Fin.last k)=true from decide_eq_true rfl]
  cases last <;> rfl

/-- The actual short deposit's producing terminal row authors the
mirror high. Ordinary deposit rows clear the temporary marker.
All previous physical raw writes and motions are unchanged. -/
def texEpochMirrorHighDepositTable {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (dep : Table 2 a b) :
    Table 2 a (TexEpochRecordGuideSize r*b) :=
  let T:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) dep
  fun q x y=>
    let row:=T q x y
    ⟨row.state,row.writeA,texEpochMirrorHighStamp D hg row.writeB (decide (row.state=1)),row.moveA,row.moveB⟩

theorem texEpochMirrorHighDepositProjects {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (dep : Table 2 a b) :
    TexEpochGuideRowsProject hg dep (texEpochMirrorHighDepositTable D hg dep) := by
  intro q x y
  let row:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) dep q x y
  have fields:=texEpochMirrorHighStampFields D hg row.writeB (decide (row.state=1))
  change dep q x (stationarySlotOld (texEpochRecordGuidePos hg) y)=
    ⟨row.state,row.writeA,stationarySlotOld (texEpochRecordGuidePos hg)
      (texEpochMirrorHighStamp D hg row.writeB (decide (row.state=1))),row.moveA,row.moveB⟩
  rw [fields.2.2.2]
  exact texEpochEchoGuideLiftProjects hg dep q x y

/-- Actual physical short-deposit mark chronology. The raw
deposit's first stop is m, and each real paid write is at
B0+i. These are the actual original deposit run operands.
The outer temporary marker is thereby unique on its actual
short ruler; all exterior outer fields are byte-identical. -/
theorem texEpochActualMirrorHighAfterMeasuredDeposit {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (dep : Table 2 a b)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (m : Nat)
    (rawHit : (run dep (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c) m).state=1)
    (rawFirst : ∀ t<m,(run dep (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c) t).state≠1)
    (visits : ∀ i<m,(run dep (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c) i).headB=c.headB+Int.ofNat i) :
    let T:=texEpochMirrorHighDepositTable D hg dep
    let R:=run T c
    let y:=R m
    (∀ i<m,texEpochMirrorHighMarker D hg (y.tapeB (c.headB+Int.ofNat i))=decide (i+1=m) ∧
      texEpochRecordLeftRead hg (y.tapeB (c.headB+Int.ofNat i))=decide (i+1=m) ∧
      ∀ j,texEpochLaneGuideRead D hg (y.tapeB (c.headB+Int.ofNat i)) j=
        (decide (j=Fin.last k) && decide (i+1=m))) ∧
    (∀ t≤m,∀ z,(∀ i<t,z≠c.headB+Int.ofNat i)→
      stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) := by
  intro T R y
  have rows := texEpochMirrorHighDepositProjects D hg dep
  have projection (t : Nat) := texEpochGuideProjectedRun hg dep T rows c t
  have atB (i : Nat) (hi : i<m) : (R i).headB=c.headB+Int.ofNat i :=
    (congrArg Configuration.headB (projection i)).trans (visits i hi)
  have terminal (i : Nat) (hi : i<m) :
      decide ((R (i+1)).state=1)=decide (i+1=m) := by
    by_cases fin : i+1=m
    · have h : (R (i+1)).state=1 :=
        (congrArg Configuration.state (projection (i+1))).trans (by rw [fin]; exact rawHit)
      exact (decide_eq_true h).trans (decide_eq_true fin).symm
    · have early : i+1<m := by omega
      have h : (R (i+1)).state≠1 := fun bad=>rawFirst _ early ((congrArg Configuration.state (projection _)).symm.trans bad)
      rw [decide_eq_false h,decide_eq_false fin]
  have touched (t : Nat) (ht : t≤m) (i : Nat) (hi : i<t) :
      texEpochMirrorHighMarker D hg ((R t).tapeB (c.headB+Int.ofNat i))=decide (i+1=m) ∧
      texEpochRecordLeftRead hg ((R t).tapeB (c.headB+Int.ofNat i))=decide (i+1=m) ∧
      ∀ j,texEpochLaneGuideRead D hg ((R t).tapeB (c.headB+Int.ofNat i)) j=
        (decide (j=Fin.last k) && decide (i+1=m)) := by
    induction t with
    | zero => omega
    | succ t ih =>
      let v:=R t
      let row:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) dep
        v.state (v.tapeA v.headA) (v.tapeB v.headB)
      let out:=texEpochMirrorHighStamp D hg row.writeB (decide (row.state=1))
      have stop : decide (row.state=1)=decide (t+1=m) := terminal t (by omega)
      have addr : v.headB=c.headB+Int.ofNat t:=atB t (by omega)
      change texEpochMirrorHighMarker D hg (overwrite v.tapeB v.headB out (c.headB+Int.ofNat i))=decide (i+1=m) ∧
        texEpochRecordLeftRead hg (overwrite v.tapeB v.headB out (c.headB+Int.ofNat i))=decide (i+1=m) ∧
        ∀ j,texEpochLaneGuideRead D hg (overwrite v.tapeB v.headB out (c.headB+Int.ofNat i)) j=
          (decide (j=Fin.last k) && decide (i+1=m))
      by_cases eq : i=t
      · subst i
        rw [←addr,overwrite,ite_eq_left rfl]
        have fields:=texEpochMirrorHighStampFields D hg row.writeB (decide (row.state=1))
        exact ⟨fields.1.trans stop,fields.2.1.trans stop,
          fun j=>(fields.2.2.1 j).trans (congrArg (fun x=>decide (j=Fin.last k) && x) stop)⟩
      · have away : c.headB+Int.ofNat i≠v.headB := by
          rw [addr]
          simp only [Int.ofNat_eq_natCast]
          omega
        rw [overwrite,ite_eq_right away]
        exact ih (by omega) (by omega)
  refine ⟨fun i hi=>touched m (Nat.le_refl _) i hi,?_⟩
  intro t
  induction t with
  | zero => intro _ _ _; rfl
  | succ t ih =>
    intro ht z away
    let v:=R t
    let row:=T v.state (v.tapeA v.headA) (v.tapeB v.headB)
    change stationarySlotPayload (texEpochRecordGuidePos hg) (overwrite v.tapeB v.headB row.writeB z)=_
    have ne : z≠v.headB := by
      rw [atB t (by omega)]
      exact away t (Nat.lt_succ_self _)
    rw [overwrite,ite_eq_right ne]
    exact ih (by omega) z (fun i hi=>away i (by omega))

end TwoTapes.Physical.Preparation
