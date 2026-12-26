module
public import WindowTexActualFirstReturnMirroredShortCapRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine mirror is authored at the one visited caller-high
address. Every other outer payload is preserved, and the new
marker survives all later physical rows, including revisits. -/
theorem texActualFirstReturnMirroredShortCapGuideCustodyMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (put : Fin a→Bool→Bool→Fin a) (lo hi : Fin b→Bool) (lowA : Fin a→Bool)
    (c : Configuration 3 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0) :
    let T:=texActualFirstReturnMirroredShortCapTableMaterial D hg put lo hi lowA
    let R:=run T (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c))
    (∀ t z,z≠c.headB-2 →
      stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t,3≤t→
      texEpochMirrorHighMarker D hg ((R t).tapeB (c.headB-2))=true ∧
      texEpochRecordLeftRead hg ((R t).tapeB (c.headB-2))=true ∧
      ∀ j,texEpochLaneGuideRead D hg ((R t).tapeB (c.headB-2)) j=decide (j=Fin.last k)) := by
  intro T R
  let c0:=texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c
  let old:=texActualFirstReturnResetBankMaterial 1 put lo hi lowA
  let raw:=run old (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c0))
  let haddr:=c.headB-2
  have projected (t : Nat) :
      texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) (R t)=raw t :=
    texEpochGuideProjectedRun hg old T (texActualFirstReturnMirroredShortCapProjectsMaterial D hg put lo hi lowA) (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c)) t
  obtain ⟨rawMode,rawHead,rawUnique⟩:=texActualFirstReturnShortCapPaintEntryTraceMaterial put lo hi lowA c0 entry
  have state (t : Nat) : (R t).state=(raw t).state := congrArg Configuration.state (projected t)
  have head (t : Nat) : (R t).headB=(raw t).headB := congrArg Configuration.headB (projected t)
  have gate : (R 2).state=2 := (state 2).trans rawMode
  have address : (R 2).headB=haddr := (head 2).trans rawHead
  have unique (t : Nat) (h : (R t).state=2) : t=2 := rawUnique t ((state t).symm.trans h)
  let payload:=stationarySlotPayload (h:=b) (texEpochRecordGuidePos hg)
  have unstamped (t : Nat) (notGate : (R t).state≠2) (z : Int) :
      payload ((R (t+1)).tapeB z)=payload ((R t).tapeB z) := by
    let v:=R t
    let row:=old v.state (v.tapeA v.headA) (stationarySlotOld (texEpochRecordGuidePos hg) (v.tapeB v.headB))
    have rowEq : (T v.state (v.tapeA v.headA) (v.tapeB v.headB)).writeB=
        stationarySlotWord (payload (v.tapeB v.headB)) row.writeB := by
      unfold T texActualFirstReturnMirroredShortCapTableMaterial
      dsimp only
      rw [ite_eq_right notGate]
      rfl
    change payload (overwrite v.tapeB v.headB (T v.state (v.tapeA v.headA) (v.tapeB v.headB)).writeB z)=_
    rw [rowEq,overwrite]
    by_cases same : z=v.headB
    · rw [ite_eq_left same]
      exact (stationarySlotPayload_word (texEpochRecordGuidePos hg) _ _).trans (congrArg (fun p=>payload (v.tapeB p)) same.symm)
    · rw [ite_eq_right same]
  have side (t : Nat) (z : Int) (away : z≠haddr) :
      payload ((R t).tapeB z)=payload (c.tapeB z) := by
    induction t with
    | zero=>rfl
    | succ t ih =>
      by_cases stamp : (R t).state=2
      · have eq:=unique t stamp
        have pos : (R t).headB=haddr := by rw [eq]; exact address
        change payload (overwrite (R t).tapeB (R t).headB (T (R t).state ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)).writeB z)=_
        rw [overwrite,ite_eq_right (fun h=>away (h.trans pos))]
        exact ih
      · exact (unstamped t stamp z).trans ih
  have setAt : let w:=(R 3).tapeB haddr
      texEpochMirrorHighMarker D hg w=true ∧ texEpochRecordLeftRead hg w=true ∧
      ∀ j,texEpochLaneGuideRead D hg w j=decide (j=Fin.last k) := by
    let v:=R 2
    let row:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) old v.state (v.tapeA v.headA) (v.tapeB v.headB)
    have rowEq : (T v.state (v.tapeA v.headA) (v.tapeB v.headB)).writeB=texEpochMirrorHighStamp D hg row.writeB true := by
      unfold T texActualFirstReturnMirroredShortCapTableMaterial
      dsimp only
      rw [ite_eq_left gate]
    change let w:=overwrite v.tapeB v.headB (T v.state (v.tapeA v.headA) (v.tapeB v.headB)).writeB haddr
      texEpochMirrorHighMarker D hg w=true ∧ texEpochRecordLeftRead hg w=true ∧
      ∀ j,texEpochLaneGuideRead D hg w j=decide (j=Fin.last k)
    dsimp only
    rw [rowEq,overwrite,ite_eq_left address.symm]
    have fields:=texEpochMirrorHighStampFields D hg row.writeB true
    exact ⟨fields.1,fields.2.1,fun j=> (fields.2.2.1 j).trans (Bool.and_true _)⟩
  have held (i : Nat) : payload ((R (3+i)).tapeB haddr)=payload ((R 3).tapeB haddr) := by
    induction i with
    | zero=>rfl
    | succ i ih=>
      have no : (R (3+i)).state≠2 := fun eq=>by have := unique (3+i) eq; omega
      exact (unstamped (3+i) no haddr).trans ih
  refine ⟨side,?_⟩
  intro t ht
  have clock : 3+(t-3)=t := by omega
  have h:=held (t-3)
  rw [clock] at h
  change stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB haddr)=stationarySlotPayload (texEpochRecordGuidePos hg) ((R 3).tapeB haddr) at h
  have left : texEpochRecordLeftRead hg ((R t).tapeB haddr)=texEpochRecordLeftRead hg ((R 3).tapeB haddr) := by
    unfold texEpochRecordLeftRead
    rw [h]
  have guide (j : Fin (k+1)) : texEpochLaneGuideRead D hg ((R t).tapeB haddr) j=texEpochLaneGuideRead D hg ((R 3).tapeB haddr) j := by
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [h]
  refine ⟨?_,left.trans setAt.2.1,fun j=>(guide j).trans (setAt.2.2 j)⟩
  unfold texEpochMirrorHighMarker
  rw [left,guide]
  exact setAt.1

end TwoTapes.Physical.Preparation
