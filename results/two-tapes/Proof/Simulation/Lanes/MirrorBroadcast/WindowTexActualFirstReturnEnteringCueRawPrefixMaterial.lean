module
public import WindowTexActualFirstReturnEnteringCueRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every actual measured cue-author prefix is a literal old
forward seek in its original raw B projection. The independent
end marker is read from its existing physical raw body. -/
theorem texActualFirstReturnEnteringCueRawPrefixMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (mark : Fin b→Fin k→Bool) (recordEnd : Fin b→Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (n : Nat) (positive : 0<n) (entry : c.state=0)
    (chart : ∀ i<n,recordEnd (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i)))=decide (i+1=n))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i<n,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualFirstReturnEnteringCueTableMaterial D hg mark recordEnd
    let R:=run T c
    ∀ t≤n,(R t).state=(if t=n then 1 else 0) ∧
      (R t).headA=c.headA ∧ (R t).headB=c.headB+Int.ofNat (min t (n-1)) ∧
      (R t).tapeA=c.tapeA ∧
      (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z)=
       stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
      ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro T R t cap
  let old:=taggedSeekTable .b .forward (fun _ : Fin a=>false) recordEnd
  let c0:=texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c
  let P:=run old c0
  have actual : texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) (R t)=P t :=
    texEpochGuideProjectedRun hg old T (texActualFirstReturnEnteringCueProjectsMaterial D hg mark recordEnd) c t
  obtain ⟨frames,_early,_done⟩:=runTaggedSeek .b .forward (fun _ : Fin a=>false) recordEnd c0 n positive entry
    chart ownsA ownsB (fun _ _=>park) lease
  obtain ⟨state,headA,headB,tapeA,tapeB,ownA,ownB⟩:=frames t cap
  have s : (R t).state=(P t).state := congrArg Configuration.state actual
  have aPos : (R t).headA=(P t).headA := congrArg Configuration.headA actual
  have bPos : (R t).headB=(P t).headB := congrArg Configuration.headB actual
  have aTape : (R t).tapeA=(P t).tapeA := congrArg Configuration.tapeA actual
  have bTape : (fun z=>stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z))=(P t).tapeB :=
    congrArg Configuration.tapeB actual
  refine ⟨s.trans state,aPos.trans headA,bPos.trans headB,aTape.trans tapeA,?_,aPos.symm ▸ ownA,bPos.symm ▸ ownB⟩
  intro z
  exact congrFun (bTape.trans tapeB) z

end TwoTapes.Physical.Preparation
