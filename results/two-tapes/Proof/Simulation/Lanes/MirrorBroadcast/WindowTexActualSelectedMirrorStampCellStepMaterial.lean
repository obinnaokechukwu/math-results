module
public import WindowTexActualSelectedStartupMirrorStampMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual mirror marker single-cell recurrence. Its only writer is
the literal selected producing row, indexed by the exact raw
configuration before/after that paid tick. No external trace. -/
theorem texActualSelectedMirrorStampCellStep {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat)
    (c : Configuration q a (TexEpochRecordGuideSize r*b)) (t : Nat) (z : Int) :
    let T:=texActualSelectedStartupMirrorStampTable D hg raw base
    let R:=run T c
    let old:=run raw (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c)
    let event:=texActualSelectedMirrorDepositOutput base (old t).state (old (t+1)).state
    texEpochMirrorHighMarker D hg ((R (t+1)).tapeB z)=
      if z=(old t).headB then
        if event then decide ((old (t+1)).state.val=base+1) else texEpochMirrorHighMarker D hg ((R t).tapeB z)
      else texEpochMirrorHighMarker D hg ((R t).tapeB z) := by
  intro T R old event
  let x:=R t
  let aWord:=x.tapeA x.headA
  let bWord:=x.tapeB x.headB
  let rawRow:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw x.state aWord bWord
  have projection (i : Nat) : texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) (R i)=old i :=
    texActualSelectedStartupMirrorProjectedRun D hg raw base c i
  have before : x.state=(old t).state := congrArg Configuration.state (projection t)
  have head : x.headB=(old t).headB := congrArg Configuration.headB (projection t)
  have after : rawRow.state=(old (t+1)).state := by
    have h:=congrArg Configuration.state (projection (t+1))
    change (T x.state aWord bWord).state=(old (t+1)).state at h
    exact h
  have marker : texEpochMirrorHighMarker D hg (T x.state aWord bWord).writeB=
      if texActualSelectedMirrorDepositOutput base x.state rawRow.state then
        decide (rawRow.state.val=base+1) else texEpochMirrorHighMarker D hg bWord :=
    texActualSelectedStartupMirrorStampRow D hg raw base x.state aWord bWord
  rw [before,after] at marker
  change texEpochMirrorHighMarker D hg
      (overwrite x.tapeB x.headB (T x.state aWord bWord).writeB z)=_
  rw [←head]
  by_cases hit : z=x.headB
  · simp only [overwrite,hit,ite_true]
    rw [before]
    exact marker
  · simp only [overwrite,ite_eq_right hit]
    rfl

end TwoTapes.Physical.Preparation
