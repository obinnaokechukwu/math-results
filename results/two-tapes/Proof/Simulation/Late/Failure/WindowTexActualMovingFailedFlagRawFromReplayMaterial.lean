module
public import WindowTexOriginalActualRetireSavedAndFlag
public import WindowTexActualR6MovingPostFlagTablesMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual failed flag raw physical result is read from its
same local six-state measured run, under an exact paid retag
equality. The retag changes only control, not heads or words. -/
theorem texActualMovingFailedFlagRawFromReplayMaterial {q a b r k:Nat}
    (D:(Fin (k+1)→Bool)≃Fin r) (hg:0<r)
    (reached final:Configuration q (2*a) (TexEpochRecordGuideSize r*b))
    (output:Fin 6→Fin q) (Aj W:Int) (m:Nat) (mp:0<m)
    (atA:reached.headA=Aj) (atWall:reached.headB=W+Int.ofNat (6*m))
    (chart:∀i≤m+1,texEpochRecordLeftRead hg (reached.tapeB (reached.headB+Int.ofNat i))=decide (i=m+1))
    (ownsA ownsB writesA writesB:Int→Prop)
    (grantA:ownsA Aj∧writesA Aj) (lease:∀ i≤m+1,ownsB (reached.headB+Int.ofNat i))
    (grantB:writesB (W+Int.ofNat (7*m+1))):
    let c:=phaseSpliceView (0:Fin 2) reached
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
    let T:=texOriginalActualRetireSavedAndFlagTable (a:=a) hg false
    final=texActualMovingRetagCfgMaterial output (run T seed (m+4)) →
    final.headA=Aj ∧ final.headB=W+Int.ofNat (7*m+1) ∧
      texEpochRecordLeftRead hg (final.tapeB (W+Int.ofNat (7*m+1)))=false ∧
      stationarySlotPayload (by decide:0<2) (final.tapeA Aj)=1 ∧
      (∀ z,stationarySlotOld (by decide:0<2) (final.tapeA z)=stationarySlotOld (by decide:0<2) (reached.tapeA z)) ∧
      (∀ z,z≠Aj→final.tapeA z=reached.tapeA z) ∧
      (∀ z,z≠W+Int.ofNat (7*m+1)→final.tapeB z=reached.tapeB z) ∧
      (∀ z l,texEpochLaneGuideRead D hg (final.tapeB z) l=texEpochLaneGuideRead D hg (reached.tapeB z) l) ∧
      (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (final.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (reached.tapeB z)) := by
  intro c seed T endpoint
  obtain ⟨_,_,headA,headB,clear,flag,oldA,offA,offB,guideB,oldB⟩:=
    texOriginalActualRetireSavedAndFlag D hg false c rfl Aj W m mp atA atWall chart ownsA ownsB writesA writesB grantA lease grantB
  rw [endpoint]
  exact ⟨headA,headB,clear,flag,oldA,offA,offB,guideB,oldB⟩

end TwoTapes.Physical.Preparation
