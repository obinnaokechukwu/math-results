module
public import WindowTexActualFirstReturnCue79Material
public import WindowTexActualLateBranchNineteenAllPrefixCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Physical custody on every literal row of the attained cue67
continuation. Source staging changes only its actual tuple/edge;
entering-cue author changes only the outer guide; returned tuple
writer preserves the independent old header control. Observers
are factored through those actual physical fields. -/
theorem texActualFirstReturnCueLocalRawObserverRowsMaterial
    {a b p h k g:Nat}{alpha beta:Type}
    (hk:0<k) (G:(Fin (k+1) → Bool)≃Fin h) (hg:0<h)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E:Fin p≃(Fin k → Fin g×Bool))
    (bp token first last:Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) → Bool)
    (mark:Fin (TexOriginalSharedFrameB p b) → Fin k → Bool)
    (recordEnd:Fin (TexOriginalSharedFrameB p b) → Bool)
    (low:Fin (2*TexSelectedAllocatorFullA p a) → Bool)
    (Aobs:Fin (2*TexSelectedAllocatorFullA p a) → alpha)
    (Bobs:Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) → beta)
    (oldA:∀ x y,stationaryTaggedSlotOld hp (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp
      (stationarySlotOld (by decide:0<2) x))=
      stationaryTaggedSlotOld hp (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp
      (stationarySlotOld (by decide:0<2) y)) → Aobs x=Aobs y)
    (rawB:∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y → Bobs x=Bobs y)
    (tupleB:∀ w v,Bobs (texActualFirstReturnTuplePutMaterial hp hd hh hr (texEpochRecordGuidePos hg) E w v)=Bobs w) :
    let T:=texActualFirstReturnCueLocalTableMaterial hk G hg hp hd hh hr E bp token first last mark recordEnd low
    ∀ q x y,Aobs (T q x y).writeA=Aobs x ∧ Bobs (T q x y).writeB=Bobs y :=by
  intro T
  let A:=2*TexSelectedAllocatorFullA p a
  let B:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b
  let gr:=texEpochRecordGuidePos hg
  let view:=texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp
  let dataB:=texActualFirstReturnBDataMaterial hp hd hh hr gr
  let endB:=texActualFirstReturnBEndMaterial hd hh hr gr
  let projectA:=fun w:Fin A=>view (stationarySlotOld (by decide:0<2) w)
  let edge:=fun w=>stationaryTaggedSlotLast (projectA w)
  let data:=fun w=>stationaryTaggedSlotData hp (projectA w)
  let held {n:Nat} (V:Table n A B):Prop:=
    ∀ q x y,Aobs (V q x y).writeA=Aobs x ∧ Bobs (V q x y).writeB=Bobs y
  have splice {n m:Nat}(U:Table n A B)(V:Table m A B)(atStop:Fin n)(launch:Fin m)
      (left:held U)(right:held V):held (phaseSpliceTable U V atStop launch):=
    texActualLateBranchSpliceWriteCustodyMaterial U V atStop launch Aobs Bobs left right
  have seek (stop:Fin B→Bool):held (taggedSeekTable .b .reverse (fun _ : Fin A=>false) stop):=by
    intro q x y
    unfold taggedSeekTable
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have inlet:held (texActualFirstReturnChildRecordInletTableMaterial token last):=by
    intro q x y
    unfold texActualFirstReturnChildRecordInletTableMaterial
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have stage:held (texActualFirstReturnSourceStageOuterTableMaterial hp view dataB endB):=by
    intro q x y
    unfold texActualFirstReturnSourceStageOuterTableMaterial texActualSelectedOuterAOldTable texActualFirstReturnSourceStageTableMaterial
    dsimp only
    split
    · split
      · refine ⟨oldA _ _ ?_,rfl⟩
        rw [stationarySlotOld_word,Equiv.apply_symm_apply]
        exact (stationaryTaggedSlotPutFields hp _ _ _).1
      · refine ⟨oldA _ _ ?_,rfl⟩
        rw [stationarySlotOld_word,Equiv.apply_symm_apply]
        exact (stationaryTaggedSlotPutFields hp _ _ _).1
    · refine ⟨oldA _ _ ?_,rfl⟩
      rw [stationarySlotOld_word]
  have drive:held (signedRulerDriveTable low .left .left false):=by
    intro q x y
    unfold signedRulerDriveTable
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have stageRewind:held (texActualFirstReturnStageAndRewindTableMaterial (a:=a) hp hd hh hr gr token last low):=by
    unfold texActualFirstReturnStageAndRewindTableMaterial
    exact splice _ _ _ _ (splice _ _ _ _ inlet stage) drive
  have rev:held (texActualFirstReturnPositiveHeaderReverseTableMaterial (a:=A) first):=by
    unfold texActualFirstReturnPositiveHeaderReverseTableMaterial
    apply splice
    · intro q x y
      unfold texActualFirstReturnOneLeftTableMaterial
      split <;> exact ⟨rfl,rfl⟩
    · exact seek first
  have twoLeft:held texActualFirstReturnTwoLeftTableMaterial:=by
    intro q x y
    unfold texActualFirstReturnTwoLeftTableMaterial
    split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩
  have parentHeader:held (texActualFirstReturnParentHeaderTableMaterial bp token last):=by
    unfold texActualFirstReturnParentHeaderTableMaterial
    exact splice _ _ _ _ (splice _ _ _ _ twoLeft (seek bp)) inlet
  have cue:held (texActualFirstReturnEnteringCueTableMaterial (a:=A) G hg mark recordEnd):=by
    intro q x y
    unfold texActualFirstReturnEnteringCueTableMaterial
    dsimp only
    have Bkeep:=rawB _ _ (texActualFirstReturnEnteringCuePutFieldsMaterial G hg mark y).2.2
    unfold taggedSeekTable
    split
    · split <;> exact ⟨rfl,Bkeep⟩
    · exact ⟨rfl,Bkeep⟩
  have cueHome:held (texActualFirstReturnEnteringCueHomeTableMaterial (a:=A) hk G hg mark recordEnd):=by
    unfold texActualFirstReturnEnteringCueHomeTableMaterial
    exact splice _ _ _ _ cue (seek _)
  have aHome:held (texOriginalWritebackParkedALeftTable (b:=B) low):=by
    intro q x y
    unfold texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have bHome:held (texOriginalWritebackParkedBLeftTable (a:=A) bp):=by
    intro q x y
    unfold texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have half:held (texActualFirstReturnHalfRecordHomeTableMaterial edge low):=by
    unfold texActualFirstReturnHalfRecordHomeTableMaterial
    apply splice
    · intro q x y
      unfold texActualFirstReturnHalfRecordLeftTableMaterial
      split
      · exact ⟨rfl,rfl⟩
      · split
        · exact ⟨rfl,rfl⟩
        · split <;> exact ⟨rfl,rfl⟩
    · exact aHome
  have dest:held (texActualFirstReturnParentDestinationCueTableMaterial hk G hg bp token last mark recordEnd edge low):=by
    unfold texActualFirstReturnParentDestinationCueTableMaterial
    exact splice _ _ _ _ (splice _ _ _ _ parentHeader cueHome) half
  have write:held (texActualFirstReturnTupleWriteTableMaterial data edge (texActualFirstReturnTuplePutMaterial hp hd hh hr gr E)):=by
    intro q x y
    unfold texActualFirstReturnTupleWriteTableMaterial
    split
    · split <;> exact ⟨rfl,tupleB _ _⟩
    · exact ⟨rfl,rfl⟩
  have destWrite:held (texActualFirstReturnCueDestinationWriteTableMaterial (a:=a) hk G hg hp hd hh hr E bp token last mark recordEnd low):=by
    unfold texActualFirstReturnCueDestinationWriteTableMaterial
    exact splice _ _ _ _ dest write
  have homes:held (texActualFirstReturnHomesHeaderBankMaterial low bp token last):=by
    unfold texActualFirstReturnHomesHeaderBankMaterial
    exact splice _ _ _ _ (splice _ _ _ _ aHome bHome) inlet
  have tail:held (texActualFirstReturnCueWriteHomesHeaderTableMaterial (a:=a) hk G hg hp hd hh hr E bp token last mark recordEnd low):=by
    unfold texActualFirstReturnCueWriteHomesHeaderTableMaterial
    exact splice _ _ _ _ destWrite homes
  have choose:held (texActualFirstReturnTokenChoiceTableMaterial (a:=A) token):=by
    intro q x y
    unfold texActualFirstReturnTokenChoiceTableMaterial
    split <;> exact ⟨rfl,rfl⟩
  unfold T texActualFirstReturnCueLocalTableMaterial texActualFirstReturnTokenBranchesTableMaterial
  exact splice _ _ _ _ (splice _ _ _ _ choose (splice _ _ _ _ stageRewind tail))
    (splice _ _ _ _ (splice _ _ _ _ stageRewind rev) tail)

end TwoTapes.Physical.Preparation
