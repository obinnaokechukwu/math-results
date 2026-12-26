module
public import WindowTexActualMovingSuccessContinuationTableMaterial
public import WindowTexActualFirstCounterReadyDecisionObserverRowsMaterial
public import WindowTexActualSelectedAllLanePhysicalObserverFoldMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

-- Actual success49 protects the original A header and independent B header on every row.
theorem texActualMovingSuccessContinuationObserverRowsMaterial {p a b r k raw:Nat}{alpha beta:Type}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (loB hiB guide:Fin (TexEpochRecordGuideSize r*b) → Bool)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (D:(Fin (k+1) → Bool)≃Fin r) (hg:0<r) (lane:Fin k)
    (Aobs:Fin (TexActualSuccessShiftA p a) → alpha)
    (Bobs:Fin (TexEpochRecordGuideSize r*b) → beta)
    (aFactor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → Aobs x=Aobs y)
    (rawFactor:∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y → Bobs x=Bobs y)
    (oldFactor:∀ x y,F.oldWord x=F.oldWord y → Bobs x=Bobs y) :
    TexActualSelectedPhysicalObserverRowsMaterial
      (texActualMovingSuccessContinuationTableMaterial hN hw ha hA hp F loB hiB guide D hg lane) Aobs Bobs :=by
  let A:=TexActualSuccessShiftA p a
  let B:=TexEpochRecordGuideSize r*b
  let held {n:Nat}(T:Table n A B):Prop:=TexActualSelectedPhysicalObserverRowsMaterial T Aobs Bobs
  let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  have splice {n m:Nat}(X:Table n A B)(Y:Table m A B)(gate:Fin n)(launch:Fin m)(x:held X)(y:held Y):
      held (phaseSpliceTable X Y gate launch):=
    texActualLateBranchSpliceWriteCustodyMaterial X Y gate launch Aobs Bobs x y
  have navRows (K:Nat)(put:Fin A→Bool→Bool→Fin A)
      (hold:∀ w l h,Aobs (put w l h)=Aobs w):held (texSlotKNavTable K put loB hiB):=by
    intro q x y
    unfold texSlotKNavTable
    split
    · dsimp only
      unfold texSlotNavPaintPassTable
      rw [ite_eq_left (rfl:((0:Fin 2)=0))]
      exact ⟨hold _ _ _,rfl⟩
    · exact ⟨rfl,rfl⟩
  have parkedALeft (mark:Fin A→Bool):held (texOriginalWritebackParkedALeftTable (b:=B) mark):=by
    intro q x y
    unfold texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have parkedBLeft (mark:Fin B→Bool):held (texOriginalWritebackParkedBLeftTable (a:=A) mark):=by
    intro q x y
    unfold texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have parkedBRight (mark:Fin B→Bool):held (texOriginalRetainedSeekParentRight (a:=A) mark):=by
    intro q x y
    unfold texOriginalRetainedSeekParentRight
    split <;> exact ⟨rfl,rfl⟩
  have leaveRight:held texOriginalRetainedLeaveRightGuide:=by
    intro q x y
    unfold texOriginalRetainedLeaveRightGuide
    split <;> exact ⟨rfl,rfl⟩
  have seek (mark:Fin B→Bool):held (taggedSeekTable .b .reverse (fun _ : Fin A=>false) mark):=by
    intro q x y
    unfold taggedSeekTable
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have putGuide (y:Fin B)(f:Bool):Bobs (texEpochLaneGuidePut D hg y lane.castSucc f)=Bobs y:=
    rawFactor _ _ (texEpochLaneGuidePutFields D hg y lane.castSucc f).2.2.2
  have cue (f:Bool):held (texOriginalActualShiftRetainedCueRows (a:=A) D hg lane f):=by
    intro q x y
    unfold texOriginalActualShiftRetainedCueRows
    split
    · exact ⟨rfl,putGuide _ _⟩
    · exact ⟨rfl,rfl⟩
  have seekHigh:held (texOriginalSiblingCounterHighSeek (a:=A) F.hi):=by
    intro q x y
    unfold texOriginalSiblingCounterHighSeek
    split <;> exact ⟨rfl,rfl⟩
  have short:held (texActualMovingNextSlotShortGuideTableMaterial hN hw ha hA hp F loB hiB):=by
    unfold texActualMovingNextSlotShortGuideTableMaterial
    exact splice _ _ _ _
      (splice _ _ _ _ seekHigh
        (splice _ _ _ _
          (navRows 1 _ (fun w l h=>aFactor _ _ (texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp w l h).1))
          (splice _ _ _ _ (parkedALeft low) (parkedBRight hiB))))
      (parkedBLeft F.lo)
  have capPut (w:Fin A)(f:Bool):Aobs (texEpochSlotOneWindowCapPut w f)=Aobs w:=by
    apply aFactor
    unfold texActualMovingStageNavReadMaterial
    rw [(texEpochSlotOneWindowCapPutFields w f).2]
  have finish:held (texOriginalDirectFinishFreshRecordHigh (b:=B) (fun w:Fin A=>texEpochSlotOneWindowCapPut w true)):=by
    intro q x y
    unfold texOriginalDirectFinishFreshRecordHigh
    split
    · exact ⟨rfl,rfl⟩
    · split
      · exact ⟨capPut _ _,rfl⟩
      · exact ⟨rfl,rfl⟩
  have cap:held (texActualMovingFreshCapAtShortTableMaterial loB hiB slotLow):=by
    unfold texActualMovingFreshCapAtShortTableMaterial
    exact splice _ _ _ _ (splice _ _ _ _ (navRows 4 _ (fun w _ _=>capPut w false)) finish) (parkedALeft slotLow)
  have savedSeek:held (texOriginalActualSavedLeftSeekRows (a:=A) (b:=b) hg):=by
    intro q x y
    unfold texOriginalActualSavedLeftSeekRows
    split <;> exact ⟨rfl,rfl⟩
  have savedErase:held (texOriginalActualSavedLeftRows (a:=A) (b:=b) hg false):=by
    intro q x y
    unfold texOriginalActualSavedLeftRows
    split
    · exact ⟨rfl,rawFactor _ _ (texEpochRecordLeftPutFields hg y false).2.2⟩
    · exact ⟨rfl,rfl⟩
  have flag:held (texOriginalActualPostShiftFlagTable (a:=TexSelectedAllocatorFullA p a) (b:=B) true):=by
    intro q x y
    unfold texOriginalActualPostShiftFlagTable
    split
    · refine ⟨aFactor _ _ ?_,rfl⟩
      unfold texActualMovingStageNavReadMaterial
      rw [stationarySlotOld_word]
    · exact ⟨rfl,rfl⟩
  have retire:held (texOriginalActualRetireSavedAndFlagTable (a:=TexSelectedAllocatorFullA p a) (b:=b) hg true):=by
    unfold texOriginalActualRetireSavedAndFlagTable
    exact splice _ _ _ _ (splice _ _ _ _ savedSeek savedErase) flag
  have counter:held (texSlotCounterAdvanceTable (a:=A) F):=by
    intro q x y
    unfold texSlotCounterAdvanceTable
    split
    · exact ⟨rfl,oldFactor _ _ (F.oldPut _ _)⟩
    · split <;> exact ⟨rfl,rfl⟩
  have resume:held (texOriginalResumeNextSlotLowTable (b:=B) slotLow):=by
    intro q x y
    unfold texOriginalResumeNextSlotLowTable
    split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩
  have advance:held (texOriginalActualMovingAdvanceAfterShiftTable F guide slotLow):=by
    unfold texOriginalActualMovingAdvanceAfterShiftTable
    exact splice _ _ _ _
      (splice _ _ _ _
        (splice _ _ _ _ (parkedBRight guide) (splice _ _ _ _ leaveRight (parkedBLeft F.lo)))
        counter) resume
  have ready:held (texActualMovingFreshNextReadyTableMaterial hN hw ha hA hp F loB hiB D hg lane):=by
    unfold texActualMovingFreshNextReadyTableMaterial
    exact splice _ _ _ _ (splice _ _ _ _ (splice _ _ _ _ short seekHigh) cap)
      (splice _ _ _ _ (seek _) (cue false))
  unfold texActualMovingSuccessContinuationTableMaterial
  exact splice _ _ _ _ (splice _ _ _ _ (splice _ _ _ _ (cue true) retire) advance) ready

end TwoTapes.Physical.Preparation
