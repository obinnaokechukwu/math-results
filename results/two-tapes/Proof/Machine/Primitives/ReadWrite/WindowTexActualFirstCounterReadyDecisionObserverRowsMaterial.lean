module
public import WindowTexActualFirstCounterReadyRetRowsMaterial
public import WindowTexOriginalActualMovingLastDecisionTable
public import WindowTexActualSelectedAllLanePhysicalObserverFoldMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original physical fields on every literal first-only corrected
ready28 and decision20 row. The genuine short repaint holds the
old nav word, outer record cap is independent, guide authors keep
the old raw B, and the first index's paid low write keeps F.oldWord.
Decision only reads the counter and authors its independent cue. -/
theorem texActualFirstCounterReadyDecisionObserverRowsMaterial {p a b r k raw:Nat}{alpha beta:Type}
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
    TexActualSelectedPhysicalObserverRowsMaterial (texActualFirstCounterMovingReadyTableMaterial hN hw ha hA hp loB hiB guide F D hg lane) Aobs Bobs ∧
    TexActualSelectedPhysicalObserverRowsMaterial (texOriginalActualMovingLastDecisionTable F D hg lane guide) Aobs Bobs :=by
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
  have short:held (texActualInitialMovingFreshShortAtHighTableMaterial hw ha hA hp loB hiB):=by
    unfold texActualInitialMovingFreshShortAtHighTableMaterial
    exact splice _ _ _ _
      (navRows 1 _ (fun w l h=>aFactor _ _ (texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp w l h).1))
      (splice _ _ _ _ (parkedALeft low) (parkedBRight hiB))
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
  have ret:held (texActualFirstCounterReadyRetTableMaterial (a:=A) F D hg lane):=by
    intro q x y
    unfold texActualFirstCounterReadyRetTableMaterial
    split
    · split
      · exact ⟨rfl,oldFactor _ _ (F.oldPut y true)⟩
      · exact ⟨rfl,rfl⟩
    · split
      · split <;> exact ⟨rfl,rfl⟩
      · split
        · exact ⟨rfl,putGuide _ _⟩
        · exact ⟨rfl,rfl⟩
  have wall:held (texOriginalActualShiftChildRightSeek (a:=A) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))):=by
    intro q x y
    unfold texOriginalActualShiftChildRightSeek
    split <;> exact ⟨rfl,rfl⟩
  have ready:held (texActualFirstCounterMovingReadyTableMaterial hN hw ha hA hp loB hiB guide F D hg lane):=by
    unfold texActualFirstCounterMovingReadyTableMaterial
    exact splice _ _ _ _
      (splice _ _ _ _ (splice _ _ _ _ (splice _ _ _ _ (splice _ _ _ _ wall (cue true))
        (splice _ _ _ _ (parkedBRight guide) leaveRight)) short) cap) ret
  have route:held (phaseSpliceTable (texOriginalRetainedSeekParentRight (a:=A) guide)
      (phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=A) (b:=B)) (texOriginalWritebackParkedBLeftTable F.lo) 1 0) 1 0):=
    splice _ _ _ _ (parkedBRight guide) (splice _ _ _ _ leaveRight (parkedBLeft F.lo))
  have read:held (texOriginalActualLastCounterReadRows (a:=A) F):=by
    intro q x y
    unfold texOriginalActualLastCounterReadRows
    split <;> exact ⟨rfl,rfl⟩
  let retBank:=phaseSpliceTable (taggedSeekTable .b .reverse (fun _ : Fin A=>false)
    (fun w:Fin B=>texEpochLaneGuideRead D hg w lane.castSucc))
    (texOriginalActualShiftRetainedCueRows (a:=A) D hg lane false) (1:Fin 2) (0:Fin 2)
  have retBoth:held (texOriginalActualCounterReturnBoth retBank):=by
    intro q x y
    unfold texOriginalActualCounterReturnBoth
    exact (splice _ _ _ _ (seek _) (cue false)) _ _ _
  have first:held (phaseSpliceTable (texOriginalActualShiftRetainedCueRows (a:=A) D hg lane true)
      (phaseSpliceTable
        (phaseSpliceTable (texOriginalRetainedSeekParentRight (a:=A) guide)
          (phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=A) (b:=B)) (texOriginalWritebackParkedBLeftTable F.lo) 1 0) 1 0)
        (texOriginalActualLastCounterReadRows (a:=A) F) (5:Fin 6) (0:Fin 4)) (1:Fin 2) (0:Fin 10)):=
    splice _ _ _ _ (cue true) (splice _ _ _ _ route read)
  refine ⟨ready,?_⟩
  intro q x y
  unfold texOriginalActualMovingLastDecisionTable texOriginalActualFitStickySplice
  split
  · dsimp only
    split
    · exact retBoth _ _ _
    · split
      · exact retBoth _ _ _
      · exact first _ _ _
  · exact retBoth _ _ _

end TwoTapes.Physical.Preparation
