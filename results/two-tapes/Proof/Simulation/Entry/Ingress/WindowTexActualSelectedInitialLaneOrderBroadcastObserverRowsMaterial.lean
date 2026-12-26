module
public import WindowTexActualSelectedAllLanePhysicalObserverFoldMaterial
public import WindowTexActualFirstChildOrderTemplateCustodyMaterial
public import WindowTexActualSelectedBroadcastCohortOneSlotMaterial
public import WindowTexActualSelectedBroadcastReturnToSecondSlotMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected comparator/template writes only its chosen
scratch tuple validity. True native donor protection supplies the
actual old navigation (and any factor such as permanent deepest A)
and all B is read-only on every one of the thirteen literal modes. -/
theorem texActualSelectedInitialLaneOrderObserverRowsMaterial {p a b k g r:Nat}{alpha beta:Type}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G:(Fin (k+1) → Bool)≃Fin r) (hg:0<r) (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k)
    (Aobs:Fin (TexActualSuccessShiftA p a) → alpha) (Bobs:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b) → beta)
    (factor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → Aobs x=Aobs y) :
    TexActualSelectedPhysicalObserverRowsMaterial (texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E lane) Aobs Bobs :=by
  let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
  let enter:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>texEpochLaneGuideRead G hg w lane.castSucc
  let returned:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>(E (texActualFirstReturnBDataMaterial hp hd hh hr (texEpochRecordGuidePos hg) w) lane).2
  have safe:=texActualFirstChildOrderTemplateCustodyMaterial F enter returned
    (texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp)
    (fun reverse=>(texActualFirstChildTemplateLensRowsMaterial hp ha hA E lane returned reverse).1)
  intro q x y
  have held:=safe q x y
  have nav:texActualMovingStageNavReadMaterial hN hw ha hA hp
      ((texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E lane) q x y).writeA=
      texActualMovingStageNavReadMaterial hN hw ha hA hp x:=
    (texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ held.1).2.1
  exact ⟨factor _ _ nav,congrArg Bobs held.2⟩

/-- Genuine reflected broadcast author and every other physical row
of its six-state cohort plus four-state renewal hold the same
original navigation and entire B. The native safe-stamp law is the
only non-read-only A writer used here. -/
theorem texActualSelectedInitialLaneBroadcastObserverRowsMaterial {p a b k g:Nat}{alpha beta:Type}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k)
    (prefB highB lowB:Fin b → Bool)
    (Aobs:Fin (TexActualSuccessShiftA p a) → alpha) (Bobs:Fin b → beta)
    (factor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → Aobs x=Aobs y) :
    TexActualSelectedPhysicalObserverRowsMaterial
      (texActualSelectedBroadcast10TableMaterial h0 hN hw ha hA hp E lane prefB highB lowB) Aobs Bobs :=by
  let A:=TexActualSuccessShiftA p a
  let held {n:Nat}(T:Table n A b):Prop:=TexActualSelectedPhysicalObserverRowsMaterial T Aobs Bobs
  let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
  let high:=fun w=>rulerHighBit (unitRulerBits (nav w))
  let origin:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
  let paint:=texActualSelectedBroadcastPaintTableMaterial hw ha hA hp E lane prefB highB lowB
  let back:=rulerSwapTable (signedRulerDriveTable (b:=A) highB .right .stay false)
  have paintRows:held paint:=by
    intro q x y
    unfold paint texActualSelectedBroadcastPaintTableMaterial texActualBroadcastWritePassTableMaterial
    split
    · have actual:=(texActualSelectedBroadcastSafeStampFieldsMaterial h0 hN hw ha hA hp E lane x
        (prefB y) (highB y) (lowB y) false).1
      exact ⟨factor _ _ actual,rfl⟩
    · exact ⟨rfl,rfl⟩
  have drive (mark:Fin A→Bool)(ma:Motion):held (signedRulerDriveTable mark ma .stay false):=by
    intro q x y
    unfold signedRulerDriveTable
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have backRows:held back:=by
    intro q x y
    unfold back rulerSwapTable signedRulerDriveTable
    dsimp only
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have cohort:held (texActualSelectedBroadcastCohortTableMaterial hN hw ha hA hp E lane prefB highB lowB):=by
    intro q x y
    unfold texActualSelectedBroadcastCohortTableMaterial texActualBroadcastCohortTableMaterial
    dsimp only
    split
    · exact ⟨rfl,rfl⟩
    · exact paintRows 0 x y
    · exact drive high .right 0 x y
    · exact backRows 0 x y
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have renewal:held (texActualSelectedBroadcastReturnToSecondSlotTableMaterial (b:=b) h0 hN hw ha hA hp):=by
    intro q x y
    unfold texActualSelectedBroadcastReturnToSecondSlotTableMaterial
    dsimp only
    split
    · exact drive origin .left 0 x y
    · exact drive high .right 0 x y
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  unfold texActualSelectedBroadcast10TableMaterial
  exact texActualLateBranchSpliceWriteCustodyMaterial _ _ _ _ Aobs Bobs cohort renewal

end TwoTapes.Physical.Preparation
