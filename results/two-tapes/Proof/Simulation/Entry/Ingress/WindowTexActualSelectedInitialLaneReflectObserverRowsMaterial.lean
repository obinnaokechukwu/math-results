module
public import WindowTexActualSelectedAllLanePhysicalObserverFoldMaterial
public import WindowTexActualSuccessShiftMirrorRawControlMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual complete Reflect36 physical rows. The reflected B
writer changes only its selected retained tuple; the inclusive
cap authors only the outer A endpoint; all actual ruler motion
rows are read-only. Original navigation and the independent raw
B control are retained at every physical row. -/
theorem texActualSelectedInitialLaneReflectObserverRowsMaterial {p a b k g r:Nat}{alpha beta:Type}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hg:0<r) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k) (filler:Fin g)
    (Aobs:Fin (TexActualSuccessShiftA p a) → alpha) (Bobs:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b) → beta)
    (aFactor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → Aobs x=Aobs y)
    (bFactor:∀ x y,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) y) → Bobs x=Bobs y) :
    TexActualSelectedPhysicalObserverRowsMaterial
      (texActualSelectedFirstReflect36TableMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler) Aobs Bobs :=by
  let A:=TexActualSuccessShiftA p a
  let B:=TexEpochRecordGuideSize r*TexFixedArithFullB p b
  let gr:=texEpochRecordGuidePos hg
  let held {n:Nat}(T:Table n A B):Prop:=TexActualSelectedPhysicalObserverRowsMaterial T Aobs Bobs
  let hiB:=fun w=>rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
  let loB:=fun w=>rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
  let origin:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
  let high:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  have splice {n m:Nat}(X:Table n A B)(Y:Table m A B)(gate:Fin n)(launch:Fin m)(x:held X)(y:held Y):
      held (phaseSpliceTable X Y gate launch):=
    texActualLateBranchSpliceWriteCustodyMaterial X Y gate launch Aobs Bobs x y
  have drive (mark:Fin A→Bool)(ma mb:Motion)(last:Bool):held (signedRulerDriveTable mark ma mb last):=by
    intro q x y
    unfold signedRulerDriveTable
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have swap (mark:Fin B→Bool)(ma mb:Motion)(last:Bool):held (rulerSwapTable (signedRulerDriveTable (b:=A) mark ma mb last)):=by
    intro q x y
    unfold rulerSwapTable signedRulerDriveTable
    dsimp only
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have mirror:held (texActualSelectedFirstDisplacementMirrorTableMaterial hp ha hA hd hh hr E lane hg filler):=by
    intro q x y
    unfold texActualSelectedFirstDisplacementMirrorTableMaterial texOriginalFixedGuidePlaneOldTable texOriginalSaveIncomingLaneSignedTable
    dsimp only
    split
    · refine ⟨rfl,bFactor _ _ ?_⟩
      rw [stationarySlotOld_word]
      exact texEpochMirrorRawControlPutHeld hp hd hh hr _ _
    · refine ⟨rfl,bFactor _ _ ?_⟩
      rw [stationarySlotOld_word]
  have front:held (texActualSelectedFirstReflectRewindTableMaterial hp ha hA hd hh hr E lane hg filler):=by
    unfold texActualSelectedFirstReflectRewindTableMaterial
    exact splice _ _ _ _ mirror (drive low .left .right false)
  have capPut (x:Fin A)(mark:Bool):Aobs (texEpochSlotOneWindowCapPut x mark)=Aobs x:=by
    apply aFactor
    unfold texActualMovingStageNavReadMaterial
    rw [(texEpochSlotOneWindowCapPutFields x mark).2]
  have clearPair:held (texEpochSlotOneWindowCapClearPair hiB loB):=by
    unfold texEpochSlotOneWindowCapClearPair
    apply splice
    · intro q x y
      unfold texSlotNavPaintPassTable
      split
      · exact ⟨capPut _ _,rfl⟩
      · exact ⟨rfl,rfl⟩
    · exact swap _ _ _ _
  have clearPairs (n:Nat):held (texEpochSlotOneWindowCapClearPairs hiB loB n):=by
    induction n with
    | zero=>exact clearPair
    | succ n ih=>
      unfold texEpochSlotOneWindowCapClearPairs
      exact splice _ _ _ _ ih clearPair
  have mark:held (texEpochSlotOneFinalWindowCapTable (p:=p) (a:=a) (b:=B)):=by
    intro q x y
    unfold texEpochSlotOneFinalWindowCapTable
    split
    · exact ⟨capPut _ _,rfl⟩
    · exact ⟨rfl,rfl⟩
  have cap:held (texActualSelectedSlotOneInclusiveCapTableMaterial h0 hN hw ha hA hp hiB loB):=by
    unfold texActualSelectedSlotOneInclusiveCapTableMaterial
    exact splice _ _ _ _ (splice _ _ _ _ (clearPairs 5) mark) (drive origin .left .stay false)
  have advance:held (texActualAdvanceFirstSlotTableMaterial high):=by
    unfold texActualAdvanceFirstSlotTableMaterial
    exact splice _ _ _ _ (drive high .right .stay false) (swap _ _ _ _)
  unfold texActualSelectedFirstReflect36TableMaterial texActualSelectedFirstReflectCapTableMaterial
  exact splice _ _ _ _ (splice _ _ _ _ front cap) advance

end TwoTapes.Physical.Preparation
