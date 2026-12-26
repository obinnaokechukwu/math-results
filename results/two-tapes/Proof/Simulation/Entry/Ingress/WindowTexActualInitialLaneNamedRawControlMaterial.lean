module
public import WindowTexActualInitialLaneFrontReceiptMaterial
public import WindowTexActualInitialLaneMiddleReceiptMaterial
public import WindowTexActualInitialLaneTailReceiptMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Given the actual consecutive named front and middle traces (linked by the very
same reached broadcast configuration), construct the actual measured tail. The
only subsequent clocks are genuine existential clear/trailing coordinates. -/
theorem texActualInitialLaneNamedRawControlMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (negative lastLane : Bool)
    (F0 : TexActualInitialLaneFrontTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (F : TexActualInitialLaneMiddleTraceMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (Q : TexActualInitialLaneTailTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (same : F.seed=F0.broadcasted) (tailSame : Q.seed=phaseSpliceView (0:Fin 2) F.advanced)
    (A1 Dp Bc B0 mirror sign start trailing W : Int) (K N m L q used j j2 : Nat)
    (ownsA ownsB : Int→Prop)
    (front : TexActualInitialLaneFrontReceiptMaterial h0 hN hw ha hA hp hb hB hd hh hr hg E lane F0
      A1 Dp Bc B0 K N m L q used ownsA ownsB)
    (middle : TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane F F0.seed.tapeB A1 Dp mirror sign K m L ownsA ownsB)
    (tail : TexActualInitialLaneTailReceiptMaterial hp hd hh hr G hg E lane filler negative Q
      A1 Dp start trailing W K N m L used j j2 ownsA ownsB)
    (reflectRaw : ∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (F0.reflected.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (F0.seed.tapeB z)))
    (stageRaw : ∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (Q.staged.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (Q.cleared.tapeB z))) :
    ∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (Q.returned.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (F0.seed.tapeB z)) := by
  have seedB : Q.seed.tapeB=F.advanced.tapeB := by rw [tailSame]; rfl
  have cleanEq : F.seed.tapeB=F0.reflected.tapeB := by rw [same]; exact front.bEcho
  have finalEcho : Q.returned.tapeB=Q.staged.tapeB := congrArg Configuration.tapeB tail.backPose
  intro z
  rw [finalEcho,stageRaw z,(tail.clearHeld z).1,seedB,(middle.highHeld z).1,middle.signRaw z,middle.cleanRaw z,cleanEq]
  exact reflectRaw z

end TwoTapes.Physical.Preparation
