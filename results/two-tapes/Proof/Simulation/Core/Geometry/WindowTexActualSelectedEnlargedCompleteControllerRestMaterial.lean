module
public import WindowTexActualSelectedEnlargedCorrectedMovingEntryReturnRestMaterial
public import WindowTexActualSelectedEnlargedCompleteLateDirectMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The selected actual controller rest is chosen once: concrete
late and failed direct rows, moving returned readback/decision,
moving child entry, corrected first-only ready, saver/incoming,
fit, successful shift, and physical post. This same rest goes
beneath the actual range8 all-lane and first comparator overlays
from outset. It does not identify any old whole P. The underlying
remaining rows are explicitly fixed by the argument. -/
def texActualSelectedEnlargedCompleteControllerRestMaterial {q p a b k g r : Nat}
    (hk : 0<k) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<r) (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (blocks K allLanes ingress : Nat) :
    let movingCopy:=texOriginalActualMovingFullReturnCount K k+20
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy (texActualDetectorAllFitCount k)
      (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1)) allLanes ingress
    (Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) →
    Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  fun rest=>
    let movingCopy:=texOriginalActualMovingFullReturnCount K k+20
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy (texActualDetectorAllFitCount k)
      (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1)) allLanes ingress
    let late:=texActualSelectedEnlargedCompleteLateDirectMaterial W hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg E filler rest
    texActualSelectedEnlargedCorrectedMovingEntryReturnRestMaterial hk ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E filler
      blocks K allLanes ingress late

end TwoTapes.Physical.Preparation
