module
public import WindowTexActualRootSelectedScratchRulerAMaterial
public import WindowTexActualRootEpochMasterBMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual source is the once chosen protected B master. The
destination is only the existing A scratch short-ruler pair;
the actual deepest A permanent×guide field is the keeper. -/
def texActualRootMasterToScratchCodecMaterial {a base p h : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h) :
    RulerDoubleCodec (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) (2*TexSelectedAllocatorFullA p a) a where
  lowA w:=rulerLowBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  highA w:=rulerHighBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  lowB w:=rulerLowBit (texActualRootScratchRulerReadMaterial ha hA hp w)
  highB w:=rulerHighBit (texActualRootScratchRulerReadMaterial ha hA hp w)
  keptB:=texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp
  putB:=texActualRootScratchRulerPutMaterial hw ha hA hp
  outLow:=by
    intro w lo hi
    have f:=texActualRootScratchRulerPutFieldsMaterial ha0 hN hw ha hA hp w lo hi
    rw [f.1]
    exact (rulerTwoBitsRead lo hi).1
  outHigh:=by
    intro w lo hi
    have f:=texActualRootScratchRulerPutFieldsMaterial ha0 hN hw ha hA hp w lo hi
    rw [f.1]
    exact (rulerTwoBitsRead lo hi).2
  outKept:=by
    intro w lo hi
    exact (texActualRootScratchRulerPutFieldsMaterial ha0 hN hw ha hA hp w lo hi).2

end TwoTapes.Physical.Preparation
