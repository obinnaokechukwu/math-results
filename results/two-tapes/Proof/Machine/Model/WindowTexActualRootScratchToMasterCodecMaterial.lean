module
public import WindowTexActualRootSelectedScratchRulerAMaterial
public import WindowTexActualRootEpochMasterBMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Source is measured current A scratch ruler, destination is
the protected deepest B master. The underlying original base
word is the keeper; all unrelated raw B/header fields are
handled by the separately checked concrete observer. -/
def texActualRootScratchToMasterCodecMaterial {a base p h : Nat}
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h) :
    RulerDoubleCodec (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) base where
  lowA w:=rulerLowBit (texActualRootScratchRulerReadMaterial ha hA hp w)
  highA w:=rulerHighBit (texActualRootScratchRulerReadMaterial ha hA hp w)
  lowB w:=rulerLowBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  highB w:=rulerHighBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  keptB w:=unitRulerOld hbase (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w)
  putB:=texActualRootEpochMasterBPutMaterial hbase h0 hc hb hp hB hd hr hg
  outLow:=by
    intro w lo hi
    exact (texActualRootEpochMasterBPutFieldsMaterial hbase h0 hc hb hp hB hd hr hg w lo hi).1
  outHigh:=by
    intro w lo hi
    exact (texActualRootEpochMasterBPutFieldsMaterial hbase h0 hc hb hp hB hd hr hg w lo hi).2.1
  outKept:=by
    intro w lo hi
    exact (texActualRootEpochMasterBPutFieldsMaterial hbase h0 hc hb hp hB hd hr hg w lo hi).2.2.1

end TwoTapes.Physical.Preparation
