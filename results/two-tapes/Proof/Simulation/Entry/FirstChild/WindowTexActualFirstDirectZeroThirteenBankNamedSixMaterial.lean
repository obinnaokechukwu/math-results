module
public import WindowTexActualFirstDirectZeroThirteenBankMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal fixed zero13 bank from the actual measured staged
zero child and original first-direct code1. The same physical
old fields and slot low are static, not a future path. -/
def texActualFirstDirectZeroThirteenBankNamedSixMaterial {p h b r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (slotLow : Fin (2*TexOriginalDirectDonorA p h)→Bool) :
    Table 13 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let gr:=texEpochRecordGuidePos hg
  let T:=texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
  let prep:=texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
  let S:=phaseSpliceTable T prep (3:Fin 4) (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))
  let midStop:=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))
  let op:=texOriginalFixedGuidePlaneOldTable gr (texParentFirstDirectAuthor (a:=2*TexOriginalDirectDonorA p h) hr)
  phaseSpliceTable S op midStop (0:Fin 3)


/-- The distinct named source is literally the same fixed existing physical thirteen-mode table. -/
theorem texActualFirstDirectZeroThirteenBankNamedSixEqMaterial {p h b r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (slotLow : Fin (2*TexOriginalDirectDonorA p h)→Bool) :
    texActualFirstDirectZeroThirteenBankMaterial (h:=h) hp hd hh hr hg guide slotLow=
      texActualFirstDirectZeroThirteenBankNamedSixMaterial (h:=h) hp hd hh hr hg guide slotLow := rfl

end TwoTapes.Physical.Preparation
