module
public import WindowTexActualFirstDirectZeroPreparedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal fixed zero13 bank from the actual measured staged
zero child and original first-direct code1. The same physical
old fields and slot low are static, not a future path. -/
def texActualFirstDirectZeroThirteenBankMaterial {p h b r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (slotLow : Fin (2*TexOriginalDirectDonorA p h)→Bool) :
    Table 13 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let gr:=texEpochRecordGuidePos hg
  let T:=texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
  let view:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
  let copy:=texOriginalDirectEndpointDepositTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr
  let body:=texOriginalDirectAViewTable view copy
  let put:=fun (w : Fin (TexEpochRecordGuideSize r)) (f : Bool)=>
    stationarySlotWord (if f then (1:Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w)
  let deposit:=texOriginalDirectDepositLeftPlane gr body slotLow put
  let back:=texActualCoupledRecordRewindMaterial slotLow
  let copyBack:=phaseSpliceTable deposit back (1:Fin 2) (0:Fin 2)
  let clear:=texOriginalLateDirectZeroHeaderTable (a:=2*TexOriginalDirectDonorA p h) hd hr gr
  let prep:=phaseSpliceTable copyBack clear (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
  let S:=phaseSpliceTable T prep (3:Fin 4) (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))
  let midStop:=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))
  let op:=texOriginalFixedGuidePlaneOldTable gr (texParentFirstDirectAuthor (a:=2*TexOriginalDirectDonorA p h) hr)
  phaseSpliceTable S op midStop (0:Fin 3)

end TwoTapes.Physical.Preparation
