module
public import WindowTexActualZeroDepositRewindClearWholeRecordMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal six-state actual zero preparation table, factored
only to reduce repeated dependent elaboration. -/
def texActualZeroSixBankMaterial {p h b r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (slotLow : Fin (2*TexOriginalDirectDonorA p h)→Bool) :
    Table 6 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let gr:=texEpochRecordGuidePos hg
  let view:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
  let copy:=texOriginalDirectEndpointDepositTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr
  let body:=texOriginalDirectAViewTable view copy
  let put:=fun (w : Fin (TexEpochRecordGuideSize r)) (f : Bool)=>
      stationarySlotWord (if f then (1:Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w)
  let deposit:=texOriginalDirectDepositLeftPlane gr body slotLow put
  let back:=texActualCoupledRecordRewindMaterial slotLow
  let copyBack:=phaseSpliceTable deposit back (1:Fin 2) (0:Fin 2)
  let clear:=texOriginalLateDirectZeroHeaderTable (a:=2*TexOriginalDirectDonorA p h) hd hr gr
  phaseSpliceTable copyBack clear (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)

end TwoTapes.Physical.Preparation
