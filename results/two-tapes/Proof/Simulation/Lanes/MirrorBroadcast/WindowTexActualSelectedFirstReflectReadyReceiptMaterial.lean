module
public import WindowTexActualSelectedFirstReflect36Material

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact complete measured Reflect36 receipt on an already attained
physical mirror configuration. This is an opaque-by-definition compact
interface only: the original actual measured cut, reflected data and
all byte/field custody remain present. -/
def TexActualSelectedFirstReflectReadyReceiptMaterial {q a b p h k g : Nat}
    (hp : 0<p) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<h) (E : Fin p≃(Fin k→Fin g×Bool)) (lane : Fin k) (filler : Fin g)
    (x : Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (A1 B0 Bc : Int) (K m used : Nat) (ownsA ownsB : Int→Prop) : Prop :=
    let gr:=texEpochRecordGuidePos hg
    let T:=texActualSelectedFirstReflect36TableMaterial ha0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
    let seed:=phaseSpliceView (0:Fin 36) x
    let paid:=20*m+K*m+3
    let y:=run T seed paid
    let field:=fun w j=>@texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld gr w) j
    TexEpochMeasuredBankCut T seed paid 35 ownsA ownsB ∧
    y.headA=A1+Int.ofNat (K*m) ∧ y.headB=Bc-2 ∧
    (∀ i<m,let w:=y.tapeB (B0+Int.ofNat (m-1-i))
      field w lane=(filler,decide (i<used)) ∧
      rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i=0) ∧
      rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i+1=m)) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (A1+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (x.tapeA z)) ∧
    (∀ z,(∀ i≤6*m,z≠A1+Int.ofNat i) → y.tapeA z=x.tapeA z) ∧
    (∀ z,@texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (stationarySlotOld gr (y.tapeB z))=
      @texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (stationarySlotOld gr (x.tapeB z))) ∧
    (∀ z,stationarySlotPayload gr (y.tapeB z)=stationarySlotPayload gr (x.tapeB z)) ∧
    (∀ j≠lane,∀ z,field (y.tapeB z) j=field (x.tapeB z) j) ∧
    (∀ z,(∀ i<m,z≠B0+Int.ofNat i) → y.tapeB z=x.tapeB z)

end TwoTapes.Physical.Preparation
