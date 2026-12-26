module
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexActualFirstReturnBRecordReadsMaterial
public import WindowTexRefinedActualFullBpPut
public import WindowTexActualSelectedAllocatorNavA
public import WindowTexFixedActualSecondCountCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact compact physical input of the actual same selected
enlarged local cue79 bank. Logical lanes k and selected
reader unchanged; independent blocks determine B0/Bc and
physical parent rectangle. No execution is postulated. -/
def TexActualSelectedEnlargedCue79InputReceiptMaterial {a b p h k g K : Nat}
    (hg : 0<h) (hp : 0<p) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (c : Configuration 3 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (s blocks : Nat) (Bp : Int) (logical : TexActualVirtualRecordMaterial k g)
    (reached : Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (ownsA ownsB writesA writesB : Int→Prop ) : Prop :=
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let Dp:=Bp+Int.ofNat s
    let gr:=texEpochRecordGuidePos hg
    let bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
    let token:=texActualSharedUnitTokenMaterial hr gr
    let first:=fun w=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
    let last:=fun w=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
    let loB:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))
    let hiB:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))
    let lowNav:=fun w=>rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    c.headB=Bc ∧
    (∀ i<e,token (c.tapeB (Bc+Int.ofNat i))=true ∧ first (c.tapeB (Bc+Int.ofNat i))=decide (i=0) ∧ last (c.tapeB (Bc+Int.ofNat i))=decide (i+1=e)) ∧
    (e=0 → token (c.tapeB Bc)=false) ∧
    (∀ i<4*m+1,texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB (Bc+Int.ofNat e+Int.ofNat i))=(if i+1=4*m+1 then 1 else 0)) ∧
    (∀ i<K*m,lowNav (c.tapeA (c.headA+Int.ofNat i))=decide (i=0)) ∧
    (∀ z,Bp≤z → z≤Bc-2 → bp (c.tapeB z)=decide (z=Bp)) ∧
    (∀ i<s,token (c.tapeB (Bp+Int.ofNat i))=true ∧ last (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s)) ∧
    (∀ i<4*L+1,∀ j,texActualSelectedRecordColumnMaterial hp hd hr hg E (c.tapeB (Dp+Int.ofNat i)) j=
      (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L))) ∧
    (∀ i≤4*L,texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB (Dp+Int.ofNat i))=(if i=4*L then 1 else 0)) ∧
    (∀ i<m,loB (stationarySlotOld gr (reached (B0+Int.ofNat i)))=decide (i=0) ∧ hiB (stationarySlotOld gr (reached (B0+Int.ofNat i)))=decide (i+1=m)) ∧
    (∀ z,z<Bc-1 → stationarySlotOld gr (c.tapeB z)=stationarySlotOld gr (reached z)) ∧
    (∀ z,c.headA≤z → z<c.headA+Int.ofNat (K*L) → ownsA z∧writesA z) ∧
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((blocks+15)*L) → ownsB z∧writesB z)

end TwoTapes.Physical.Preparation
