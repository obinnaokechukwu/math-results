module
public import WindowTexActualLateZeroPreContextGenericContextMaterial
public import WindowTexActualSharedUnitRawSetterMaterial
public import WindowTexOriginalWindowCopybackActualLaneFields
public import WindowTexRefinedActualFullBpPut
public import WindowTexActualLateDirectIngressCodeThreeMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def TexActualLateZeroRawOpcodeProp {Q A p b g:Nat}
    (hg:0<g) (child:Configuration Q A (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (Bc:Int) : Prop :=
  let read : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)→Fin 4:=
    fun w=>unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) w)
  read (child.tapeB (Bc-1))=texLateDirectReturnCode

def TexActualLateZeroRawHighProp {Q A B:Nat}
    (read:Fin A→Bool) (child:Configuration Q A B) (Aj:Int) : Prop :=
  read (child.tapeA Aj)=true

def TexActualLateZeroRawBpGuideProp {Q A p b g:Nat}
    (hg:0<g) (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (before child:Configuration Q A (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (Bc:Int) : Prop :=
  let read : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)→Fin 2:=
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr
  read (child.tapeB (Bc-1))=read (before.tapeB (Bc-1))

def TexActualLateZeroRawCopiedProp {Q A p b g gamma k:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<g) (E:Fin p≃TexOriginalLogicalRecord k gamma)
    (center:Fin k→Nat) (s m:Nat) (Bp Bc:Int)
    (before child:Configuration Q A (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) : Prop :=
  let dataRead : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)→TexOriginalLogicalRecord k gamma:=fun w=>
    E (stationaryTaggedSlotData hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w))))
  let laneRead : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)→TexOriginalLogicalRecord k gamma:=fun w=>
    texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w)
  ∀ l i,i≤4*m→dataRead (child.tapeB (Bc+Int.ofNat i)) l=
    laneRead (before.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i))) l

def TexActualLateZeroRawRecordLeftProp {Q A p b g:Nat}
    (hg:0<g) (child:Configuration Q A (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (Bc:Int) (m:Nat) : Prop :=
  let read : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)→Bool:=texEpochRecordLeftRead hg
  ∀ i≤4*m,read (child.tapeB (Bc+Int.ofNat i))=decide (i=0)

def TexActualLateZeroRawEndMarkProp {Q A p b g:Nat}
    (hg:0<g) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (child:Configuration Q A (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (Bc:Int) (m:Nat) : Prop :=
  let read : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)→Fin 2:=fun w=>
    stationaryTaggedSlotLast (texHeaderBody hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))
  ∀ i≤4*m,read (child.tapeB (Bc+Int.ofNat i))=(if i=4*m then (1:Fin 2) else 0)

end TwoTapes.Physical.Preparation
