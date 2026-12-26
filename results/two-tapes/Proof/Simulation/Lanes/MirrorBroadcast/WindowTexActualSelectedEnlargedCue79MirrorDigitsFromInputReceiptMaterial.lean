module
public import WindowTexActualFirstReturnSelectedEnlargedCue79RawExteriorAndMirrorDigitsMaterial
public import WindowTexActualSelectedEnlargedCue79InputReceiptMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact same compact actual cue79 input receipt and physical
selected table/clock, now retaining every actual reauthored mirror
guide digit from the native cap stamp and true tail custody. -/
theorem texActualSelectedEnlargedCue79MirrorDigitsFromInputReceiptMaterial {a b p h k g K : Nat}
    (hk : 0<k) (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (c : Configuration 3 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (entry : c.state=0) (s blocks : Nat) (positive : 0<s) (Kroom : 8≤K) (Bp : Int)
    (logical : TexActualVirtualRecordMaterial k g)
    (reached : Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (ownsA ownsB writesA writesB : Int→Prop) :
    TexActualSelectedEnlargedCue79InputReceiptMaterial (K:=K) hg hp h0 hc hb hB hN hw ha hA hd hh hr E c s blocks Bp logical reached ownsA ownsB writesA writesB →
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let Dp:=Bp+Int.ofNat s
    let gr:=texEpochRecordGuidePos hg
    let bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
    let lowCap:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let highCap:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let T:=texActualFirstReturnSelectedCue79TableMaterial hk G hg hp h0 hc hb hB hN hw ha hA hd hh hr E
    let seed:=phaseSpliceOldCfg 67 (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c))
    let n:=2*(2*m)+1
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    let Dhigh:=Dleft+Int.ofNat (2*(2*m))
    let capPaid:=2+m+(m+m+2)
    let stagePaid:=(if e=0 then 1 else e)+n+n
    let destPaid:=((2+((Bc-2-Bp).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(n+n)
    let homePaid:=n+((Dhigh-Bp).toNat+1)+s
    let paid:=capPaid+(1+(stagePaid+(if e=0 then 0 else 1+e)+(destPaid+n+homePaid)))
    let out:=run T seed paid
    TexOriginalMeasuredWriteBank T seed paid out ownsA ownsB ∧ paid≤(blocks+70)*L ∧
    out.state=(if e=0 then (44:Fin 79) else 78) ∧
    (∀ t<paid,(run T seed t).state≠44 ∧ (run T seed t).state≠78) ∧
    out.headA=c.headA ∧ out.headB=Dp ∧
    (∀ i<n,texActualFirstReturnBDataMaterial hp hd hh hr gr (out.tapeB (Dleft+Int.ofNat i))=
      texActualFirstReturnBDataMaterial hp hd hh hr gr (c.tapeB (Bc+Int.ofNat e+Int.ofNat i))) ∧
    (∀ i<4*L+1,∀ j : Fin k,texEpochLaneGuideRead G hg (out.tapeB (Dp+Int.ofNat i)) j.castSucc=decide (i=2*L)) ∧
    (∀ i<4*L+1,texEpochLaneGuideRead G hg (out.tapeB (Dp+Int.ofNat i)) (Fin.last k)=false) ∧
    texEpochMirrorHighMarker G hg (out.tapeB (Bc-2))=true ∧
    (∀ i<m,lowCap (out.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧ highCap (out.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) ∧
    (∀ z,texActualFirstReturnBEndMaterial hd hh hr gr (out.tapeB z)=texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (out.tapeB z)).2=(texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      bp (out.tapeB z)=bp (c.tapeB z)) ∧
    (∀ z,z≠Bc-2 → texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,¬writesB z → out.tapeB z=c.tapeB z) ∧
    (∀ z,z≠Bc-2 → (∀ i<4*L+1,z≠Dp+Int.ofNat i) → out.tapeB z=c.tapeB z) ∧
    (∀ z,texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (out.tapeA z))=
      texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
      texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (out.tapeA z))=
      texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z))) ∧
    (∀ z,stationarySlotPayload (by decide : 0<2) (out.tapeA z)=stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,out.tapeA z≠c.tapeA z → writesA z) ∧
    (∀ z,(∀ i<n,z≠Dleft+Int.ofNat i) → stationarySlotOld gr (out.tapeB z)=stationarySlotOld gr (c.tapeB z)) ∧
    (∀ l,texEpochLaneGuideRead G hg (out.tapeB (Bc-2)) l=decide (l=Fin.last k)) :=by
  intro input L e m Bc Dp gr bp lowCap highCap T seed n Dleft Dhigh capPaid stagePaid destPaid homePaid paid out
  obtain ⟨pose,childHeader,zeroToken,childRecord,nav,guide,header,columns,ends,short,rawHeld,aRect,bRect⟩:=input
  exact texActualFirstReturnSelectedEnlargedCue79RawExteriorAndMirrorDigitsMeasuredMaterial hk G hg hp h0 hc hb hB ha0 hN hw ha hA hd hh hr E c entry s blocks positive Kroom Bp logical reached ownsA ownsB writesA writesB
    pose childHeader zeroToken childRecord nav guide header columns ends short rawHeld aRect bRect

end TwoTapes.Physical.Preparation
