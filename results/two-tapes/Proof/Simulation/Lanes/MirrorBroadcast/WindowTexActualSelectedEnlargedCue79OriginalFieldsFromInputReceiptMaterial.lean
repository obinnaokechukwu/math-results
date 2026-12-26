module
public import WindowTexActualRootSelectedDeepAReplaceMaterial
public import WindowTexActualSelectedEnlargedCue79InputReceiptMaterial
public import WindowTexActualFirstReturnSelectedCue79Material
public import WindowTexActualFirstReturnCue79ActualPrefixFieldsMaterial
public import WindowTexActualFirstReturnCue79ParentLeasesMaterial
public import WindowTexActualFirstReturnParentChartsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original parent physical fields on every paid cue79 prefix from
its genuine compact measured input receipt in the enlarged physical
arena. The independent parent rectangles give real cap leases; raw
short B at the returned seed is transported from the actual earlier
chart. No alternate cue witness or extra step. -/
theorem texActualSelectedEnlargedCue79OriginalFieldsFromInputReceiptMaterial {a b p h k g K : Nat}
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
    let _bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
    let _lowCap:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let _highCap:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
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
    (∀ t≤paid,∀z,texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp ((run T seed t).tapeA z)=
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (c.tapeA z)) ∧
    (∀ t≤paid,∀z,texActualHeaderDigitObserveMaterial hd hr gr ((run T seed t).tapeB z)=
      texActualHeaderDigitObserveMaterial hd hr gr (c.tapeB z)) :=by
  intro input L e m Bc Dp gr _bp _lowCap _highCap T seed n Dleft Dhigh capPaid stagePaid destPaid homePaid paid
  obtain ⟨pose,_,_,_,_,_,_,_,_,short,rawHeld,aRect,bRect⟩:=input
  let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
  let bp:=fun w:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
  let token:=texActualSharedUnitTokenMaterial hr gr
  let first:=fun w:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
  let last:=fun w:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
  let loB:=fun w:Fin (TexFixedArithFullB p b)=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))
  let hiB:=fun w:Fin (TexFixedArithFullB p b)=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))
  let lowNav:=fun w:Fin (2*TexSelectedAllocatorFullA p a)=>rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) w)))
  obtain ⟨mp,_,_,_,bPose,_,_,slotGrant,approach,shortLease,caller,_,_,_,_,_,_,mirrorGrant⟩:=
    texActualFirstReturnCue79ParentLeasesMaterial s blocks K positive Kroom c.headA Bp ownsA ownsB writesA writesB aRect bRect
  have shortIndex (i:Nat)(hi:i<m):i≤4*m:=
    hi.le.trans (by omega)
  have capPose:c.headB=B0+Int.ofNat (m+1):=pose.trans bPose
  have shortChart:=texActualFirstReturnParentShortChartMaterial hb hp hB hd hr hg B0 Bc m bPose reached c.tapeB short rawHeld
  let tailPaid:=1+(stagePaid+(if e=0 then 0 else 1+e)+(destPaid+n+homePaid))
  have physical:=texActualFirstReturnCue79ActualPrefixFieldsMaterial hk G hg ha0 hp hN hw ha hA hd hh hr E
    loB hiB bp token first last (texActualFirstReturnParentRawMarkMaterial hp hd hh hr E)
    (texActualFirstReturnParentRawEndMaterial hd hh hr) lowNav c entry B0 m mp capPose ownsA ownsB writesA writesB
    (fun i hi=>by rw [pose]; exact approach i hi)
    (fun i hi=>slotGrant i (shortIndex i hi)) shortLease caller shortChart
    (by rw [pose]; exact mirrorGrant) tailPaid
  exact ⟨fun t ht=>(physical t ht).1,fun t ht=>(physical t ht).2⟩

end TwoTapes.Physical.Preparation
