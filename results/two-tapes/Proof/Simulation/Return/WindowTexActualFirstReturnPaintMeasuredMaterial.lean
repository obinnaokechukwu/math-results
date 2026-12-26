module
public import WindowTexActualFirstReturnSelectedBShortReadsMaterial
public import WindowTexActualFirstReturnSelectedANavReadsMaterial
public import WindowTexActualFirstReturnRepaintPutMaterial
public import WindowTexActualFirstReturnPaintMeasuredGenericMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact original concrete return painter using the now-separated
literal chosen projections and actual physical measured generic
painter. The input chart and all output fields are unchanged. -/
theorem texActualFirstReturnPaintMeasuredMaterial {r a b p g : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hrA : 0<r)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<g)
    (c : Configuration 3 (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (entry : c.state=0) (K m : Nat) (kPos : 0<K) (mPos : 0<m)
    (B0 : Int) (poseB : c.headB=B0+Int.ofNat (m+1))
    (ownsA ownsB navA : Int→Prop)
    (approachLease : ∀ i≤2,ownsB (c.headB-Int.ofNat i))
    (leaseA : ∀ i<K*m,ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i)) :
    let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=p) (b:=b) (g:=g) hb hp hB hd hr hg
    let loB:=fun w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)=>rulerLowBit (bBits w)
    let hiB:=fun w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)=>rulerHighBit (bBits w)
    (∀ i<m,loB (c.tapeB (B0+Int.ofNat i))=decide (i=0) ∧
      hiB (c.tapeB (B0+Int.ofNat i))=decide (i+1=m)) →
    let put:=texActualFirstReturnRepaintPutMaterial (r:=r) (a:=a) ha0 hN hw ha hA hrA
    let keep:=fun w : Fin (2*TexSelectedAllocatorFullA r a)=>texSelectedAllocatorProtectedA (r:=r) (a:=a) ha0 hN hw ha hA hrA (stationarySlotOld (h:=TexSelectedAllocatorFullA r a) (by decide : 0<2) w)
    let deep:=fun w : Fin (2*TexSelectedAllocatorFullA r a)=>texSelectedStartupDeepA (r:=r) (a:=a) ha0 hN hw ha hA hrA (stationarySlotOld (h:=TexSelectedAllocatorFullA r a) (by decide : 0<2) w)
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=r) (a:=a) hN hw ha hA hrA
    let lowA:=fun w : Fin (2*TexSelectedAllocatorFullA r a)=>rulerLowBit (aBits w)
    let highA:=fun w : Fin (2*TexSelectedAllocatorFullA r a)=>rulerHighBit (aBits w)
    let originA:=fun w : Fin (2*TexSelectedAllocatorFullA r a)=>texSelectedAllocatorRawOrigin ha0 (texActualFirstReturnSelectedANavWordMaterial (r:=r) (a:=a) hN hw ha hA hrA w)
    let edgeA:=fun w : Fin (2*TexSelectedAllocatorFullA r a)=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA r a) (by decide) w
    let bank:=texActualFirstReturnPaintBankMaterial K put loB hiB
    let R:=run bank (phaseSpliceOldCfg (K+1) c)
    let paid:=2+K*m
    let out:=R paid
    let stop:=phaseSpliceNewMode 3 (Fin.last K)
    (∀ t<paid,(R t).state≠stop) ∧ out.state=stop ∧
    out.headA=c.headA+Int.ofNat (K*m-1) ∧ out.headB=texSlotKNavAnchor B0 m K ∧
    (∀ t≤paid,(R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid,∀ z,keep ((R t).tapeA z)=keep (c.tapeA z) ∧ deep ((R t).tapeA z)=deep (c.tapeA z)) ∧
    (∀ i<K*m,let w:=out.tapeA (c.headA+Int.ofNat i)
      lowA w=decide (i=0) ∧ highA w=decide (i+1=K*m) ∧
      originA w=decide (i=0) ∧ edgeA w=(if i+1=K*m then 1 else 0)) ∧
    (∀ z,(∀ i<K*m,z≠c.headA+Int.ofNat i) → out.tapeA z=c.tapeA z) := by
  intro bBits loB hiB ruler put keep deep aBits lowA highA originA edgeA
  have law (w : Fin (2*TexSelectedAllocatorFullA r a)) (l h : Bool) : keep (put w l h)=keep w :=
    (texActualFirstReturnRepaintPutFieldsMaterial (r:=r) (a:=a) ha0 hN hw ha hA hrA w l h).2.2.2.2.1
  have deepLaw (w : Fin (2*TexSelectedAllocatorFullA r a)) (l h : Bool) : deep (put w l h)=deep w :=
    (texActualFirstReturnRepaintPutFieldsMaterial (r:=r) (a:=a) ha0 hN hw ha hA hrA w l h).2.2.2.2.2
  have fields (w : Fin (2*TexSelectedAllocatorFullA r a)) (l h : Bool) :
      lowA (put w l h)=l ∧ highA (put w l h)=h ∧ originA (put w l h)=l ∧ edgeA (put w l h)=(if h then 1 else 0) := by
    have actual:=texActualFirstReturnRepaintPutFieldsMaterial (r:=r) (a:=a) ha0 hN hw ha hA hrA w l h
    exact ⟨actual.2.1,actual.2.2.1,actual.2.2.2.1,actual.1⟩
  exact texActualFirstReturnPaintMeasuredGenericMaterial put loB hiB keep deep lowA highA originA edgeA
    law deepLaw fields c entry K m kPos mPos B0 poseB ownsA ownsB navA approachLease leaseA leaseB ruler

end TwoTapes.Physical.Preparation
