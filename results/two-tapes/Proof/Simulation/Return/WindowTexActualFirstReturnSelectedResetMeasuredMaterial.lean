module
public import WindowTexActualFirstReturnPaintMeasuredMaterial
public import WindowTexActualFirstReturnResetJoinMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual concrete whole first-return reset on one literal selected
bank. The actual paid painter and read-only homes provide all
physical visits and independent endpoint and protected field custody. -/
theorem texActualFirstReturnSelectedResetMeasuredMaterial {r a b p g : Nat}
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
    let bank:=texActualFirstReturnResetBankMaterial K put loB hiB lowA
    let Q:=run bank (phaseSpliceOldCfg 7 (phaseSpliceOldCfg (K+1) c))
    let paid:=2+K*m
    let offset:=if K%2=0 then m-1 else 0
    let total:=paid+(K*m+(m-offset)+2)
    let ret:=phaseSpliceNewMode (3+(K+1)) (phaseSpliceNewMode (2+2) (2:Fin 3))
    let out:=Q total
    (∀ t<total,(Q t).state≠ret) ∧ out.state=ret ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ t≤total,(Q t).tapeB=c.tapeB ∧ ownsA (Q t).headA ∧ ownsB (Q t).headB) ∧
    (∀ t≤total,∀ z,keep ((Q t).tapeA z)=keep (c.tapeA z) ∧ deep ((Q t).tapeA z)=deep (c.tapeA z)) ∧
    (∀ i<K*m,let w:=out.tapeA (c.headA+Int.ofNat i)
      lowA w=decide (i=0) ∧ highA w=decide (i+1=K*m) ∧
      originA w=decide (i=0) ∧ edgeA w=(if i+1=K*m then 1 else 0)) ∧
    (∀ z,(∀ i<K*m,z≠c.headA+Int.ofNat i) → out.tapeA z=c.tapeA z) ∧
    total≤(2*K+5)*m := by
  intro bBits loB hiB ruler put keep deep aBits lowA highA originA edgeA bank Q paid offset total ret out
  let paint:=texActualFirstReturnPaintBankMaterial K put loB hiB
  let R:=run paint (phaseSpliceOldCfg (K+1) c)
  let mid:=R paid
  obtain ⟨early,hit,atA,atB,visits,held,chart,exterior⟩:=
    texActualFirstReturnPaintMeasuredMaterial ha0 hN hw ha hA hrA hb hp hB hd hr hg c entry K m kPos mPos
      B0 poseB ownsA ownsB navA approachLease leaseA leaseB ruler
  have caller (i : Nat) (hi : i≤2) : ownsB (B0+Int.ofNat (m-1)+Int.ofNat i) := by
    have addr : B0+Int.ofNat (m-1)+Int.ofNat i=c.headB-Int.ofNat (2-i) := by
      rw [poseB]
      simp only [Int.ofNat_eq_natCast,Int.natCast_sub (by omega : 1≤m),Int.natCast_sub hi,Int.natCast_add,Int.natCast_one]
      omega
    rw [addr]
    exact approachLease (2-i) (by omega)
  obtain ⟨first,done,aHome,bHome,pre,all,echo,cap⟩ := texActualFirstReturnResetJoinMaterial K m mPos kPos
    put loB hiB lowA c B0 poseB ownsA ownsB (fun i hi=>(leaseA i hi).1) leaseB caller
    early hit atA atB visits (fun i hi=>(chart i hi).1) (fun i hi=>(ruler i hi).2)
  have reachedChart : out.tapeA=mid.tapeA := echo total (by dsimp [total]; omega) (Nat.le_refl _)
  refine ⟨first,done,aHome,bHome,all,?_,?_,?_,cap⟩
  · intro t ht z
    by_cases earlyTime : t≤paid
    · have h : Q t=phaseSpliceOldCfg 7 (R t) := pre t earlyTime
      rw [h]
      exact held t earlyTime z
    · have h : (Q t).tapeA=mid.tapeA := echo t (by omega) ht
      rw [h]
      exact held paid (Nat.le_refl _) z
  · intro i hi
    change lowA (out.tapeA (c.headA+Int.ofNat i))=_ ∧
      highA (out.tapeA (c.headA+Int.ofNat i))=_ ∧
      originA (out.tapeA (c.headA+Int.ofNat i))=_ ∧ edgeA (out.tapeA (c.headA+Int.ofNat i))=_
    rw [reachedChart]
    exact chart i hi
  · intro z outside
    rw [reachedChart]
    exact exterior z outside

end TwoTapes.Physical.Preparation
