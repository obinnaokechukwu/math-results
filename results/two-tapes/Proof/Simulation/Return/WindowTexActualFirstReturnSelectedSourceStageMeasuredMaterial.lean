module
public import WindowTexActualFirstReturnSourceStageOuterMeasuredMaterial
public import WindowTexActualFirstReturnSelectedStageAViewMaterial
public import WindowTexActualFirstReturnBRecordReadsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualFirstReturnSelectedSourceStageMeasuredMaterial {a b p r : Nat}
    (hp : 0<p) (ha0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a) (r*TexOriginalSharedFrameB p b)) (n : Nat) (positive : 0<n) (entry : c.state=0)
    (source : ∀ i<n,texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB (c.headB+Int.ofNat i))=(if i+1=n then 1 else 0))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualFirstReturnSourceStageOuterTableMaterial hp (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp) (texActualFirstReturnBDataMaterial hp hd hh hr gr) (texActualFirstReturnBEndMaterial hd hh hr gr)
    let R:=run T c
    let projectA:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) w)
    (∀ t<n,(R t).state=0) ∧ (R n).state=1 ∧
    (∀ t≤n,(R t).headA=c.headA+Int.ofNat (min t (n-1)) ∧
      (R t).headB=c.headB+Int.ofNat (min t (n-1)) ∧
      ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (R t).tapeB=c.tapeB ∧
      (∀ i<t,stationaryTaggedSlotData hp (projectA ((R t).tapeA (c.headA+Int.ofNat i)))=
        texActualFirstReturnBDataMaterial hp hd hh hr gr (c.tapeB (c.headB+Int.ofNat i))) ∧
      (∀ i<t,stationaryTaggedSlotLast (projectA ((R t).tapeA (c.headA+Int.ofNat i)))=
        (if i+1=n then 1 else 0)) ∧
      (∀ z,stationaryTaggedSlotOld hp (projectA ((R t).tapeA z))=stationaryTaggedSlotOld hp (projectA (c.tapeA z))) ∧
      (∀ z,stationarySlotPayload (by decide : 0<2) ((R t).tapeA z)=stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
      (∀ z,(∀ i<t,z≠c.headA+Int.ofNat i) → (R t).tapeA z=c.tapeA z) ∧
      (∀ z,(R t).tapeA z≠c.tapeA z → writesA z) ∧
      (∀ z,texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) ((R t).tapeA z))=
        texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
      texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) ((R t).tapeA z))=
        texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z)))) := by
  intro T R projectA
  obtain ⟨early,done,frames⟩:=texActualFirstReturnSourceStageOuterMeasuredMaterial hp
    (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp)
    (texActualFirstReturnBDataMaterial hp hd hh hr gr) (texActualFirstReturnBEndMaterial hd hh hr gr)
    c n positive entry source ownsA ownsB writesA leaseA leaseB
  refine ⟨early,done,?_⟩
  intro t ht
  obtain ⟨headA,headB,ownA,ownB,holdB,data,edge,old,outer,outside,grant⟩:=frames t ht
  refine ⟨headA,headB,ownA,ownB,holdB,data,edge,old,outer,outside,grant,?_⟩
  intro z
  exact texActualFirstReturnSelectedStageOldFieldsMaterial hp ha0 hN hw ha hA _ _ (old z)

end TwoTapes.Physical.Preparation
