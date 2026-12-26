module
public import WindowTexActualFirstReturnSourceStageMeasuredMaterial
public import WindowTexActualSelectedOuterStartupRun
public import WindowTexOriginalActualDetectorFieldPrimitiveCore

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The original external endpoint plane stays outside the compact
staging view. Lift the true physical B-source-driven copy through
the native A-only physical lift, preserving that independent plane
even as the inner record-end bit is freshly authored. -/
def texActualFirstReturnSourceStageOuterTableMaterial {a b p h : Nat}
    (hp : 0<p) (viewA : Fin a≃Fin (2*(p*h))) (dataB : Fin b→Fin p) (endB : Fin b→Fin 2) :
    Table 2 (2*a) b :=
  texActualSelectedOuterAOldTable (texActualFirstReturnSourceStageTableMaterial hp viewA dataB endB)

theorem texActualFirstReturnSourceStageOuterMeasuredMaterial {a b p h : Nat}
    (hp : 0<p) (viewA : Fin a≃Fin (2*(p*h))) (dataB : Fin b→Fin p) (endB : Fin b→Fin 2)
    (c : Configuration 2 (2*a) b) (n : Nat) (positive : 0<n) (entry : c.state=0)
    (source : ∀ i<n,endB (c.tapeB (c.headB+Int.ofNat i))=(if i+1=n then 1 else 0))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualFirstReturnSourceStageOuterTableMaterial hp viewA dataB endB
    let R:=run T c
    let projectA:=fun w : Fin (2*a)=>viewA (stationarySlotOld (by decide : 0<2) w)
    (∀ t<n,(R t).state=0) ∧ (R n).state=1 ∧
    (∀ t≤n,(R t).headA=c.headA+Int.ofNat (min t (n-1)) ∧
      (R t).headB=c.headB+Int.ofNat (min t (n-1)) ∧
      ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (R t).tapeB=c.tapeB ∧
      (∀ i<t,stationaryTaggedSlotData hp (projectA ((R t).tapeA (c.headA+Int.ofNat i)))=
        dataB (c.tapeB (c.headB+Int.ofNat i))) ∧
      (∀ i<t,stationaryTaggedSlotLast (projectA ((R t).tapeA (c.headA+Int.ofNat i)))=
        (if i+1=n then 1 else 0)) ∧
      (∀ z,stationaryTaggedSlotOld hp (projectA ((R t).tapeA z))=stationaryTaggedSlotOld hp (projectA (c.tapeA z))) ∧
      (∀ z,stationarySlotPayload (by decide : 0<2) ((R t).tapeA z)=stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
      (∀ z,(∀ i<t,z≠c.headA+Int.ofNat i) → (R t).tapeA z=c.tapeA z) ∧
      (∀ z,(R t).tapeA z≠c.tapeA z → writesA z)) := by
  intro T R projectA
  let raw:=texActualFirstReturnSourceStageTableMaterial hp viewA dataB endB
  let c0:=texActualSelectedOuterAOldProject c
  let P:=run raw c0
  obtain ⟨early,done,frames⟩:=texActualFirstReturnSourceStageMeasuredMaterial hp viewA dataB endB c0 n positive entry
    source ownsA ownsB writesA leaseA leaseB
  have actual (t : Nat) := texActualSelectedOuterAOldRun raw c t
  have project (t : Nat) : texActualSelectedOuterAOldProject (R t)=P t := (actual t).1
  have reassemble (x y : Fin (2*a))
      (outer : stationarySlotPayload (by decide : 0<2) x=stationarySlotPayload (by decide : 0<2) y)
      (inner : stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y) : x=y := by
    exact (texEpochActualSlotSplit (b:=a) (by decide : 0<2)).injective (Prod.ext inner outer)
  refine ⟨?_,?_,?_⟩
  · intro t ht
    exact (congrArg Configuration.state (project t)).trans (early t ht)
  · exact (congrArg Configuration.state (project n)).trans done
  · intro t ht
    obtain ⟨headA,headB,ownA,ownB,holdB,data,edge,old,outside,grant⟩:=frames t ht
    have za : (R t).headA=(P t).headA := congrArg Configuration.headA (project t)
    have zb : (R t).headB=(P t).headB := congrArg Configuration.headB (project t)
    have tb : (R t).tapeB=(P t).tapeB := congrArg Configuration.tapeB (project t)
    have ta :=congrArg Configuration.tapeA (project t)
    have inner (z : Int) : stationarySlotOld (by decide : 0<2) ((R t).tapeA z)=(P t).tapeA z := congrFun ta z
    refine ⟨za.trans headA,zb.trans headB,za.symm ▸ ownA,zb.symm ▸ ownB,tb.trans holdB,?_,?_,?_,(actual t).2,?_,?_⟩
    · intro i hi
      change stationaryTaggedSlotData hp (viewA (stationarySlotOld (by decide : 0<2) ((R t).tapeA (c.headA+Int.ofNat i))))=_
      rw [inner]
      exact data i hi
    · intro i hi
      change stationaryTaggedSlotLast (viewA (stationarySlotOld (by decide : 0<2) ((R t).tapeA (c.headA+Int.ofNat i))))=_
      rw [inner]
      exact edge i hi
    · intro z
      change stationaryTaggedSlotOld hp (viewA (stationarySlotOld (by decide : 0<2) ((R t).tapeA z)))=_
      rw [inner]
      exact old z
    · intro z off
      exact reassemble _ _ ((actual t).2 z) ((inner z).trans (outside z off))
    · intro z diff
      apply grant z
      intro eq
      exact diff (reassemble _ _ ((actual t).2 z) ((inner z).trans eq))

end TwoTapes.Physical.Preparation
