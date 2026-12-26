module
public import WindowTexActualLateDirectReadbackMeasuredWithWriterCustodyMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Append actual record readback after a genuine measured read-only
inlet. The inlet endpoint and all copied fields follow from the
same source configuration and actual first-producing tick. -/
theorem texActualLateReadbackAfterMeasuredInletMaterial {nModes p h b r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (inlet:Table nModes (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (c:Configuration nModes (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (inletPaid:Nat) (inletStop:Fin nModes) (Aj C:Int) (n:Nat) (pos:0<n)
    (ownsA ownsB writeA:Int→Prop)
    (first:ReadOnlyBankRun inlet c inletPaid inletStop Aj C ownsA ownsB)
    (endChart:∀ i<n,stationarySlotPayload (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))=
      if i+1=n then (1:Fin 2) else 0)
    (grantA:∀ i<n,ownsA (Aj+Int.ofNat i) ∧ writeA (Aj+Int.ofNat i))
    (grantB:∀ i<n,ownsB (C+Int.ofNat i)) :
    let AV:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp
    let copy:=texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable AV
      (texOriginalLateDirectReadbackTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr))
    let T:=phaseSpliceTable inlet copy inletStop (0:Fin 2)
    let seed:=phaseSpliceOldCfg 2 c
    let paid:=inletPaid+n
    let y:=run T seed paid
    let datum:=fun i=>stationaryTaggedSlotData hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr (c.tapeB (C+Int.ofNat i))))))
    (∀ t<paid,(run T seed t).state≠phaseSpliceNewMode nModes (1:Fin 2)) ∧
    y.state=phaseSpliceNewMode nModes (1:Fin 2) ∧ y.headA=Aj+Int.ofNat (n-1) ∧ y.headB=C+Int.ofNat (n-1) ∧
    y.tapeB=c.tapeB ∧
    (∀ z,stationaryTaggedSlotOld hp (V (y.tapeA z))=stationaryTaggedSlotOld hp (V (c.tapeA z))) ∧
    (∀ z,stationarySlotPayload (by decide : 0<2) (y.tapeA z)=stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
    (∀ i<n,stationaryTaggedSlotData hp (V (y.tapeA (Aj+Int.ofNat i)))=datum i) ∧
    (∀ z,(∀ i<n,z≠Aj+Int.ofNat i)→y.tapeA z=c.tapeA z) ∧
    ∀ t≤paid,ownsA (run T seed t).headA ∧ ownsB (run T seed t).headB := by
  intro AV V copy T seed paid y datum
  let mid:Configuration nModes (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b):=⟨inletStop,c.tapeA,c.tapeB,Aj,C⟩
  let x:=phaseSpliceView (0:Fin 2) mid
  let endCopy:=run copy x n
  have measured:=texActualLateDirectReadbackMeasuredWithWriterCustodyMaterial hp hd hh hr gr x rfl n pos
    endChart ownsA ownsB writeA grantA grantB
  obtain ⟨mode,ha,hb,held,_,_,old,edge,data,outside⟩:=measured n le_rfl
  have stop:endCopy.state=1 := mode.trans (ite_eq_left rfl)
  have firstBank:TexOriginalMeasuredWriteBank inlet c inletPaid mid ownsA ownsB := ⟨first.1,first.2.1,first.2.2⟩
  have secondBank:TexOriginalMeasuredWriteBank copy x n endCopy ownsA ownsB := by
    refine ⟨?_,rfl,?_⟩
    · intro t cap
      rw [stop,show (run copy x t).state=(if t=n then 1 else 0) from (measured t cap.le).1,ite_eq_right (Nat.ne_of_lt cap)]
      decide
    · intro t cap
      exact ⟨(measured t cap).2.2.2.2.1,(measured t cap).2.2.2.2.2.1⟩
  have joined:=texOriginalMeasuredWriteBankAppend inlet copy c mid (0:Fin 2) endCopy inletPaid n pos ownsA ownsB firstBank secondBank
  have endEq:y=phaseSpliceNewCfg nModes endCopy := joined.atStop
  have exactA:endCopy.headA=Aj+Int.ofNat (n-1) := by
    change endCopy.headA=Aj+Int.ofNat (min n (n-1)) at ha
    rw [Nat.min_eq_right (Nat.sub_le _ _)] at ha
    exact ha
  have exactB:endCopy.headB=C+Int.ofNat (n-1) := by
    change endCopy.headB=C+Int.ofNat (min n (n-1)) at hb
    rw [Nat.min_eq_right (Nat.sub_le _ _)] at hb
    exact hb
  have firstness:∀ t<paid,(run T seed t).state≠phaseSpliceNewMode nModes (1:Fin 2) := by
    have h:=joined.first
    rw [show (phaseSpliceNewCfg nModes endCopy).state=phaseSpliceNewMode nModes (1:Fin 2) from congrArg (phaseSpliceNewMode nModes) stop] at h
    exact h
  refine ⟨firstness,?_,?_,?_,?_,?_,?_,?_,?_,joined.visits⟩
  · rw [endEq]
    exact congrArg (phaseSpliceNewMode nModes) stop
  · rw [endEq]
    exact exactA
  · rw [endEq]
    exact exactB
  · rw [endEq]
    exact held
  · intro z
    rw [endEq]
    exact old z
  · intro z
    rw [endEq]
    exact edge z
  · intro i hi
    rw [endEq]
    exact data i hi
  · intro z away
    rw [endEq]
    exact outside z away

end TwoTapes.Physical.Preparation
