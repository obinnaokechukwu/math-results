module
public import WindowTexActualZeroSixNamedMeasuredMaterial
public import WindowTexOriginalFirstDirectActuallyEntersBc
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual Bc arrival plus exact six-bank run from that actual
2-state view, with all named measured endpoint/ownership facts.
The finite phase splice is proved separately. -/
theorem texActualZeroAfterBcInputsMaterial {p h b r : Nat}
    (hp : 0<p) (h0 : 0<h) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (D Bc : Int) (atD : c.headB=D) (span : D≤Bc-1)
    (rightChart : ∀ z,D≤z→z≤Bc-1→guide (c.tapeB z)=decide (z=Bc-1))
    (slotLow : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (lowChart : ∀ i≤4,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (endChart : ∀ i≤4,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i=4 then (1:Fin 2) else 0))
    (ownsA ownsB writeRecord writeHeader : Int→Prop)
    (aLease : ∀ i≤4,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤4,ownsB (Bc+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat i))
    (rightLease : ∀ z,D≤z→z≤Bc-1→ ownsB z)
    (zeroGrant : writeHeader Bc) :
    let gr:=texEpochRecordGuidePos hg
    let T:=texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
    let pTime:=((Bc-1)-D).toNat+1+1
    let R:=run T (phaseSpliceOldCfg 2 c)
    let y:=R pTime
    let prep:=texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
    let c0:=phaseSpliceView (0:Fin 2) y
    let Z:=run prep (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c0))
    (∀ t<pTime,(R t).state≠3) ∧ y.state=3 ∧
    (∀ t≤pTime,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t<11,(Z t).state≠5) ∧ (Z 11).state=5 ∧
    (Z 11).headA=c.headA ∧ (Z 11).headB=Bc ∧ (Z 11).tapeA=c.tapeA ∧
    texPositiveChildStartInReservedB hd hr (stationarySlotOld gr ((Z 11).tapeB Bc))=false ∧
    (∀ i≤4,stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr ((Z 11).tapeB (Bc+Int.ofNat i)))))=
      texActualGuidedDepositDataMaterial hp (c.tapeA (c.headA+Int.ofNat i))) ∧
    (∀ w,(∀ i≤4,w≠Bc+Int.ofNat i)→(Z 11).tapeB w=c.tapeB w) ∧
    ∀ t≤11,ownsA (Z t).headA ∧ ownsB (Z t).headB := by
  intro gr T pTime R y prep c0 Z
  have park : ownsA c.headA := by simpa using aLease 0 (by decide)
  have atBc : ownsB Bc := by simpa using (bLease 0 (by decide)).1
  have near:=texOriginalFirstDirectActuallyEntersBc guide c entry D Bc atD span rightChart ownsA ownsB park rightLease atBc
  have a0 : c0.headA=c.headA := by
    change y.headA=c.headA
    exact congrArg Configuration.headA near.2.1
  have b0 : c0.headB=Bc := congrArg Configuration.headB near.2.1
  have A0 : c0.tapeA=c.tapeA := by
    change y.tapeA=c.tapeA
    exact congrArg Configuration.tapeA near.2.1
  have B0 : c0.tapeB=c.tapeB := by
    change y.tapeB=c.tapeB
    exact congrArg Configuration.tapeB near.2.1
  have low0 (i : Nat) (hi : i≤4) : slotLow (c0.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    rw [A0]; exact lowChart i hi
  have end0 (i : Nat) (hi : i≤4) : stationarySlotPayload (by decide : 0<2)
      (c0.tapeA (c.headA+Int.ofNat i))=(if i=4 then (1:Fin 2) else 0) := by
    rw [A0]; exact endChart i hi
  obtain ⟨preFirst,preState,preA,preB,preTapeA,zero,_,columns,visits,outside⟩:=
    texActualZeroSixNamedMeasuredMaterial hp h0 hd hh hr hg c0 rfl c.headA Bc a0 b0
      slotLow low0 end0 ownsA ownsB writeRecord writeHeader aLease bLease zeroGrant
  change (∀ i≤4,stationaryTaggedSlotData hp (texHeaderBody hd
    (unitRulerOld hr (stationarySlotOld gr ((Z 11).tapeB (Bc+Int.ofNat i)))))=
    texActualGuidedDepositDataMaterial hp (c0.tapeA (c.headA+Int.ofNat i))) at columns
  change (∀ w,(∀ i≤4,w≠Bc+Int.ofNat i)→(Z 11).tapeB w=c0.tapeB w) at outside
  refine ⟨near.1,congrArg Configuration.state near.2.1,near.2.2,preFirst,preState,preA,preB,preTapeA.trans A0,zero,?_,?_,visits⟩
  · intro i hi
    have q:=columns i hi
    rw [A0] at q
    exact q
  · intro w off
    exact (outside w off).trans (congrFun B0 w)

end TwoTapes.Physical.Preparation
