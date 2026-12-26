module
public import WindowTexActualZeroAfterBcInputsMaterial
public import WindowPhysicalConservativePhaseSplice

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Transport the actual native zero-six terminal field evidence
through the exact physical finite-table state retag. The caller
must prove this concrete configuration image, not a supplied clock. -/
theorem texActualFirstDirectZeroMidFieldsMaterial {p h b r : Nat}
    (hp : 0<p) (h0 : 0<h) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (D Bc : Int) (atD : c.headB=D) (span : D≤Bc-1)
    (rightChart : ∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (slotLow : Fin (2*TexOriginalDirectDonorA p h) → Bool)
    (lowChart : ∀ i≤4,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (endChart : ∀ i≤4,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i=4 then (1:Fin 2) else 0))
    (ownsA ownsB writeRecord writeHeader : Int → Prop)
    (aLease : ∀ i≤4,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤4,ownsB (Bc+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat i))
    (rightLease : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (zeroGrant : writeHeader Bc)
    (x : Configuration 10 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let gr:=texEpochRecordGuidePos hg
    let T:=texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
    let pTime:=((Bc-1)-D).toNat+1+1
    let R:=run T (phaseSpliceOldCfg 2 c)
    let y:=R pTime
    let prep:=texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
    let c0:=phaseSpliceView (0:Fin 2) y
    let Z0:=run prep (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c0))
    x=phaseSpliceNewCfg 4 (Z0 11) →
    x.headA=c.headA ∧ x.headB=Bc ∧ x.tapeA=c.tapeA ∧
    texPositiveChildStartInReservedB hd hr (stationarySlotOld gr (x.tapeB Bc))=false ∧
    (∀ i≤4,stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr (x.tapeB (Bc+Int.ofNat i)))))=
      texActualGuidedDepositDataMaterial hp (c.tapeA (c.headA+Int.ofNat i))) ∧
    ∀ w,(∀ i≤4,w≠Bc+Int.ofNat i) → x.tapeB w=c.tapeB w := by
  intro gr T pTime R y prep c0 Z0 endpoint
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
  obtain ⟨_,_,preA,preB,preTapeA,zero,_,columns,_,outside⟩:=
    texActualZeroSixNamedMeasuredMaterial hp h0 hd hh hr hg c0 rfl c.headA Bc a0 b0
      slotLow low0 end0 ownsA ownsB writeRecord writeHeader aLease bLease zeroGrant
  change (∀ i≤4,stationaryTaggedSlotData hp (texHeaderBody hd
    (unitRulerOld hr (stationarySlotOld gr ((Z0 11).tapeB (Bc+Int.ofNat i)))))=
    texActualGuidedDepositDataMaterial hp (c0.tapeA (c.headA+Int.ofNat i))) at columns
  change (∀ w,(∀ i≤4,w≠Bc+Int.ofNat i)→(Z0 11).tapeB w=c0.tapeB w) at outside
  have eqA : x.headA=(Z0 11).headA := congrArg Configuration.headA endpoint
  have eqB : x.headB=(Z0 11).headB := congrArg Configuration.headB endpoint
  have eqTA : x.tapeA=(Z0 11).tapeA := congrArg Configuration.tapeA endpoint
  have eqTB : x.tapeB=(Z0 11).tapeB := congrArg Configuration.tapeB endpoint
  refine ⟨eqA.trans preA,eqB.trans preB,eqTA.trans (preTapeA.trans A0),?_,?_,?_⟩
  · rw [eqTB]
    exact zero
  · intro i hi
    have q:=columns i hi
    rw [A0] at q
    have field := congrArg (fun tape=>stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr (tape (Bc+Int.ofNat i)))))) eqTB
    exact field.trans q
  · intro w off
    exact (congrFun eqTB w).trans ((outside w off).trans (congrFun B0 w))

end TwoTapes.Physical.Preparation
