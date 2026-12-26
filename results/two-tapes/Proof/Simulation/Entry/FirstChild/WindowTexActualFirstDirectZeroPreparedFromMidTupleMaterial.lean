module
public import WindowTexActualFirstDirectZeroPreparedCodeFromMeasuredMidMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual two paid return-author rows after a genuinely measured
zero midpoint. This local phase lemma consumes the concrete measured
midpoint fields and firstness; the original theorem below supplies
those facts from the real four-plus-six native source, no predicted
future code row or trace. -/
theorem texActualFirstDirectZeroPreparedFromMidTupleMaterial {p h b r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (S : Table 10 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (seed : Configuration 10 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (midTime : Nat) (Bc : Int)
    (ownsA ownsB permitCode : Int→Prop) (park : ownsA c.headA)
    (atBc : ownsB Bc) (atPrev : ownsB (Bc-1)) (code : permitCode (Bc-1)) :
    let gr:=texEpochRecordGuidePos hg
    let Q:=run S seed
    let midStop:=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))
    ((∀ t<midTime,(Q t).state≠midStop) ∧ (Q midTime).state=midStop ∧
    (Q midTime).headA=c.headA ∧ (Q midTime).headB=Bc ∧ (Q midTime).tapeA=c.tapeA ∧
    texPositiveChildStartInReservedB hd hr (stationarySlotOld gr ((Q midTime).tapeB Bc))=false ∧
    (∀ i≤4,stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr ((Q midTime).tapeB (Bc+Int.ofNat i)))))=
      texActualGuidedDepositDataMaterial hp (c.tapeA (c.headA+Int.ofNat i))) ∧
    (∀ w,(∀ i≤4,w≠Bc+Int.ofNat i) → (Q midTime).tapeB w=c.tapeB w) ∧
    (∀ t≤midTime,ownsA (Q t).headA ∧ ownsB (Q t).headB)) →
    let op:=texOriginalFixedGuidePlaneOldTable gr (texParentFirstDirectAuthor (a:=2*TexOriginalDirectDonorA p h) hr)
    let V:=phaseSpliceTable S op midStop (0:Fin 3)
    let W:=run V (phaseSpliceOldCfg 3 seed)
    let paid:=midTime+2
    let done:=phaseSpliceNewMode 10 (2:Fin 3)
    let z:=W paid
    (∀ t<paid,(W t).state≠done) ∧ z.state=done ∧ z.headA=c.headA ∧ z.headB=Bc ∧ z.tapeA=c.tapeA ∧
    texPositiveChildStartInReservedB hd hr (stationarySlotOld gr (z.tapeB Bc))=false ∧
    unitRulerBits (stationarySlotOld gr (z.tapeB (Bc-1)))=texFirstDirectReturnCode ∧
    (∀ i≤4,stationaryTaggedSlotData hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (z.tapeB (Bc+Int.ofNat i)))))=
      texActualGuidedDepositDataMaterial hp (c.tapeA (c.headA+Int.ofNat i))) ∧
    (∀ w,w<Bc-1 → stationarySlotPayload gr (z.tapeB w)=stationarySlotPayload gr (c.tapeB w) ∧
      unitRulerOld hr (stationarySlotOld gr (z.tapeB w))=unitRulerOld hr (stationarySlotOld gr (c.tapeB w))) ∧
    ∀ t≤midTime,ownsA (W t).headA ∧ ownsB (W t).headB := by
  intro gr Q midStop mid op V W paid done z
  obtain ⟨midFirst,midMode,midA,midB,midTapeA,midZero,midColumns,midOutside,midVisits⟩ := mid
  exact texActualFirstDirectZeroPreparedCodeFromMeasuredMidMaterial hp hd hr hg c S seed midTime Bc
    ownsA ownsB permitCode park atBc atPrev code midFirst midMode midA midB midTapeA midZero midColumns midOutside midVisits

end TwoTapes.Physical.Preparation
