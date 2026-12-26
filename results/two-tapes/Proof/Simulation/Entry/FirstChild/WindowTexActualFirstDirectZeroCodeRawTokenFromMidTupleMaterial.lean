module
public import WindowTexActualFirstDirectZeroCodeRawTokenAllVisitsFromMidMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact physical carry of the three raw zero flags through the
two real paid code author rows with actual firstness, exterior and visits. -/
theorem texActualFirstDirectZeroCodeRawTokenFromMidTupleMaterial {p h b r : Nat}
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
    (let H:=texChildHeaderPackedWriter hd
     let w:=unitRulerOld hr (stationarySlotOld gr ((Q midTime).tapeB Bc))
     H.token w=false ∧ H.first w=false ∧ H.last w=false) →
    let op:=texOriginalFixedGuidePlaneOldTable gr (texParentFirstDirectAuthor (a:=2*TexOriginalDirectDonorA p h) hr)
    let V:=phaseSpliceTable S op midStop (0:Fin 3)
    let W:=run V (phaseSpliceOldCfg 3 seed)
    let paid:=midTime+2
    let z:=W paid
    let H:=texChildHeaderPackedWriter hd
    let w:=unitRulerOld hr (stationarySlotOld gr (z.tapeB Bc))
    (H.token w=false ∧ H.first w=false ∧ H.last w=false) ∧
    (∀ t≤paid,ownsA (W t).headA ∧ ownsB (W t).headB) ∧
    ∀ z,z<Bc-1 → (W paid).tapeB z=c.tapeB z := by
  intro gr Q midStop mid rawFlags op V W paid z H w
  obtain ⟨midFirst,midMode,midA,midB,_,_,_,midOutside,midVisits⟩ := mid
  exact texActualFirstDirectZeroCodeRawTokenAllVisitsFromMidMaterial hd hr hg c S seed midTime Bc
    ownsA ownsB permitCode park atBc atPrev code midFirst midMode midA midB midOutside midVisits rawFlags

end TwoTapes.Physical.Preparation
