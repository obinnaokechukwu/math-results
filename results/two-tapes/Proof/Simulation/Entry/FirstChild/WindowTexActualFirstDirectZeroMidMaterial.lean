module
public import WindowTexActualFirstDirectZeroMidRunMaterial
public import WindowTexActualFirstDirectZeroMidFieldsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original named midpoint statement, with actual measured run
and physical field transport checked independently. -/
theorem texActualFirstDirectZeroMidMaterial {p h b r : Nat}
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
    (zeroGrant : writeHeader Bc) :
    let gr:=texEpochRecordGuidePos hg
    let T:=texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
    let pTime:=((Bc-1)-D).toNat+1+1
    let R:=run T (phaseSpliceOldCfg 2 c)
    let _y:=R pTime
    let prep:=texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
    let S:=phaseSpliceTable T prep (3:Fin 4) (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))
    let Q:=run S (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let midTime:=pTime+11
    let midStop:=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))
    (∀ t<midTime,(Q t).state≠midStop) ∧ (Q midTime).state=midStop ∧
    (Q midTime).headA=c.headA ∧ (Q midTime).headB=Bc ∧ (Q midTime).tapeA=c.tapeA ∧
    texPositiveChildStartInReservedB hd hr (stationarySlotOld gr ((Q midTime).tapeB Bc))=false ∧
    (∀ i≤4,stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr ((Q midTime).tapeB (Bc+Int.ofNat i)))))=
      texActualGuidedDepositDataMaterial hp (c.tapeA (c.headA+Int.ofNat i))) ∧
    (∀ w,(∀ i≤4,w≠Bc+Int.ofNat i) → (Q midTime).tapeB w=c.tapeB w) ∧
    ∀ t≤midTime,ownsA (Q t).headA ∧ ownsB (Q t).headB := by
  intro gr T pTime R y prep S Q midTime midStop
  obtain ⟨first,mode,finish,visits⟩:=
    texActualFirstDirectZeroMidRunMaterial hp h0 hd hh hr hg guide c entry D Bc atD span rightChart
      slotLow lowChart endChart ownsA ownsB writeRecord writeHeader aLease bLease rightLease zeroGrant
  obtain ⟨ha,hb,hA,hzero,hcols,hext⟩:=
    texActualFirstDirectZeroMidFieldsMaterial hp h0 hd hh hr hg guide c entry D Bc atD span rightChart
      slotLow lowChart endChart ownsA ownsB writeRecord writeHeader aLease bLease rightLease zeroGrant
      (Q midTime) finish
  exact ⟨first,mode,ha,hb,hA,hzero,hcols,hext,visits⟩

end TwoTapes.Physical.Preparation
