module
public import WindowTexActualFirstDirectZeroMidMaterial
public import WindowTexOriginalFirstDirectCodeOneOnGuidePlane
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual two paid return-author rows after a genuinely measured
zero midpoint. This local phase lemma consumes the concrete measured
midpoint fields and firstness; the original theorem below supplies
those facts from the real four-plus-six native source, no predicted
future code row or trace. -/
theorem texActualFirstDirectZeroPreparedCodeFromMeasuredMidMaterial {p h b r : Nat}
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
    (∀ t<midTime,(Q t).state≠midStop) → (Q midTime).state=midStop →
    (Q midTime).headA=c.headA → (Q midTime).headB=Bc → (Q midTime).tapeA=c.tapeA →
    texPositiveChildStartInReservedB hd hr (stationarySlotOld gr ((Q midTime).tapeB Bc))=false →
    (∀ i≤4,stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr ((Q midTime).tapeB (Bc+Int.ofNat i)))))=
      texActualGuidedDepositDataMaterial hp (c.tapeA (c.headA+Int.ofNat i))) →
    (∀ w,(∀ i≤4,w≠Bc+Int.ofNat i) → (Q midTime).tapeB w=c.tapeB w) →
    (∀ t≤midTime,ownsA (Q t).headA ∧ ownsB (Q t).headB) →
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
  intro gr Q midStop midFirst midMode midA midB midTapeA midZero midColumns midOutside midVisits
    op V W paid done z
  let f:=phaseSpliceView (0:Fin 3) (Q midTime)
  have fA:f.headA=c.headA := midA
  have fB:f.headB=Bc := midB
  have fTapeA:f.tapeA=c.tapeA := midTapeA
  have zero : texPositiveChildStartInReservedB hd hr (stationarySlotOld gr (f.tapeB Bc))=false := midZero
  have colZ (i : Nat) (hi : i≤4) : stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr (f.tapeB (Bc+Int.ofNat i)))))=
      texActualGuidedDepositDataMaterial hp (c.tapeA (c.headA+Int.ofNat i)) := midColumns i hi
  obtain ⟨codeFirst,codeMode,codeA,codeB,codeTapeA,guideHeld,below,codeTrue⟩:=
    texOriginalFirstDirectCodeOneOnGuidePlane hr gr f rfl Bc fB ownsA ownsB permitCode (fA.symm ▸ park)
      atBc atPrev code
  change (∀ w,unitRulerOld hr (stationarySlotOld gr ((run op f 2).tapeB w))=
    unitRulerOld hr (stationarySlotOld gr (f.tapeB w))) at below
  change (∀ t w,stationarySlotPayload gr ((run op f t).tapeB w)=stationarySlotPayload gr (f.tapeB w)) at guideHeld
  obtain ⟨preRows,tail⟩:=runPhaseSpliceAtFirst S op midStop (0:Fin 3)
    seed midTime midMode midFirst
  have lastPart (i : Nat) (hi : 0<i) : W (midTime+i)=phaseSpliceNewCfg 10 (run op f i) := by
    have h:=tail (i-1)
    rw [show i-1+1=i by omega] at h
    exact h
  have finish:z=phaseSpliceNewCfg 10 (run op f 2) := lastPart 2 (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t cap bad
    by_cases h:t≤midTime
    · have before : W t=phaseSpliceOldCfg 3 (Q t) := preRows t h
      rw [before] at bad
      have v:=congrArg Fin.val bad
      change (Q t).state.val=12 at v
      have fit:=(Q t).state.isLt
      omega
    · let i:=t-midTime
      have time:midTime+i=t := by dsimp [i]; omega
      have q:=lastPart i (by dsimp [i]; omega)
      rw [time] at q
      rw [q] at bad
      exact codeFirst i (by dsimp [i,paid] at *; omega) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val bad)))
  · rw [finish]; exact congrArg (phaseSpliceNewMode 10) codeMode
  · rw [finish]; exact codeA.trans fA
  · rw [finish]; exact codeB
  · rw [finish]; exact codeTapeA.trans fTapeA
  · rw [finish]
    change texPositiveChildStartInReservedB hd hr (stationarySlotOld gr ((run op f 2).tapeB Bc))=false
    unfold texPositiveChildStartInReservedB at zero ⊢
    dsimp only at zero ⊢
    rw [below Bc]
    exact zero
  · rw [finish]; exact codeTrue
  · intro i hi
    rw [finish]
    change stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr ((run op f 2).tapeB (Bc+Int.ofNat i)))))=_
    rw [below]
    exact colZ i hi
  · intro w h
    rw [finish]
    have unchanged : f.tapeB w=c.tapeB w := by
      have off (i : Nat) (_hi : i≤4) : w≠Bc+Int.ofNat i := by
        change w≠Bc+(i:Int)
        omega
      exact midOutside w off
    refine ⟨(guideHeld 2 w).trans ?_,(below w).trans ?_⟩
    · rw [unchanged]
    · rw [unchanged]
  · intro t ht
    have before : W t=phaseSpliceOldCfg 3 (Q t) := preRows t ht
    rw [before]
    exact midVisits t ht

end TwoTapes.Physical.Preparation
