module
public import WindowTexActualRootSelectedEpochFreshBPartsMaterial
public import WindowTexActualRootMeasuredAppendObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualRootFreshBPaidArithmeticMaterial (N : Nat) :
    (N+N)+(11*N+2)=13*N+2 := by omega

/-- Actual fixed positive-open prefix: copy the retained B
master onto the genuine A scratch ruler and return; then
physically author fresh B guide fields in the 4N+1 record
cells. The master itself is retained. Four plus ten fixed
modes, exactly 13N+2 paid ticks. -/
def texActualRootSelectedEpochFreshBTableMaterial {a base p h k : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) : Table 14 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) :=
  let C:=texActualRootMasterToScratchCodecMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hr hg
  let G:=texActualRootSelectedFreshGuideCodecMaterial hp hd hh hr hg D
  phaseSpliceTable (texActualRootRulerCopyReturnTableMaterial C)
    (texActualRootFreshGuideAuthorTableMaterial G (fun w=>rulerLowBit (texActualRootScratchRulerReadMaterial ha hA hp w))
      (fun w=>rulerHighBit (texActualRootScratchRulerReadMaterial ha hA hp w))) 3 0

theorem texActualRootSelectedEpochFreshBMaterial {a base p h k : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))) (N : Nat) (positive : 0<N) (entry : c.state=0)
    (chart : ∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N))
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ i<N,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let T:=texActualRootSelectedEpochFreshBTableMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg D
    let seed:=phaseSpliceOldCfg 10 (phaseSpliceOldCfg 2 c)
    let R:=run T seed
    let paid:=(N+N)+(11*N+2)
    let out:=R paid
    let gr:=texEpochRecordGuidePos hg
    TexEpochMeasuredBankCut T seed paid 13 ownsA ownsB ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ t≤paid,∀ z,texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp ((R t).tapeA z)=
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (c.tapeA z) ∧
      stationarySlotOld gr ((R t).tapeB z)=stationarySlotOld gr (c.tapeB z)) ∧
    (∀ i≤4*N,texEpochRecordLeftRead hg (out.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      texEpochLaneGuideRead D hg (out.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N) ∧
      ∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg (out.tapeB (c.headB+Int.ofNat i)) j=false) ∧
    (∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (out.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) ∧
    paid=13*N+2 :=by
  intro T seed R paid out gr
  let C:=texActualRootMasterToScratchCodecMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hr hg
  let G:=texActualRootSelectedFreshGuideCodecMaterial hp hd hh hr hg D
  let lowA:=fun w=>rulerLowBit (texActualRootScratchRulerReadMaterial ha hA hp w)
  let highA:=fun w=>rulerHighBit (texActualRootScratchRulerReadMaterial ha hA hp w)
  let U:=texActualRootRulerCopyReturnTableMaterial C
  let V:=texActualRootFreshGuideAuthorTableMaterial G lowA highA
  let c0:=phaseSpliceOldCfg 2 c
  let X:=run U c0 (N+N)
  let d:=phaseSpliceView (0:Fin 10) X
  let S:=run V d
  obtain ⟨first,second,lastA,lastB,oldObs,newObs,guides⟩:=
    texActualRootSelectedEpochFreshBPartsMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg D c N positive entry chart
      ownsA ownsB writesA writesB grantA grantB
  let Aobs:=texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp
  let Bobs : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) →
      Fin (TexFixedArithFullB p (UnitRulerB base)):=stationarySlotOld gr
  have hfirst : TexEpochMeasuredBankCut U c0 (N+N) 3 ownsA ownsB:=first
  have hsecond : TexEpochMeasuredBankCut V d (11*N+2) 9 ownsA ownsB:=second
  have hOld : ∀ t≤N+N,∀ z,Aobs ((run U c0 t).tapeA z)=Aobs (c0.tapeA z) ∧
      Bobs ((run U c0 t).tapeB z)=Bobs (c0.tapeB z):=oldObs
  have hNew : ∀ t≤11*N+2,∀ z,Aobs ((S t).tapeA z)=Aobs (c0.tapeA z) ∧
      Bobs ((S t).tapeB z)=Bobs (c0.tapeB z):=newObs
  obtain ⟨cut,endRun,every⟩:=texActualRootMeasuredAppendObserversMaterial U V c0 (N+N) (11*N+2) 3 0 9
    ownsA ownsB hfirst hsecond (Nat.succ_pos _) Aobs Bobs hOld hNew
  have final : out=phaseSpliceNewCfg 4 (S (11*N+2)):=endRun
  have finalA : out.headA=c.headA:=(congrArg (fun x=>x.headA) final).trans lastA
  have finalB : out.headB=c.headB:=(congrArg (fun x=>x.headB) final).trans lastB
  refine ⟨cut,finalA,finalB,every,?_,?_,?_⟩
  · intro i hi
    rw [final]
    exact guides i hi
  · intro i hi
    have held:=(every paid (Nat.le_refl _) (c.headB+Int.ofNat i)).2
    change stationarySlotOld gr (out.tapeB (c.headB+Int.ofNat i))=stationarySlotOld gr (c.tapeB (c.headB+Int.ofNat i)) at held
    unfold texActualRootEpochMasterBReadMaterial texActualRootSelectedDeepBReadMaterial
    rw [held]
    exact chart i hi
  · exact texActualRootFreshBPaidArithmeticMaterial N

end TwoTapes.Physical.Preparation
