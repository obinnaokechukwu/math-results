module
public import WindowTexActualSelectedCompleteEpochPhaseFactoryMaterial
public import WindowTexActualRootSelectedEpochPositiveCloseStaticMaterial
public import WindowTexActualEpochRootPositiveReturnCloseMountedMaterial
public import WindowTexActualSelectedEpochPositiveForwardThenCloseMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Thin exact static mount of the actual two measured positive
return/close local banks on the literal complete selected epoch
factory. Their local widths, actual entry/terminal and previous
output tails are the same selected bank definitions. No global
recursive witness or chart is unfolded here. The three actual
returned selector ticks and both terminal dispatches are paid. -/
theorem texActualSelectedCompleteEpochPositiveReturnMountFromCutsMaterial {q perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k) :
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let gr:=texEpochRecordGuidePos hg
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let close:=texActualRootSelectedEpochPositiveCloseStaticMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E
    let T:=texActualSelectedCompleteEpochPhaseFactoryMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    let F:=texActualRootHeaderForwardTableMaterial (a:=A) (texActualRootSelectedHeaderWriterMaterial hd hr hg)
    let extra:=texActualEpochGlobalExtraMaterial pos.count close.count
    let H:=texChildHeaderPackedWriter hd
    let token:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    ∀ (core : Table q A B) (returned peek rootEntry zero producerOld liveOld doneOld : Fin q)
      (home low : Fin (TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))→Bool),
    returned≠peek → returned≠zero → peek≠zero → returned≠producerOld → returned≠liveOld → peek≠producerOld → peek≠liveOld →
    (∀ x y,core returned x y=⟨peek,x,y,.stay,.left⟩) →
    ∀ (c : Configuration (q+extra+1) A B) (forwardPaid closePaid : Nat) (ownsA ownsB : Int→Prop),
    c.state=texActualEpochSentinelOldModeMaterial pos.count close.count returned →
    texActualLaneGuideCallerCode gr (c.tapeB (c.headB-1))=0 → token (c.tapeB c.headB)=true →
    ownsA c.headA → ownsB c.headB → ownsB (c.headB-1) →
    let seed : Configuration 2 A B:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let forwardOut:=run F seed forwardPaid
    let closeCfg : Configuration 2 A B:=⟨0,forwardOut.tapeA,forwardOut.tapeB,forwardOut.headA,forwardOut.headB⟩
    let closeSeed:=phaseSpliceView close.entry closeCfg
    let closeOut:=run close.table closeSeed closePaid
    TexEpochMeasuredBankCut F seed forwardPaid 1 ownsA ownsB →
    TexEpochMeasuredBankCut close.table closeSeed closePaid close.stop ownsA ownsB →
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) token T peek rootEntry zero
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low
    let DG:=texActualEpochNamedBankMaterial q T 4
    let R:=run S c
    let paid:=3+(forwardPaid+1+(closePaid+1))
    let out:=R paid
    out=⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry),closeOut.tapeA,closeOut.tapeB,closeOut.headA,closeOut.headB⟩ ∧
    (∀ t<paid,(R t).state≠texActualEpochSentinelOldModeMaterial pos.count close.count zero) ∧
    ∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB :=by
  intro A B gr pos close T F extra H token core returned peek rootEntry zero producerOld liveOld doneOld home low
    retPeek retZero peekZero retProd retLive peekProd peekLive retRow c forwardPaid closePaid ownsA ownsB atRet code hasToken park right left
    seed forwardOut closeCfg closeSeed closeOut firstCut secondCut S DG R paid out
  have mounted:=texActualEpochRootPositiveReturnCloseMountedMaterial core (texActualLaneGuideCallerCode gr) token T returned peek rootEntry zero producerOld liveOld doneOld home low
    retPeek retZero peekZero retProd retLive peekProd peekLive retRow c atRet code hasToken ownsA ownsB park right left forwardPaid closePaid firstCut secondCut
  exact mounted.2.2.2.2

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual complete selected positive return/close endpoint
on one attained returned root. Its two local measured physical
cuts are derived on the same literal returned tapes and
forward output; preserve their true local permanent/guide/B
charts on one measured closeOut and identify them with the
global result by the exact mounted configuration equality.
The original actual I4 supplies the returned inlet charts,
not a new recursive run. -/
theorem texActualSelectedCompleteEpochPositiveReturnMeasuredEndpointMaterial {q perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k) :
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let gr:=texEpochRecordGuidePos hg
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let close:=texActualRootSelectedEpochPositiveCloseStaticMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E
    let T:=texActualSelectedCompleteEpochPhaseFactoryMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    let extra:=texActualEpochGlobalExtraMaterial pos.count close.count
    let H:=texChildHeaderPackedWriter hd
    let rawToken:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    ∀ (core : Table q A B) (returned peek rootEntry zero producerOld liveOld doneOld : Fin q)
      (home low : Fin (TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))→Bool),
    returned≠peek → returned≠zero → peek≠zero → returned≠producerOld → returned≠liveOld → peek≠producerOld → peek≠liveOld →
    (∀ x y,core returned x y=⟨peek,x,y,.stay,.left⟩) →
    ∀ (c : Configuration (q+extra+1) A B) (s N : Nat), 0<s → 0<N → 0<k →
    c.state=texActualEpochSentinelOldModeMaterial pos.count close.count returned → c.headA=0 →
    texActualLaneGuideCallerCode gr (c.tapeB (c.headB-1))=0 → rawToken (c.tapeB c.headB)=true →
    ∀ (center : Fin k→Int) (value : Fin k→Int→Fin g×Bool),
    (∀ j,-Int.ofNat (N-1)≤center j) → (∀ j,center j≤Int.ofNat (N-1)) →
    (∀ i<s,let w:=c.tapeB (c.headB+Int.ofNat i);
      texActualSharedUnitTokenMaterial hr gr w=true ∧
      rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))=decide (i+1=s)) →
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (c.tapeA z) j=decide (z=center j-2*Int.ofNat N)) →
    (∀ i≤4*N,texActualEpochRootRecordEndReadMaterial hd hh hr hg (c.tapeB (c.headB+Int.ofNat s+Int.ofNat i))=(if i=4*N then (1:Fin 2) else 0)) →
    (∀ i≤4*N,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat s+Int.ofNat i))=decide (i=0)) →
    (∀ i≤4*N,∀ j,texActualSharedUnitLaneMaterial hp hd hh hr gr E (c.tapeB (c.headB+Int.ofNat s+Int.ofNat i)) j=
      value j (center j-2*Int.ofNat N+Int.ofNat i)) →
    ∀ (ownsA ownsB writesA : Int→Prop),
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z∧writesA z) →
    (∀ i≤s,ownsB (c.headB+Int.ofNat i)) →
    ownsB (c.headB-1) →
    (∀ i≤4*N,ownsB (c.headB+Int.ofNat s+Int.ofNat i)) →
    (∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat s+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) →
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) rawToken T peek rootEntry zero
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low
    let DG:=texActualEpochNamedBankMaterial q T 4
    let R:=run S c
    let seed : Configuration 2 A B:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let F:=texActualRootHeaderForwardTableMaterial (a:=A) (texActualRootSelectedHeaderWriterMaterial hd hr hg)
    let forwardOut:=run F seed s
    let closeCfg : Configuration 2 A B:=⟨0,forwardOut.tapeA,forwardOut.tapeB,forwardOut.headA,forwardOut.headB⟩
    let closeSeed:=phaseSpliceView close.entry closeCfg
    ∃ paid,paid≤14*N+2+k*(18*N+3)+(3*N+2) ∧
      let closeOut:=run close.table closeSeed paid
      let total:=3+(s+1+(paid+1))
      let out:=R total
      out=⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry),closeOut.tapeA,closeOut.tapeB,closeOut.headA,closeOut.headB⟩ ∧
      (∀ t<total,(R t).state≠texActualEpochSentinelOldModeMaterial pos.count close.count zero) ∧
      (∀ t≤total,ownsA (R t).headA∧ownsB (R t).headB) ∧
      closeOut.headA=0 ∧ closeOut.headB=c.headB+Int.ofNat s ∧ closeOut.tapeB=c.tapeB ∧
      (∀ z,0≤z → z≤3*Int.ofNat N → stationarySlotPayload (by decide : 0<2) (closeOut.tapeA z)=0) ∧
      (∀ z,texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (closeOut.tapeA z)=
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (c.tapeA z)) ∧
      (∀ j,∀ i≤4*N,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
        (closeOut.tapeA (center j-2*Int.ofNat N+Int.ofNat i)) j=value j (center j-2*Int.ofNat N+Int.ofNat i)) ∧
      (∀ j z,z<center j-2*Int.ofNat N ∨ center j-2*Int.ofNat N+Int.ofNat (4*N)<z →
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (closeOut.tapeA z) j=
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j) :=by
  intro A B gr pos close T extra H rawToken core returned peek rootEntry zero producerOld liveOld doneOld home low
    retPeek retZero peekZero retProd retLive peekProd peekLive retRow c s N sPos positive tracks atRet aHome code hasToken
    center value minCenter maxCenter header guideChart endChart leftChart cols ownsA ownsB writesA grantA forwardLease callerOwn grantB ruler S DG R seed F forwardOut closeCfg closeSeed
  have measured:=texActualSelectedEpochPositiveForwardThenCloseMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E
    seed s N sPos positive tracks rfl aHome center value minCenter maxCenter header guideChart endChart leftChart cols ownsA ownsB writesA grantA forwardLease grantB ruler
  have firstCut:=measured.1
  let paid:=measured.2.choose
  have localFields:=measured.2.choose_spec
  refine ⟨paid,localFields.1,?_⟩
  intro closeOut total out
  have fields:=localFields.2
  have park : ownsA c.headA :=by
    rw [aHome]
    have hN0 : (0:Int)≤Int.ofNat N:=Int.natCast_nonneg _
    exact (grantA 0 (mul_nonpos_of_nonpos_of_nonneg (by decide) hN0) (mul_nonneg (by decide) hN0)).1
  have right : ownsB c.headB :=by
    simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using forwardLease 0 (Nat.zero_le s)
  have mounted:=texActualSelectedCompleteEpochPositiveReturnMountFromCutsMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    core returned peek rootEntry zero producerOld liveOld doneOld home low retPeek retZero peekZero retProd retLive peekProd peekLive retRow
    c s paid ownsA ownsB atRet code hasToken park right callerOwn firstCut fields.1
  exact ⟨mounted.1,mounted.2.1,mounted.2.2,fields.2⟩

end TwoTapes.Physical.Preparation
