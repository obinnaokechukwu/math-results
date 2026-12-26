module
public import WindowTexActualEpochUnitRootCloseMasterProductTwelveMaterial
public import WindowTexActualEpochRootUnitReturnCloseMountedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal selected actual 12-state local unit close measured
on any exactly pinned table. Eliminate the static table
equality before inspecting any physical or dependent chart;
this is just the same native measured close theorem, without
the global machine or a dependent proof rewrite. -/
theorem texActualSelectedUnitClosePinnedLocalMeasuredMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k → Fin g×Bool)) (EG : Fin guides≃(Fin k → Bool)) (E : Fin p≃(Fin k → Fin g×Bool))
    :
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    ∀ (T : Table 12 A B),
    T=texActualEpochUnitRootCloseMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hd hh hr hg EP E →
    ∀ (c : Configuration 12 A B),
    c.state=0 → ∀ (ownsA ownsB writesA : Int→Prop),
    (∀ z,c.headA-2≤z → z≤c.headA+2 → ownsA z∧writesA z) →
    (∀ i≤4,ownsB (c.headB+Int.ofNat i)) →
    let R:=run T c
    let out:=R 11
    let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let guideA:=texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG
    let readB:=texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E
    TexEpochMeasuredBankCut T c 11 (11:Fin 12) ownsA ownsB ∧ out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ i<5,∀ j,readA (out.tapeA (c.headA-2+Int.ofNat i)) j=readB (c.tapeB (c.headB+Int.ofNat i)) j) ∧
    (∀ t≤11,(R t).tapeB=c.tapeB) ∧ (∀ z,guideA (out.tapeA z)=guideA (c.tapeA z)) ∧
    (∀ z,z<c.headA-2 ∨ c.headA+2<z → out.tapeA z=c.tapeA z) ∧
    ∀ z,¬writesA z → out.tapeA z=c.tapeA z :=by
  intro A B T tableEq
  subst T
  intro c entry ownsA ownsB writesA leaseA leaseB
  exact texActualEpochUnitRootCloseMasterProductTwelveMeasuredMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E c entry ownsA ownsB writesA leaseA leaseB

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected unit15 return/close on arbitrary chosen global
bank whose unitClose is explicitly the literal measured selected
master/product close table. Neither core nor other bank is changed.
Same physical cut and paid return/selector/dispatch, true local
readback, exterior, and all visits; no inferred endpoint. -/
theorem texActualSelectedEpochUnitReturnMeasuredEndpointOnBankMaterial {q perm guides base p h k g opening closing : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (_h0 : 0<2*UnitRulerB base) (_hc : 0<TexFixedArithBase (UnitRulerB base))
    (_hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (_hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool)) :
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let gr:=texEpochRecordGuidePos hg
    let extra:=texActualEpochGlobalExtraMaterial opening closing
    let H:=texChildHeaderPackedWriter hd
    let rawToken:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    ∀ (core : Table q A B) (T : TexActualEpochGlobalPhaseTablesMaterial A B opening closing) (returned peek rootEntry zero producerOld liveOld doneOld : Fin q)
      (home low : Fin (TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))→Bool),
    T.unitClose=texActualEpochUnitRootCloseMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hd hh hr hg EP E →
    returned≠peek → returned≠zero → peek≠zero → returned≠producerOld → returned≠liveOld → peek≠producerOld → peek≠liveOld →
    (∀ x y,core returned x y=⟨peek,x,y,.stay,.left⟩) →
    ∀ (c : Configuration (q+extra+1) A B) (ownsA ownsB writesA : Int→Prop),
    c.state=texActualEpochSentinelOldModeMaterial opening closing returned →
    texActualLaneGuideCallerCode gr (c.tapeB (c.headB-1))=0 → rawToken (c.tapeB c.headB)=false →
    (∀ z,c.headA-2≤z → z≤c.headA+2 → ownsA z∧writesA z) →
    (∀ i≤4,ownsB (c.headB+Int.ofNat i)) → ownsB (c.headB-1) →
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) rawToken T peek rootEntry zero
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low
    let DG:=texActualEpochNamedBankMaterial q T 4
    let R:=run S c
    let seed : Configuration 12 A B:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let closeTable:=texActualEpochUnitRootCloseMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hd hh hr hg EP E
    let closeOut:=run closeTable seed 11
    let out:=R 15
    let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let guideA:=texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG
    let readB:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    out=⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry),closeOut.tapeA,closeOut.tapeB,closeOut.headA,closeOut.headB⟩ ∧
    (∀ t<15,(R t).state≠texActualEpochSentinelOldModeMaterial opening closing zero) ∧
    (∀ t≤15,ownsA (R t).headA∧ownsB (R t).headB) ∧
    closeOut.headA=c.headA ∧ closeOut.headB=c.headB ∧
    (∀ i<5,∀ j,readA (closeOut.tapeA (c.headA-2+Int.ofNat i)) j=readB (c.tapeB (c.headB+Int.ofNat i)) j) ∧
    closeOut.tapeB=c.tapeB ∧
    (∀ z,guideA (closeOut.tapeA z)=guideA (c.tapeA z)) ∧
    (∀ z,z<c.headA-2 ∨ c.headA+2<z → closeOut.tapeA z=c.tapeA z) ∧
    ∀ z,¬writesA z → closeOut.tapeA z=c.tapeA z :=by
  intro A B gr extra H rawToken core T returned peek rootEntry zero producerOld liveOld doneOld home low
    tableEq retPeek retZero peekZero retProd retLive peekProd peekLive retRow c ownsA ownsB writesA atRet code noToken leaseA leaseB callerOwn
    S DG R seed closeTable closeOut out readA guideA readB
  have measured:=texActualEpochUnitRootCloseMasterProductTwelveMeasuredMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E
    seed rfl ownsA ownsB writesA leaseA leaseB
  have park : ownsA c.headA :=
    (leaseA c.headA (sub_le_self _ (by decide)) (le_add_of_nonneg_right (by decide))).1
  have right : ownsB c.headB :=by
    simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using leaseB 0 (by decide)
  have cut : TexEpochMeasuredBankCut T.unitClose seed 11 (11:Fin 12) ownsA ownsB:=by rw [tableEq]; exact measured.1
  have mounted:=texActualEpochRootUnitReturnCloseMountedMaterial core (texActualLaneGuideCallerCode gr) rawToken T returned peek rootEntry zero producerOld liveOld doneOld home low
    retPeek retZero peekZero retProd retLive peekProd peekLive retRow c atRet code noToken ownsA ownsB park right callerOwn cut
  have endEq : run T.unitClose seed 11=closeOut :=congrArg (fun tab=>run tab seed 11) tableEq
  have globalEq:=mounted.2.2.1
  rw [endEq] at globalEq
  exact ⟨globalEq,mounted.2.2.2.1,mounted.2.2.2.2,
    measured.2.1,measured.2.2.1,measured.2.2.2.1,measured.2.2.2.2.1 11 le_rfl,measured.2.2.2.2.2.1,measured.2.2.2.2.2.2⟩

end TwoTapes.Physical.Preparation
