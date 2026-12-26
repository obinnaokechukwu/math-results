module
public import WindowTexActualSelectedCleanFirstDirectConcreteBanksMaterial
public import WindowTexActualSelectedFixedR6CleanStampedPositiveStartupIngressActualMarkerMaterial
public import WindowTexActualR6EpochSentinelFirstIngressSameReachedWorkMaterial
public import WindowTexActualSelectedStrictChildInputFromReachedColumnsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual selected clean first-direct local outcome is mounted at
the same measured parent startup clock on the literal fixed R6 P.
The inlet is the physical reached stage, not an independently chosen
configuration. The genuine local branch's measured terminal, header,
record columns, saved caller, and record-end bit become facts of the
actual global reached child. The native nested-frame theorem obtains
its strict exponent, original I1 source interval and leases from the
true parent I1. The same actual quiet Work and whole head fence carry
through the exact measured local cut. No child I1 or recursive run,
future local output, or second elected child is assumed; the local
branch measurements are explicit actual physical inputs to this
bridge, supplied by the separate real measured stage/branch proofs. -/
theorem texActualSelectedCleanFirstReachedChildInputMaterial
    {q a b p h g k K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}
    (hg : 0<h) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (mirrorCodec : (Fin (k+1) → Bool)≃Fin h)
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (Kroom : 8≤K)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row : Nat) (positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int → Prop) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6SelectedStartupWidthsMaterial k K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) k K
    let full:=texActualR6CleanStampedFullStartupMaterial mirrorCodec hg rawFull
    let allocatorStop:=texActualR6SelectedStartupStopMaterial k K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hp
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let highB:=fun w : Fin D=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) highB
    let longLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w)))
    let longHi:=fun w : Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w)))
    let shortLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let shortHi:=high
    let B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr k longLo longHi shortLo shortHi
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    ∀ (old : Table q A D)
      (direct rest : Fin (texActualR6CoreExtraMaterial W) → Fin A → Fin D → Instruction (q+texActualR6CoreExtraMaterial W) A D)
      (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
      (T : TexActualEpochGlobalPhaseTablesMaterial A D opening closing)
      (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
      (blank : Fin g) (blankWord : Fin D)
      (c : Configuration Q A D) (preCut cut : Nat) (cutPos : 0<cut),
    let width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k :=rfl
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let ingressEntry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let entry:=lift (texActualR6PreparedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let SB:=k+15
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)
    let readEnd:=fun w : Fin D=>stationaryTaggedSlotLast
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr w))))
    let reached:=R preCut
    let stageSeed : Configuration (texActualR6FirstDirectStageModeCountMaterial k) A D:=
      ⟨⟨0,by unfold texActualR6FirstDirectStageModeCountMaterial; omega⟩,reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩
    let localRun:=run (texActualR6FirstDirectFixedIngressTableMaterial C)
      (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 stageSeed)))
    let localEnd:=localRun cut
    let child:=R (preCut+cut)
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K SB
      A1 Bparent c logical ordinal cursor ownsA ownsB writesA writesB →
    reached.state=lift (texActualR6CoreModeMaterial q W 14 ingressEntry) →
    (∀ t≤preCut,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) →
    (∀ t≤preCut,ownsA (R t).headA ∧ ownsB (R t).headB) →
    (∀ t<cut,(localRun t).state≠texActualR6FirstDirectPositiveTerminalMaterial k ∧
      (localRun t).state≠texActualR6FirstDirectZeroTerminalMaterial k) →
    (∀ t≤cut,ownsA (localRun t).headA ∧ ownsB (localRun t).headB) →
    localEnd.state=(if e=0 then texActualR6FirstDirectZeroTerminalMaterial k else texActualR6FirstDirectPositiveTerminalMaterial k) →
    localEnd.headA=A1 → localEnd.headB=Bc → code (localEnd.tapeB (Bc-1))=1 →
    (∀ i<e,let w:=localEnd.tapeB (Bc+Int.ofNat i)
      let headWord:=unitRulerOld hr (stationarySlotOld gr w)
      texActualSharedUnitTokenMaterial hr gr w=true ∧
      rulerLowBit (texHeaderFlags hd headWord)=decide (i=0) ∧
      rulerHighBit (texHeaderFlags hd headWord)=decide (i+1=e)) →
    (e=0 → texActualSharedUnitTokenMaterial hr gr (localEnd.tapeB Bc)=false ∧
      high (localEnd.tapeA A1)=true) →
    (∀ i<4*m+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg enc (localEnd.tapeB (Bc+Int.ofNat e+Int.ofNat i)) j=
      (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))) →
    (∀ i≤4*m,readEnd (localEnd.tapeB (Bc+Int.ofNat e+Int.ofNat i))=(if i=4*m then (1:Fin 2) else 0)) →
    e<s ∧ (ownsB (Bc-1) ∧ writesB (Bc-1)) ∧ code (child.tapeB (Bc-1))=1 ∧
    child.tapeA=localEnd.tapeA ∧ child.tapeB=localEnd.tapeB ∧
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart (row*arity s) e K SB
      A1 Bc child logical ordinal cursor ownsA ownsB writesA writesB ∧
    (∀ i≤4*m,readEnd (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))=(if i=4*m then (1:Fin 2) else 0)) ∧
    (∀ t≤preCut+cut,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) ∧
    ∀ t≤preCut+cut,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=some (z,rs) →
      ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1) := by
  intro ingress W E A D Q rawFull full allocatorStop home low high oldA gr highB H longLo longHi shortLo shortHi B raw base U V read token first last put
    old direct rest repaintStart movingEntry T rootEntry blank blankWord c preCut cut cutPos width C ingressEntry suffix unit launch core lift zero returned entry
    code prod live done S P R wrap L e m SB Bc readEnd reached stageSeed localRun localEnd child
    parentInput hit priorWork priorVisits localFirst localVisits localMode localHeadA localHeadB localCode localHeader localZero localColumns localRecordEnd
  obtain ⟨same,_away,posRetag,zeroRetag,_suffixVisits,_allVisits,workFence,work⟩:=
    texActualR6EpochSentinelFirstIngressSameReachedWorkMaterial W gr hd hr old full allocatorStop oldA H B
      width C direct rest repaintStart movingEntry token T rootEntry home low launch high unit (0:Fin 1) ownsA ownsB source coins
      ordinal coin cursor preCut cut cutPos latch c hit localFirst localVisits priorVisits priorWork
  let output:=fun i=>lift (texActualR6FirstIngressOutputModeMaterial q W width i)
  have endEq : child=⟨output localEnd.state,localEnd.tapeA,localEnd.tapeB,localEnd.headA,localEnd.headB⟩ :=same cut le_rfl
  have aRaw:=congrArg (fun d : Configuration Q A D=>d.tapeA) endEq
  have bRaw:=congrArg (fun d : Configuration Q A D=>d.tapeB) endEq
  have aHead:=congrArg (fun d : Configuration Q A D=>d.headA) endEq
  have bHead:=congrArg (fun d : Configuration Q A D=>d.headB) endEq
  have sameA : child.tapeA=localEnd.tapeA :=aRaw
  have sameB : child.tapeB=localEnd.tapeB :=bRaw
  have headA : child.headA=A1 :=aHead.trans localHeadA
  have headB : child.headB=Bc :=bHead.trans localHeadB
  have mode : child.state=(if e=0 then zero else entry) := by
    by_cases isZero : e=0
    · have select : localEnd.state=texActualR6FirstDirectZeroTerminalMaterial k :=by
        simpa only [ite_eq_left isZero] using localMode
      simpa only [ite_eq_left isZero] using zeroRetag select
    · have select : localEnd.state=texActualR6FirstDirectPositiveTerminalMaterial k :=by
        simpa only [ite_eq_right isZero] using localMode
      simpa only [ite_eq_right isZero] using posRetag select
  have header : ∀ i<e,let w:=child.tapeB (Bc+Int.ofNat i)
      let headWord:=unitRulerOld hr (stationarySlotOld gr w)
      texActualSharedUnitTokenMaterial hr gr w=true ∧
      rulerLowBit (texHeaderFlags hd headWord)=decide (i=0) ∧
      rulerHighBit (texHeaderFlags hd headWord)=decide (i+1=e) := by
    intro i hi
    rw [sameB]
    exact localHeader i hi
  have zeroGate : e=0 → texActualSharedUnitTokenMaterial hr gr (child.tapeB Bc)=false ∧
      high (child.tapeA A1)=true := by
    intro isZero
    rw [sameB,sameA]
    exact localZero isZero
  have columns : ∀ i<4*m+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg enc (child.tapeB (Bc+Int.ofNat e+Int.ofNat i)) j=
      (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m)) := by
    intro i hi j
    rw [sameB]
    exact localColumns i hi j
  have liveZero : 0<arity s :=Nat.two_pow_pos _
  have aLayout : A1=A1+Int.ofNat (0*(K*m)) :=by simp
  obtain ⟨strict,caller,childInput⟩:=
    texActualSelectedStrictChildInputFromReachedColumnsMaterial hA hp hB hp hd hr hg raw enc kPos
      zero entry high source epochStart row s 0 K k positive liveZero Kroom A1 Bparent A1 Bc c child logical logical
      ordinal cursor ordinal cursor ownsA ownsB writesA writesB parentInput rfl aLayout mode headA headB header zeroGate columns
      (by simp) (by simp)
  have authored : code (child.tapeB (Bc-1))=1 :=by rw [sameB]; exact localCode
  have recordEnd : ∀ i≤4*m,readEnd (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))=(if i=4*m then (1:Fin 2) else 0) :=by
    intro i hi
    rw [sameB]
    exact localRecordEnd i hi
  exact ⟨strict,caller,authored,sameA,sameB,childInput,recordEnd,work,workFence⟩

end TwoTapes.Physical.Preparation
