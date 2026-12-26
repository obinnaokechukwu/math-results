module
public import WindowTexActualR6LateCodeThreeSelectedPositiveMeasuredMaterial
public import WindowTexActualR6LateCodeThreeSelectedPositiveRawCustodyMaterial
public import WindowTexActualR6SelectedLateBranchFromCodeThreeMaterial
public import WindowTexActualCodeThreeBranchQuietWorkJoinedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Concrete selected code3 physical return and genuine D-start
branch19 on a single fixed S. All measured intermediate receipts are
derived on their actually attained inputs; the actual old physical
counter and guide are transferred by proved raw custody. The two
clock cases end at real next short or returned/home. -/
theorem texActualR6SelectedLateCodeThreePositiveBranchCompleteMaterial {q Q p a b0 hGuide g raw qa uUnit vUnit:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (hg:0<hGuide) (h0:0<2*b0) (hc:0<TexFixedArithBase b0) (hb:0<ConsumedPackedB (TexFixedArithBase b0))
    (hB:0<TexFixedArithRaw b0) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b0)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b0)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b0))))) (gr:0<(TexEpochRecordGuideSize hGuide))
    (E:Fin p≃TexOriginalLogicalRecord W.lanes g) (filler:Fin p)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB (TexFixedArithRaw b0))→Bool)
    (c:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (entry:c.state=0)
    (Bp Bc B0:Int) (K m s:Nat) (room:8≤K) (mp:0<m) (sp:0<s) (e:Nat) (ep:0<e)
    (scale:m=2^e) (atB:c.headB=Bc) (align:B0+Int.ofNat (m-1)=Bc-2)
    (wholeLo:∀ i<K*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (c.tapeA (c.headA+Int.ofNat i))))=decide (i=0))
    (shortLo:∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA
       (c.tapeA (c.headA+Int.ofNat i)))=decide (i=0))
    (shortHi:∀ i<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
       (c.tapeA (c.headA+Int.ofNat i)))=decide (i+1=m))
    (wholeHi:∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (c.tapeA (c.headA+Int.ofNat i))))=decide (i+1=K*m))
    (shortChart:∀ i<m,let w:=c.tapeB (B0+Int.ofNat i);
      shortLoB (F.oldWord w)=decide (i=0) ∧ shortHiB (F.oldWord w)=decide (i+1=m))
    (childHeader:∀ i<e,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bc+Int.ofNat i))))=decide (i+1=e))
    (childChart:∀ i<e,(texChildHeaderPackedWriter hd).first (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bc+Int.ofNat i))))=decide (i=0))
    (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (c.tapeB z)))))=decide (z=Bp))
    (parentChart:∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ z,c.headA≤z → z≤c.headA+Int.ofNat (4*m) → ownsA z)
    (recordGrant:∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (cross:∀ i≤2,ownsB (Bc-2+Int.ofNat i))
    (childLease:∀ i≤e,ownsB (Bc+Int.ofNat i))
    (recordLease:∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i))
    (opcodeLease:ownsB (Bc-1))
    (parentLease:∀ z,Bp≤z → z≤Bc-2 → ownsB z) (parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i))
    (lease:∀ i<K*m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (park:ownsB c.headB) (back:∀ i≤2,ownsB (Bc-Int.ofNat i))
    (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (L:Nat) (center:Fin W.lanes→Nat) (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L)
    (marked:∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j).2=decide (i=center j))
    (writerHome:∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))))))=decide (i=0))
    (writerLease:∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (writeStationary:∀ j i,i<4*m+1→grant (Bp+Int.ofNat s+Int.ofNat (center j-2*m+i)))
    (loB hiB guide:Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)→Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin raw→Bool)
    (u j:Nat) (up:0<u) (width:0<K*m) (ALo:Int)
    (span:Bp+Int.ofNat s≤Bc-1) (high:ALo+Int.ofNat (u-1)=Bc-2)
    (separate:Bp+Int.ofNat s+Int.ofNat (4*L)<ALo)
    (rightChart:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ruler:∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex:texSlotCounterValue u (fun i=>F.digit (c.tapeB (ALo+Int.ofNat i)))=j)
    (putFirst putLater:Fin (TexActualSuccessShiftA p a)→Bool→Bool→Fin (TexActualSuccessShiftA p a))
    (allocatedSeed:Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (allocated:Configuration qa (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (guides:TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (readFirst:∀ y l h,low (putFirst y l h)=l) (readLater:∀ y l h,low (putLater y l h)=l)
    (atA:c.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)))
    (guideHeld:∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (ownA:ownsA c.headA)
    (corridor:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → ownsB z)
    (counterWrite:Int→Prop) (arith:∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease:∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
    (A1 maxA maxB:Int) (aRange:A1≤c.headA ∧ c.headA≤maxA) (bRange:Bp≤ALo ∧ ALo≤maxB)
    (aChart:∀ z,A1≤z → z≤maxA → homeA (c.tapeA z)=decide (z=A1))
    (bChart:∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (c.tapeB z))=decide (z=Bp))
    (aLease:∀ z,A1≤z → z≤maxA → ownsA z) (bLease:∀ z,Bp≤z → z≤maxB → ownsB z)
    (guideFactor:∀ w,guide w=decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2)))
    (lowFactor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → low x=low y)
    (homeAFactor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → homeA x=homeA y)
    (homeBFactor:∀ x y,texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) y) →
      stationarySlotPayload (texEpochRecordGuidePos hg) x=stationarySlotPayload (texEpochRecordGuidePos hg) y →
      homeB (F.oldWord x)=homeB (F.oldWord y))
    (baseRest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      let cm:=texActualR6CoreModeMaterial q W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB baseRest) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (returned:Fin Q) (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 W.lanes (TexUnitMountedControl uUnit vUnit W.lanes g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction W.lanes (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction W.lanes (Fin g)))) :
    let _C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    let prepSeed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c))
    let prepPaid:=(K*m+K*m+2)+(4*m+2)
    let readPaid:=((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j:Fin W.lanes=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let writerPaid:=(List.ofFn bill).sum
    let prepOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 0
      (texActualR6LateCodeThreePrepareRoomMaterial W) (texActualR6LateCodeThreePrepareExitMaterial q W) i)
    let seed:=texActualMovingRetagCfgMaterial prepOut prepSeed
    let total:=prepPaid+1+(readPaid+writerPaid)
    let reached:=run S seed total
    let clock:=((Bc-1)-(Bp+Int.ofNat s)).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u
    let homeTime:=(reached.headA-A1).toNat+1+((ALo-Bp).toNat+1)
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (x:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)):=texActualNonrootPhysicalWrap (u:=uUnit) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    j<2^u ∧
    (j+1<2^u → let tail:=clock+(1+K*m);let final:=run S seed (total+tail);
      final.state=lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩) ∧
      final.headA=allocatedSeed.headA+Int.ofNat ((j+1)*(K*m)) ∧ final.headB=ALo ∧
      final.tapeA=reached.tapeA ∧
      (∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z)) ∧
      (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z) ∧
      texSlotCounterValue u (fun i=>F.digit (final.tapeB (ALo+Int.ofNat i)))=j+1 ∧
      Work (total+tail) (wrap seed)=some (wrap final,
        texTwoTapeOriginalQuietReports (run S seed) cursor ordinal 0 total++
        texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 tail) ∧
      (∀ t≤total+tail,∀ (z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit vUnit W.lanes g))
        (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
        (OriginalPaperParallelAction W.lanes (Fin g)))
      (rs:List (TrailingReport 2 (OriginalPaperParallelAction W.lanes (Fin g)) (Fin W.lanes→Fin g))),Work t (wrap seed)=some (z,rs) → ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      ∀ t≤total+tail,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
    (j+1=2^u → let tail:=clock+homeTime;let final:=run S seed (total+tail);
      final.state=lift (texActualR6ReturnedModeMaterial q W) ∧ final.headA=A1 ∧ final.headB=Bp ∧
      final.tapeA=reached.tapeA ∧
      (∀ z,F.oldWord (final.tapeB z)=F.oldWord (reached.tapeB z)) ∧
      (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=reached.tapeB z) ∧
      texSlotCounterValue u (fun i=>F.digit (final.tapeB (ALo+Int.ofNat i)))=0 ∧
      Work (total+tail) (wrap seed)=some (wrap final,
        texTwoTapeOriginalQuietReports (run S seed) cursor ordinal 0 total++
        texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 tail) ∧
      (∀ t≤total+tail,∀ (z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit vUnit W.lanes g))
        (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
        (OriginalPaperParallelAction W.lanes (Fin g)))
      (rs:List (TrailingReport 2 (OriginalPaperParallelAction W.lanes (Fin g)) (Fin W.lanes→Fin g))),Work t (wrap seed)=some (z,rs) → ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      ∀ t≤total+tail,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) := by
  intro C prepSeed prepPaid readPaid n bill writerPaid prepOut seed total reached clock homeTime P wrap Work
  let rest:=texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB baseRest
  obtain ⟨mode,ha0,hb0,_,oldHeld,_,_,_,_,outerHeld,firstSafe,firstOwn⟩:=
    texActualR6LateCodeThreeSelectedPositiveMeasuredMaterial W hk hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      c entry Bp Bc B0 K m s room mp sp e ep scale atB align wholeLo shortLo shortHi wholeHi shortChart
      childHeader childChart parentSpan homeChart parentChart ownsA ownsB grant leaseA recordGrant cross
      childLease recordLease opcodeLease parentLease parentRead lease park back shortLease
      L center left right marked writerHome writerLease writeStationary rest lift S zero nonzero covered
  obtain ⟨outside,controls⟩:=
    texActualR6LateCodeThreeSelectedPositiveRawCustodyMaterial W hk hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      c entry Bp Bc B0 K m s room mp sp e ep scale atB align wholeLo shortLo shortHi wholeHi shortChart
      childHeader childChart parentSpan homeChart parentChart ownsA ownsB grant leaseA recordGrant cross
      childLease recordLease opcodeLease parentLease parentRead lease park back shortLease
      L center left right marked writerHome writerLease writeStationary rest lift S zero nonzero covered
  obtain ⟨bound,more,last⟩:=
    texActualR6SelectedLateBranchFromCodeThreeMaterial W hk C hN hg h0 hc hb hB hd hh hr hw ha hA hp loB hiB stop baseRest
      lift S zero returned F guide c reached mode (Bp+Int.ofNat s) Bc ALo hb0 span ha0 L center u j K m up width high
      rightChart ruler actualIndex putFirst putLater allocatedSeed allocated guides low readFirst readLater atA guideHeld
      ownsA ownsB counterWrite ownA corridor arith wholeLease A1 Bp maxA maxB aRange bRange homeA homeB aChart bChart aLease bLease
      left right separate oldHeld controls outerHeld outside guideFactor lowFactor homeAFactor homeBFactor
      nonzero covered launch workHigh unit fixed source coins ordinal coin cursor latch
  refine ⟨bound,?_,?_⟩
  · intro small tail final
    obtain ⟨nextMode,nextA,nextB,nextTape,nextOld,nextOutside,_,nextIndex,nextOwn,nextWork⟩:=more small
    have joined:=texActualCodeThreeBranchQuietWorkJoinedMaterial S zero returned launch workHigh unit fixed source coins
      ordinal coin cursor latch seed total tail ownsA ownsB firstSafe firstOwn nextWork nextOwn
    have same:final=run S reached tail:=joined.1
    refine ⟨?_,?_,?_,?_,?_,?_,?_,joined.2.1,joined.2.2.1,joined.2.2.2⟩
    · rw [same]; exact nextMode
    · rw [same]; exact nextA
    · rw [same]; exact nextB
    · rw [same]; exact nextTape
    · rw [same]; exact nextOld
    · rw [same]; exact nextOutside
    · rw [same]; exact nextIndex
  · intro exhausted tail final
    obtain ⟨nextMode,nextA,nextB,nextTape,nextOld,nextOutside,_,nextIndex,nextOwn,nextWork⟩:=last exhausted
    have joined:=texActualCodeThreeBranchQuietWorkJoinedMaterial S zero returned launch workHigh unit fixed source coins
      ordinal coin cursor latch seed total tail ownsA ownsB firstSafe firstOwn nextWork nextOwn
    have same:final=run S reached tail:=joined.1
    refine ⟨?_,?_,?_,?_,?_,?_,?_,joined.2.1,joined.2.2.1,joined.2.2.2⟩
    · rw [same]; exact nextMode
    · rw [same]; exact nextA
    · rw [same]; exact nextB
    · rw [same]; exact nextTape
    · rw [same]; exact nextOld
    · rw [same]; exact nextOutside
    · rw [same]; exact nextIndex

end TwoTapes.Physical.Preparation
