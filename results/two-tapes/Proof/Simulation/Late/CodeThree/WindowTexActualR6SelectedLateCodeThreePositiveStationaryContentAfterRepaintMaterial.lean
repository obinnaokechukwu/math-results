module
public import WindowTexActualR6SelectedLateCodeThreePositiveBranchFromRepaintMaterial
public import WindowTexActualLateCodeThreeStationaryDatumTransferMaterial
public import WindowTexActualR6SelectedLateCodeThreePositiveBranchAfterActualRepaintMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Exact final stationary data of the actual selected code3 slot.
The actual child readback supplies the physical datum, and the
same measured writer/branch receipts give both copied and
uncopied stationary lane words on the final actual configuration.
No replacement writer or computed future chart. -/
theorem texActualR6SelectedLateCodeThreePositiveStationaryContentMaterial {q Q p a b0 hGuide g raw qa uUnit vUnit:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (hg:0<hGuide) (h0:0<2*b0) (hc:0<TexFixedArithBase b0) (hb:0<ConsumedPackedB (TexFixedArithBase b0))
    (hB:0<TexFixedArithRaw b0) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b0)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b0)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b0))))) (gr:0<(TexEpochRecordGuideSize hGuide))
    (E:Fin p≃TexOriginalLogicalRecord W.lanes g) (filler:Fin p)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB (TexFixedArithRaw b0))→Bool)
    (repainted:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (Bp Bc B0:Int) (K m s:Nat) (room:8≤K) (mp:0<m) (sp:0<s) (e:Nat) (ep:0<e)
    (scale:m=2^e) (atB:repainted.headB=Bc) (align:B0+Int.ofNat (m-1)=Bc-2)
    (wholeLo:∀ i<K*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (repainted.tapeA (repainted.headA+Int.ofNat i))))=decide (i=0))
    (shortLo:∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA
       (repainted.tapeA (repainted.headA+Int.ofNat i)))=decide (i=0))
    (shortHi:∀ i<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
       (repainted.tapeA (repainted.headA+Int.ofNat i)))=decide (i+1=m))
    (wholeHi:∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (repainted.tapeA (repainted.headA+Int.ofNat i))))=decide (i+1=K*m))
    (shortChart:∀ i<m,let w:=repainted.tapeB (B0+Int.ofNat i);
      shortLoB (F.oldWord w)=decide (i=0) ∧ shortHiB (F.oldWord w)=decide (i+1=m))
    (childHeader:∀ i<e,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (repainted.tapeB (Bc+Int.ofNat i))))=decide (i+1=e))
    (childChart:∀ i<e,(texChildHeaderPackedWriter hd).first (unitRulerOld hr (stationarySlotOld gr (repainted.tapeB (Bc+Int.ofNat i))))=decide (i=0))
    (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (repainted.tapeB z)))))=decide (z=Bp))
    (parentChart:∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (repainted.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ z,repainted.headA≤z → z≤repainted.headA+Int.ofNat (4*m) → ownsA z)
    (recordGrant:∀ i≤4*m,ownsA (repainted.headA+Int.ofNat i) ∧ grant (repainted.headA+Int.ofNat i))
    (cross:∀ i≤2,ownsB (Bc-2+Int.ofNat i))
    (childLease:∀ i≤e,ownsB (Bc+Int.ofNat i))
    (recordLease:∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i))
    (opcodeLease:ownsB (Bc-1))
    (parentLease:∀ z,Bp≤z → z≤Bc-2 → ownsB z) (parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i))
    (lease:∀ i<K*m,ownsA (repainted.headA+Int.ofNat i) ∧ grant (repainted.headA+Int.ofNat i))
    (park:ownsB repainted.headB) (back:∀ i≤2,ownsB (Bc-Int.ofNat i))
    (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (L:Nat) (center:Fin W.lanes→Nat) (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L)
    (marked:∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (repainted.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j).2=decide (i=center j))
    (writerHome:∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (repainted.tapeB (Bp+Int.ofNat i)))))))=decide (i=0))
    (writerLease:∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (writeStationary:∀ j i,i<4*m+1→grant (Bp+Int.ofNat s+Int.ofNat (center j-2*m+i)))
    (loB hiB guide:Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)→Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin raw→Bool)
    (u j:Nat) (up:0<u) (width:0<K*m) (ALo:Int)
    (span:Bp+Int.ofNat s≤Bc-1) (high:ALo+Int.ofNat (u-1)=Bc-2)
    (separate:Bp+Int.ofNat s+Int.ofNat (4*L)<ALo)
    (rightChart:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → guide (repainted.tapeB z)=decide (z=Bc-1))
    (ruler:∀ i<u,let w:=repainted.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex:texSlotCounterValue u (fun i=>F.digit (repainted.tapeB (ALo+Int.ofNat i)))=j)
    (putFirst putLater:Fin (TexActualSuccessShiftA p a)→Bool→Bool→Fin (TexActualSuccessShiftA p a))
    (allocatedSeed:Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (allocated:Configuration qa (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (guides:TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (readFirst:∀ y l h,low (putFirst y l h)=l) (readLater:∀ y l h,low (putLater y l h)=l)
    (atA:repainted.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)))
    (guideHeld:∀ z,low (repainted.tapeA z)=low (allocated.tapeA z))
    (ownA:ownsA repainted.headA)
    (corridor:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → ownsB z)
    (counterWrite:Int→Prop) (arith:∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease:∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
    (A1 maxA maxB:Int) (aRange:A1≤repainted.headA ∧ repainted.headA≤maxA) (bRange:Bp≤ALo ∧ ALo≤maxB)
    (aChart:∀ z,A1≤z → z≤maxA → homeA (repainted.tapeA z)=decide (z=A1))
    (bChart:∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (repainted.tapeB z))=decide (z=Bp))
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
    (atMode:repainted.state=lift (texActualR6LateReturnResetModeMaterial q W))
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
    let prepPaid:=(K*m+K*m+2)+(4*m+2)
    let readPaid:=((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j:Fin W.lanes=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let writerPaid:=(List.ofFn bill).sum
    let seed:=repainted
    let total:=prepPaid+1+(readPaid+writerPaid)
    let reached:=run S seed total
    let clock:=((Bc-1)-(Bp+Int.ofNat s)).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u
    let homeTime:=(reached.headA-A1).toNat+1+((ALo-Bp).toNat+1)
    let D:=Bp+Int.ofNat s
    let datum:=fun i=>stationaryTaggedSlotData hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr
        (repainted.tapeB ((Bc+Int.ofNat e)+Int.ofNat i))))))
    let word:=fun w=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w)
    j<2^u ∧
    (j+1<2^u → let tail:=clock+(1+K*m);let final:=run S seed (total+tail);
      (∀ l i,i<4*m+1→word (final.tapeB (D+Int.ofNat (center l-2*m+i))) l=E (datum i) l) ∧
      (∀ l z,D≤z → z≤D+Int.ofNat (4*L) → (∀ i<4*m+1,z≠D+Int.ofNat (center l-2*m+i))→
        word (final.tapeB z) l=word (repainted.tapeB z) l)) ∧
    (j+1=2^u → let tail:=clock+homeTime;let final:=run S seed (total+tail);
      (∀ l i,i<4*m+1→word (final.tapeB (D+Int.ofNat (center l-2*m+i))) l=E (datum i) l) ∧
      (∀ l z,D≤z → z≤D+Int.ofNat (4*L) → (∀ i<4*m+1,z≠D+Int.ofNat (center l-2*m+i))→
        word (final.tapeB z) l=word (repainted.tapeB z) l)) := by
  intro prepPaid readPaid n bill writerPaid seed total reached clock homeTime D datum word
  let c:=phaseSpliceView (0:Fin 2) repainted
  let rest:=texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB baseRest
  obtain ⟨_,_,_,_,_,_,writes,kept,_,_,_,_⟩:=
    texActualR6LateCodeThreeSelectedPositiveMeasuredMaterial W hk hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    c rfl Bp Bc B0 K m s room mp sp e ep scale atB align wholeLo shortLo shortHi wholeHi shortChart
    childHeader childChart parentSpan homeChart parentChart ownsA ownsB grant leaseA recordGrant cross
    childLease recordLease opcodeLease parentLease parentRead lease park back shortLease
    L center left right marked writerHome writerLease writeStationary rest lift S zero nonzero covered
  have seedEq:=texActualR6LateCodeThreeSeedFromRepaintMaterial W lift repainted atMode
  have exactSeed:texActualMovingRetagCfgMaterial
      (fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 0
        (texActualR6LateCodeThreePrepareRoomMaterial W) (texActualR6LateCodeThreePrepareExitMaterial q W) i))
      (phaseSpliceOldCfg 8 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c)))=repainted := seedEq
  simp only [exactSeed] at writes kept
  obtain ⟨live,more,last⟩:=
    texActualR6SelectedLateCodeThreePositiveBranchFromRepaintMaterial W hk hg h0 hc hb hB hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    repainted Bp Bc B0 K m s room mp sp e ep scale atB align wholeLo shortLo shortHi wholeHi shortChart
    childHeader childChart parentSpan homeChart parentChart ownsA ownsB grant leaseA recordGrant cross
    childLease recordLease opcodeLease parentLease parentRead lease park back shortLease
    L center left right marked writerHome writerLease writeStationary loB hiB guide low homeA stop homeB
    u j up width ALo span high separate rightChart ruler actualIndex putFirst putLater allocatedSeed allocated guides readFirst readLater atA guideHeld ownA corridor counterWrite arith wholeLease
    A1 maxA maxB aRange bRange aChart bChart aLease bLease guideFactor lowFactor homeAFactor homeBFactor
    baseRest lift atMode S zero nonzero covered returned launch workHigh unit fixed source coins ordinal coin cursor latch
  refine ⟨live,?_,?_⟩
  · intro bound tail final
    obtain ⟨_,_,_,_,_,outside,_,_,_,_⟩:=more bound
    exact texActualLateCodeThreeStationaryDatumTransferMaterial hp hd hh hr gr E repainted reached final D ALo m L u center
      left right separate datum writes kept outside
  · intro bound tail final
    obtain ⟨_,_,_,_,_,outside,_,_,_,_⟩:=last bound
    exact texActualLateCodeThreeStationaryDatumTransferMaterial hp hd hh hr gr E repainted reached final D ALo m L u center
      left right separate datum writes kept outside

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual nonfirst selected child-return range3 repaint reaches the
code3 chart on the same S and preserves the full child B record.
The subsequent actual writer and branch render both copied and
uncopied stationary lane words in the attained next slot or
returned parent, with data from the exact child-return tape. -/
theorem texActualR6SelectedLateCodeThreePositiveStationaryContentAfterRepaintMaterial {q Q p a b0 hGuide g raw qa uUnit vUnit:Nat} (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (hg:0<hGuide) (h0:0<2*b0) (hc:0<TexFixedArithBase b0) (hb:0<ConsumedPackedB (TexFixedArithBase b0))
    (hB:0<TexFixedArithRaw b0) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (ha0:0<a) (hp:0<p) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b0)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b0)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b0))))) (gr:0<(TexEpochRecordGuideSize hGuide))
    (E:Fin p≃TexOriginalLogicalRecord W.lanes g) (filler:Fin p)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB (TexFixedArithRaw b0))→Bool)
    (before:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (Bp Bc B0:Int) (K m s:Nat) (room:8≤K) (mp:0<m) (sp:0<s) (e:Nat) (ep:0<e)
    (scale:m=2^e) (atB:before.headB=Bc) (align:B0+Int.ofNat (m-1)=Bc-2)
    (shortChart:∀ i<m,let w:=before.tapeB (B0+Int.ofNat i);
      shortLoB (F.oldWord w)=decide (i=0) ∧ shortHiB (F.oldWord w)=decide (i+1=m))
    (childHeader:∀ i<e,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (before.tapeB (Bc+Int.ofNat i))))=decide (i+1=e))
    (childChart:∀ i<e,(texChildHeaderPackedWriter hd).first (unitRulerOld hr (stationarySlotOld gr (before.tapeB (Bc+Int.ofNat i))))=decide (i=0))
    (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (before.tapeB z)))))=decide (z=Bp))
    (parentChart:∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (before.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ z,before.headA≤z → z≤before.headA+Int.ofNat (4*m) → ownsA z)
    (recordGrant:∀ i≤4*m,ownsA (before.headA+Int.ofNat i) ∧ grant (before.headA+Int.ofNat i))
    (cross:∀ i≤2,ownsB (Bc-2+Int.ofNat i))
    (childLease:∀ i≤e,ownsB (Bc+Int.ofNat i))
    (recordLease:∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i))
    (opcodeLease:ownsB (Bc-1))
    (parentLease:∀ z,Bp≤z → z≤Bc-2 → ownsB z) (parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i))
    (lease:∀ i<K*m,ownsA (before.headA+Int.ofNat i) ∧ grant (before.headA+Int.ofNat i))
    (park:ownsB before.headB) (back:∀ i≤2,ownsB (Bc-Int.ofNat i))
    (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (L:Nat) (center:Fin W.lanes→Nat) (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L)
    (marked:∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (before.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j).2=decide (i=center j))
    (writerHome:∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (before.tapeB (Bp+Int.ofNat i)))))))=decide (i=0))
    (writerLease:∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (writeStationary:∀ j i,i<4*m+1→grant (Bp+Int.ofNat s+Int.ofNat (center j-2*m+i)))
    (loB hiB guide:Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)→Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin raw→Bool)
    (u j:Nat) (up:0<u) (width:0<K*m) (ALo:Int)
    (span:Bp+Int.ofNat s≤Bc-1) (high:ALo+Int.ofNat (u-1)=Bc-2)
    (separate:Bp+Int.ofNat s+Int.ofNat (4*L)<ALo)
    (rightChart:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → guide (before.tapeB z)=decide (z=Bc-1))
    (ruler:∀ i<u,let w:=before.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex:texSlotCounterValue u (fun i=>F.digit (before.tapeB (ALo+Int.ofNat i)))=j)
    (putFirst putLater:Fin (TexActualSuccessShiftA p a)→Bool→Bool→Fin (TexActualSuccessShiftA p a))
    (allocatedSeed:Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (allocated:Configuration qa (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (guides:TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (readFirst:∀ y l h,low (putFirst y l h)=l) (readLater:∀ y l h,low (putLater y l h)=l)
    (atA:before.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)))
    (ownA:ownsA before.headA)
    (corridor:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → ownsB z)
    (counterWrite:Int→Prop) (arith:∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease:∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
    (A1 maxA maxB:Int) (aRange:A1≤before.headA ∧ before.headA≤maxA) (bRange:Bp≤ALo ∧ ALo≤maxB)
    (bChart:∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (before.tapeB z))=decide (z=Bp))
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
    (slotWidth:W.slotFactor=K) (jpos:0<j) (jLive:j<2^u) (allocBase:allocatedSeed.headA=A1)
    (lowCanonical:∀ w,low w=rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w)))
    (homeCanonical:∀ w,homeA w=texSelectedAllocatorRawOrigin ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    (shortLoFactor:∀ w,loB w=shortLoB (F.oldWord w))
    (shortHiFactor:∀ w,hiB w=shortHiB (F.oldWord w))
    (oldLow:∀ z,(∀ i<K*m,z≠before.headA+Int.ofNat i)→low (before.tapeA z)=low (allocated.tapeA z))
    (oldOrigin:∀ z,A1≤z → z≤maxA → (∀ i<K*m,z≠before.headA+Int.ofNat i)→homeA (before.tapeA z)=decide (z=A1))
    (baseBefore:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (atMode:before.state=lift (texActualR6MovingRangeSubModeMaterial q W 3 0
      (texActualR6LateReturnRepaintRoomMaterial W) (0:Fin (3+(W.slotFactor+11)+3))))
    (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (zero:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial q W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      let cm:=texActualR6CoreModeMaterial q W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W ha0 hN hw ha hA hp loB hiB baseBefore)) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (paintNonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 3),lift (texActualR6CoreModeMaterial q W 3 loc)≠zero)
    (paintRows:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 3)) x y,
      let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
      let cm:=texActualR6CoreModeMaterial q W 3 loc
      let z:=texActualR6RangeExtraIndexMaterial W 3 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W ha0 hN hw ha hA hp loB hiB baseBefore)) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (returned:Fin Q) (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 W.lanes (TexUnitMountedControl uUnit vUnit W.lanes g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction W.lanes (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction W.lanes (Fin g)))) :
    let paintPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
    let repainted:=run S before paintPaid
    let prepPaid:=(K*m+K*m+2)+(4*m+2)
    let readPaid:=((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j:Fin W.lanes=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let writerPaid:=(List.ofFn bill).sum
    let seed:=repainted
    let total:=prepPaid+1+(readPaid+writerPaid)
    let reached:=run S seed total
    let clock:=((Bc-1)-(Bp+Int.ofNat s)).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u
    let homeTime:=(reached.headA-A1).toNat+1+((ALo-Bp).toNat+1)
    let D:=Bp+Int.ofNat s
    let datum:=fun i=>stationaryTaggedSlotData hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr
        (before.tapeB ((Bc+Int.ofNat e)+Int.ofNat i))))))
    let word:=fun w=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w)
    j<2^u ∧
    (j+1<2^u → let tail:=clock+(1+K*m);let final:=run S before (paintPaid+(total+tail));
      (∀ l i,i<4*m+1→word (final.tapeB (D+Int.ofNat (center l-2*m+i))) l=E (datum i) l) ∧
      (∀ l z,D≤z → z≤D+Int.ofNat (4*L) → (∀ i<4*m+1,z≠D+Int.ofNat (center l-2*m+i))→
        word (final.tapeB z) l=word (before.tapeB z) l)) ∧
    (j+1=2^u → let tail:=clock+homeTime;let final:=run S before (paintPaid+(total+tail));
      (∀ l i,i<4*m+1→word (final.tapeB (D+Int.ofNat (center l-2*m+i))) l=E (datum i) l) ∧
      (∀ l z,D≤z → z≤D+Int.ofNat (4*L) → (∀ i<4*m+1,z≠D+Int.ofNat (center l-2*m+i))→
        word (final.tapeB z) l=word (before.tapeB z) l)) := by
  intro paintPaid repainted prepPaid readPaid n bill writerPaid seed total reached clock homeTime D datum word
  have kp:0<W.slotFactor:=by rw [slotWidth]; omega
  have nonfirst:A1<before.headA:=by
    rw [atA,allocBase]
    have step:0<Int.ofNat (j*(K*m)):=Int.ofNat_lt.mpr (Nat.mul_pos jpos width)
    omega
  have alloc:=texActualLateCodeThreeAllocatedSlotLowMaterial K m (2^u) j jLive putFirst putLater
    allocatedSeed allocated before guides low readFirst readLater atA
  have allocLow:∀ i<W.slotFactor*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (allocated.tapeA (before.headA+Int.ofNat i))))=decide (i=0) := by
    rw [slotWidth]
    intro i hi
    rw [←lowCanonical]
    exact alloc i hi
  have previousLow:∀ z,(∀ i<W.slotFactor*m,z≠before.headA+Int.ofNat i)→
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (before.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (allocated.tapeA z))) := by
    rw [slotWidth]
    intro z miss
    rw [←lowCanonical,←lowCanonical]
    exact oldLow z miss
  have previousHome:∀ z,A1≤z → z≤maxA → (∀ i<W.slotFactor*m,z≠before.headA+Int.ofNat i)→
      texSelectedAllocatorRawOrigin ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (before.tapeA z))=decide (z=A1) := by
    rw [slotWidth]
    intro z lo hi miss
    rw [←homeCanonical]
    exact oldOrigin z lo hi miss
  have shortMarks:∀ i<m,let w:=before.tapeB (B0+Int.ofNat i);loB w=decide (i=0) ∧ hiB w=decide (i+1=m) := by
    intro i hi
    simp only [shortLoFactor,shortHiFactor]
    exact shortChart i hi
  have paintLease:∀ i<W.slotFactor*m,ownsA (before.headA+Int.ofNat i) ∧ grant (before.headA+Int.ofNat i) := by
    rw [slotWidth]
    exact lease
  let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
  have actualPaint:=texActualR6LateCodeThreeActualRepaintChartsMaterial W hk C ha0 hN hw ha hA hp loB hiB guide F
    low homeA stop homeB baseBefore lift S zero returned paintNonzero paintRows before atMode Bc B0 m kp mp atB align shortMarks
    ownsA ownsB grant paintLease shortLease back allocated A1 maxA nonfirst allocLow previousLow previousHome
    launch workHigh unit fixed source coins ordinal coin cursor latch
  rw [slotWidth] at actualPaint
  obtain ⟨_paintWork,paintMode,_paintOwn,_paintCap,headNow,bNow,tapeNow,wholeLo,wholeHi,shortLo,shortHi,lowNow,homeNow⟩:=actualPaint
  have tapeExact:repainted.tapeB=before.tapeB:=tapeNow
  have headExact:repainted.headA=before.headA:=headNow
  have guideHeldNow:∀ z,low (repainted.tapeA z)=low (allocated.tapeA z):=by
    intro z
    rw [lowCanonical,lowCanonical]
    exact lowNow z
  have aChartNow:∀ z,A1≤z → z≤maxA → homeA (repainted.tapeA z)=decide (z=A1):=by
    intro z lo hi
    rw [homeCanonical]
    exact homeNow z lo hi
  have headBNow:repainted.headB=before.headB:=bNow.trans atB.symm
  have shortChartNow:∀ i<m,let w:=repainted.tapeB (B0+Int.ofNat i);
      shortLoB (F.oldWord w)=decide (i=0) ∧ shortHiB (F.oldWord w)=decide (i+1=m) := by
    rw [tapeExact]
    exact shortChart
  have childHeaderNow:∀ i<e,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (repainted.tapeB (Bc+Int.ofNat i))))=decide (i+1=e) := by
    rw [tapeExact]
    exact childHeader
  have childChartNow:∀ i<e,(texChildHeaderPackedWriter hd).first (unitRulerOld hr (stationarySlotOld gr (repainted.tapeB (Bc+Int.ofNat i))))=decide (i=0) := by
    rw [tapeExact]
    exact childChart
  have homeChartNow:∀ z,Bp≤z → z≤Bc-2 → oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (repainted.tapeB z)))))=decide (z=Bp) := by
    rw [tapeExact]
    exact homeChart
  have parentChartNow:∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (repainted.tapeB (Bp+Int.ofNat i))))=decide (i+1=s) := by
    rw [tapeExact]
    exact parentChart
  have leaseANow:∀ z,repainted.headA≤z → z≤repainted.headA+Int.ofNat (4*m) → ownsA z := by
    rw [headExact]
    exact leaseA
  have recordGrantNow:∀ i≤4*m,ownsA (repainted.headA+Int.ofNat i) ∧ grant (repainted.headA+Int.ofNat i) := by
    rw [headExact]
    exact recordGrant
  have leaseNow:∀ i<K*m,ownsA (repainted.headA+Int.ofNat i) ∧ grant (repainted.headA+Int.ofNat i) := by
    rw [headExact]
    exact lease
  have parkNow:ownsB repainted.headB := by
    simpa only [headBNow] using park
  have markedNow:∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (repainted.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j).2=decide (i=center j) := by
    rw [tapeExact]
    exact marked
  have writerHomeNow:∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (repainted.tapeB (Bp+Int.ofNat i)))))))=decide (i=0) := by
    rw [tapeExact]
    exact writerHome
  have rightChartNow:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → guide (repainted.tapeB z)=decide (z=Bc-1) := by
    rw [tapeExact]
    exact rightChart
  have rulerNow:∀ i<u,let w:=repainted.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u) := by
    rw [tapeExact]
    exact ruler
  have actualIndexNow:texSlotCounterValue u (fun i=>F.digit (repainted.tapeB (ALo+Int.ofNat i)))=j := by
    rw [tapeExact]
    exact actualIndex
  have atANow:repainted.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)) := by
    rw [headExact]
    exact atA
  have ownANow:ownsA repainted.headA := by
    rw [headExact]
    exact ownA
  have aRangeNow:A1≤repainted.headA ∧ repainted.headA≤maxA := by
    rw [headExact]
    exact aRange
  have bChartNow:∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (repainted.tapeB z))=decide (z=Bp) := by
    rw [tapeExact]
    exact bChart
  obtain ⟨live,more,last⟩:=
    texActualR6SelectedLateCodeThreePositiveStationaryContentMaterial W hk hg h0 hc hb hB hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    repainted Bp Bc B0 K m s room mp sp e ep scale bNow align wholeLo shortLo shortHi wholeHi shortChartNow
    childHeaderNow childChartNow parentSpan homeChartNow parentChartNow ownsA ownsB grant leaseANow recordGrantNow cross
    childLease recordLease opcodeLease parentLease parentRead leaseNow parkNow back shortLease
    L center left right markedNow writerHomeNow writerLease writeStationary loB hiB guide low homeA stop homeB
    u j up width ALo span high separate rightChartNow rulerNow actualIndexNow putFirst putLater allocatedSeed allocated guides readFirst readLater atANow guideHeldNow ownANow corridor counterWrite arith wholeLease
    A1 maxA maxB aRangeNow bRange aChartNow bChartNow aLease bLease guideFactor lowFactor homeAFactor homeBFactor
    (texActualR6LateRangeThreeDirectMaterial W ha0 hN hw ha hA hp loB hiB baseBefore) lift paintMode S zero nonzero covered returned launch workHigh unit fixed source coins ordinal coin cursor latch
  refine ⟨live,?_,?_⟩
  · intro bound tail final
    have actual:=
      more bound
    have eq:final=run S seed (total+tail):=texActualMovingRunAddMaterial S before paintPaid (total+tail)
    change (∀ l i,i<4*m+1→word ((run S seed (total+tail)).tapeB (D+Int.ofNat (center l-2*m+i))) l=
        E (stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
          (stationarySlotOld gr (repainted.tapeB ((Bc+Int.ofNat e)+Int.ofNat i))))))) l) ∧
      (∀ l z,D≤z → z≤D+Int.ofNat (4*L) → (∀ i<4*m+1,z≠D+Int.ofNat (center l-2*m+i))→
        word ((run S seed (total+tail)).tapeB z) l=word (repainted.tapeB z) l) at actual
    rw [tapeExact] at actual
    rw [eq]
    exact actual
  · intro bound tail final
    have actual:=
      last bound
    have eq:final=run S seed (total+tail):=texActualMovingRunAddMaterial S before paintPaid (total+tail)
    change (∀ l i,i<4*m+1→word ((run S seed (total+tail)).tapeB (D+Int.ofNat (center l-2*m+i))) l=
        E (stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
          (stationarySlotOld gr (repainted.tapeB ((Bc+Int.ofNat e)+Int.ofNat i))))))) l) ∧
      (∀ l z,D≤z → z≤D+Int.ofNat (4*L) → (∀ i<4*m+1,z≠D+Int.ofNat (center l-2*m+i))→
        word ((run S seed (total+tail)).tapeB z) l=word (repainted.tapeB z) l) at actual
    rw [tapeExact] at actual
    rw [eq]
    exact actual

end TwoTapes.Physical.Preparation
