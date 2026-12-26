module
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
public import WindowTexActualSelectedLatePreTwoPhaseI4FenceMaterial
public import WindowTexActualR6LateNextShortAtReachedBranchMaterial
public import WindowTexActualSelectedLatePositiveCompactReachedOpcodeGuideMaterial
public import WindowTexActualLatePositiveCompactOutcomeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual attained range4 next short preserves the whole B word,
then genuine compact positive ingress author preserves the independent
Bp guide at the caller opcode cell. The paid compact result is exactly
the actual same range2 clock of the already measured pre. -/
theorem texActualSelectedLatePositiveNextShortThenPreparedOpcodeGuideMaterial {q Q uu vv p a b g gamma ar : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<g) (kp : 0<W.lanes)
    (E : Fin p≃TexOriginalLogicalRecord W.lanes gamma)
    (before:Configuration Q (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (Aj Bp Bc ALo B0 : Int) (m s L K u : Nat)
    (mp : 0<m) (sp : 0<s) (up:0<u) (room : 8≤K)
    (atA : before.headA=Aj) (atB : before.headB=ALo)
    (layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(W.blocks+2)*m))
    (arithEnd : ALo+Int.ofNat (u-1)=Bc-2)
    (arithChart : let gr:=texEpochRecordGuidePos hg
      let G:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
      ∀ i<u,G.hi (before.tapeB (ALo+Int.ofNat i))=decide (i+1=u))
    (arithHigh : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (before.tapeB (Bc-2)))))=true)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (shortBChart : ∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (before.tapeB (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (center : Fin W.lanes→Nat) (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (guide : ∀ z,Bp≤z → z≤Bc-1 →
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (before.tapeB z)=
        if z=Bp ∨ z=Bc-1 then 1 else 0)
    (bSpan : Bp≤Bc-2)
    (header : ∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (before.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (tileChart : ∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (before.tapeA (Aj+Int.ofNat t))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (t=0))
    (marked : ∀ j i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg)
        (before.tapeB ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j))
    (e:Nat) (mScale:m=2^e)
    (corrected : ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (before.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e))
    (ownsA ownsB writeA : Int→Prop)
    (slot : ∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ writeA (Aj+Int.ofNat i))
    (arithLease : ∀ i<u,ownsB (ALo+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (homeLease : ∀ z,Bp≤z → z≤Bc-2 → ownsB z)
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (pos:0<e) (permitCode grantChild writeRecord:Int→Prop)
    (parentShelfLease:∀ i<e,ownsB (Bp+Int.ofNat i))
    (donorCorridor:∀ z,Bp≤z → z≤Bp+Int.ofNat s → ownsB z)
    (rightLease:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → ownsB z)
    (code:permitCode (Bc-1))
    (childRead:∀ i≤e,ownsB (Bc+Int.ofNat i))
    (childWrite:∀ i<e,grantChild (Bc+Int.ofNat i))
    (recordB:∀ i≤4*m,ownsB (Bc+Int.ofNat e+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat e+Int.ofNat i))
    (backLease:∀ i≤e,ownsB ((Bc+Int.ofNat e)-Int.ofNat i))
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (2*TexSelectedAllocatorFullA p a)→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)→Instruction (q+texActualR6CoreExtraMaterial W) (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (zero returned:Fin Q)
    (atMode4:before.state=lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩))
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠zero)
    (covered:let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E
      ∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 2)) x y,
      let cm:=texActualR6CoreModeMaterial q W 2 loc
      let zz:=texActualR6RangeExtraIndexMaterial W 2 loc
      let row:=texActualR6LateRangeTwoDirectMaterial W C rest zz x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (C3:TexActualLateCodeThreeBanksMaterial W.lanes (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (F4:TexSlotCounterLens (TexEpochRecordGuideSize g*TexFixedArithFullB p b) ar)
    (loB4 hiB4 guide4:Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)→Bool)
    (low4 home4 stop4:Fin (2*TexSelectedAllocatorFullA p a)→Bool) (homeB4:Fin ar→Bool)
    (nonzero4:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 4),lift (texActualR6CoreModeMaterial q W 4 loc)≠zero)
    (covered4:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 4)) x y,
      let cm:=texActualR6CoreModeMaterial q W 4 loc
      let z:=texActualR6RangeExtraIndexMaterial W 4 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W kp C3 (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4 rest) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (fit:u≤2*m)
    (arith4:∀ i<u,let w:=before.tapeB (ALo+Int.ofNat i); F4.lo w=decide (i=0) ∧ F4.hi w=decide (i+1=u))
    (short4:∀ i<m,let w:=before.tapeB (B0+Int.ofNat i); loB4 w=decide (i=0) ∧ hiB4 w=decide (i+1=m))
    (shortFactor4:∀ x y,F4.oldWord x=F4.oldWord y → loB4 x=loB4 y ∧ hiB4 x=hiB4 y)
    (launch:Fin uu) (workHigh:Fin (2*TexSelectedAllocatorFullA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 W.lanes (TexUnitMountedControl uu vv W.lanes gamma) (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (Fin gamma))
    (fixed:Fin vv) (source:CommandSchedule (OriginalPaperParallelAction W.lanes (Fin gamma))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction W.lanes (Fin gamma)))) :
    let firstPaid:=u+(m+(m+m))+u
    let middle:=run S before firstPaid
    let c:=phaseSpliceView (0:Fin 2) middle
    let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E
    let secondPaid:=(texActualLatePositiveCompactOutcomeMaterial C c Bp Bc m s u e center).1
    let child:=run S before (firstPaid+secondPaid)
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (child.tapeB (Bc-1))=
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (before.tapeB (Bc-1)) := by
  intro firstPaid middle c C secondPaid child
  let old:=phaseSpliceView (0:Fin 2) before
  have lease4 (i:Nat)(hi:i<m):ownsA (before.headA+Int.ofNat i) ∧ writeA (before.headA+Int.ofNat i) := by
    rw [atA]
    exact slot i (by omega)
  have shortActual:=texActualR6LateNextShortAtReachedBranchMaterial W kp C3 hN hw ha hA hp E F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4
    rest lift S zero returned nonzero4 covered4 old before before atMode4 ALo B0 Bc u m up mp fit atB arithEnd shortHigh arith4 short4
    (fun _=>⟨rfl,rfl⟩) (fun _=>rfl) shortFactor4 ownsA ownsB writeA lease4 arithLease shortLease
    launch workHigh unit fixed source coins ordinal coin cursor latch
  obtain ⟨_quiet4,_replay4,mode4,head4,atB4,heldB,_visit4,shortNow,navHeld,_ext,_datum,_bound⟩:=shortActual
  have atMid:middle.headA=Aj:=head4.trans atA
  have midB:middle.tapeB=before.tapeB:=heldB
  have midShort (i:Nat)(hi:i<m):let w:=stationarySlotOld (by decide:0<2) (middle.tapeA (Aj+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i+1=m) := by
    change rulerLowBit (texActualDetectorFixedShortRead hp ha hA (middle.tapeA (Aj+Int.ofNat i)))=decide (i=0) ∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA (middle.tapeA (Aj+Int.ofNat i)))=decide (i+1=m)
    rw [←atA]
    exact shortNow i hi
  have midTile (t:Nat)(ht:t<K*m):let w:=stationarySlotOld (by decide:0<2) (middle.tapeA (Aj+Int.ofNat t))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (t=0) := by
    change rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (middle.tapeA (Aj+Int.ofNat t))))=decide (t=0)
    rw [navHeld]
    exact tileChart t ht
  have actualGuide:=
    texActualSelectedLatePositiveCompactReachedOpcodeGuideMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E middle
    Aj Bp Bc ALo B0 m s L K u mp sp up room atMid atB4 layout arithEnd
    (by rw [midB]; exact arithChart) (by rw [midB]; exact arithHigh) shortHigh (by rw [midB]; exact shortBChart) center left right
    (by rw [midB]; exact guide) bSpan (by rw [midB]; exact header) midShort midTile (by rw [midB]; exact marked)
    e mScale (by rw [midB]; exact corrected) ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease
    pos permitCode grantChild writeRecord parentShelfLease donorCorridor rightLease code childRead childWrite recordB backLease
    rest lift S zero returned mode4 nonzero covered launch workHigh unit fixed source coins ordinal coin cursor latch
  have same:child=run S middle secondPaid:=texActualMovingRunAddMaterial S before firstPaid secondPaid
  rw [same]
  have localExact:texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr ((run S middle secondPaid).tapeB (Bc-1))=
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (middle.tapeB (Bc-1)):=actualGuide
  have wordEq:middle.tapeB (Bc-1)=before.tapeB (Bc-1):=congrFun midB (Bc-1)
  exact localExact.trans (congrArg (fun w:Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)=>texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w) wordEq)

end TwoTapes.Physical.Preparation
