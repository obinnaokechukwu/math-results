module
public import WindowTexActualLateDirectBExteriorBelowWritesMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
public import WindowTexActualSelectedLatePositiveMountedQuietReachedCurrentSlotMaterial
public import WindowTexActualR6LateNextShortAtReachedBranchMaterial
public import WindowTexActualR6LateNextShortAtReachedBranchPrefixFieldsMaterial
public import WindowTexActualSelectedLatePositiveMountedCurrentSlotPrefixFieldsMaterial
public import WindowTexActualSelectedLatePreTwoPhaseI4FenceMaterial
public import WindowTexActualR6LateStageSeedFromReachedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual range4 next short and real range2 positive direct branch on one fixed S. The next-short charts are physically authored and carried to the literal reached stage seed; exact paid prefix fields/visits give original parent I4 fence at the actual child inlet. -/
theorem texActualSelectedLatePositiveNextShortThenPreparedMaterial {q Q uu vv p a b g gamma ar : Nat}
    (W:TexActualR6CoreWidthsMaterial) (ha0:0<a)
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
    (nonreturn4:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 4),lift (texActualR6CoreModeMaterial q W 4 loc)≠returned)
    (nonreturn2:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠returned)
    (returnedCore:returned=lift (texActualR6ReturnedModeMaterial q W))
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
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction W.lanes (Fin gamma))))
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (A1:Int) (SB:Nat)
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uu vv W.lanes gamma))
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (OriginalPaperParallelAction W.lanes (Fin gamma)))
    (headerBelow:∀ i<s,Bp+Int.ofNat i<Bc-1)
    (insideA:∀ z,ownsA z→A1≤z ∧ z<A1+Int.ofNat (K*L))
    (insideB:∀ z,ownsB z→Bp≤z ∧ z<Bp+Int.ofNat (SB*L)) :
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize g*TexFixedArithFullB p b
    let firstPaid:=u+(m+(m+m))+u
    let middle:=run S before firstPaid
    let c:=phaseSpliceView (0:Fin 2) middle
    let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E
    let stageSeed:=phaseSpliceOldCfg (11*W.lanes+1) (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 8 c))
    let cut:=(u+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j:Fin W.lanes=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let total:=(List.ofFn bill).sum
    let out:=run C.stages stageSeed (cut+total)
    let seed:=phaseSpliceView (0:Fin 2) out
    let pTime:=(s+1)+(e+(e+e))+s
    let aTime:=((Bc-1)-seed.headB).toNat+1+1
    let branchPaid:=pTime+aTime+(e+(e+e)+e)+(n+(n+n+(e+e)))
    let secondPaid:=cut+total+1+branchPaid
    let paid:=firstPaid+secondPaid
    let child:=run S middle secondPaid
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (x:Configuration Q A D):=texActualNonrootPhysicalWrap (u:=uu) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec (texPreparedBankCountCodec hA hp hB hp hd hr raw) hg)
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A D)=>match w with
      | some (.inr y)=>some (U.token (U.keepB y),U.first (U.keepB y),U.last (U.keepB y))
      | _=>none
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A D)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    (∀ i<s,headerObserve ((wrap before).work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) →
    (∀ j,permanentA ((wrap before).work.tape (0,j))=permanentA (origin.work.tape (0,j))) →
    Work paid (wrap before)=some (wrap child,texTwoTapeOriginalQuietReports (run S before) cursor ordinal 0 paid) ∧
    (∀ t≤paid,Work t (wrap before)=some (wrap (run S before t),texTwoTapeOriginalQuietReports (run S before) cursor ordinal 0 t)) ∧
    texActualPhysicalEventTrace (texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction W.lanes (Fin gamma)) (Reply:=Fin W.lanes→Fin gamma) (run S before) cursor ordinal 0 paid)=[] ∧
    (∀ t≤paid,∀ z rs,Work t (wrap before)=some (z,rs)→
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*L)) ∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) ∧
      (∀ j,permanentA (z.work.tape (0,j))=permanentA (origin.work.tape (0,j)))) ∧
    (∀ t<paid,∀ z rs,Work t (wrap before)=some (z,rs)→¬TexActualWrappedFrameAtReturned returned A1 Bp z) ∧
    (∀ t≤paid,∀ z,z<Aj ∨ Aj+Int.ofNat (K*m)≤z → (run S before t).tapeA z=before.tapeA z) ∧
    (∀ t≤paid,∀ z,z<Bc-1→(run S before t).tapeB z=before.tapeB z) ∧
    child=run S before paid ∧
    child.state=lift (texActualR6PreparedModeMaterial q W) ∧ child.headA=Aj ∧ child.headB=Bc ∧
    unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) (child.tapeB (Bc-1)))=texLateDirectReturnCode ∧
    (∀ i<e,let w:=unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) (child.tapeB (Bc+Int.ofNat i)))
      (texChildHeaderPackedWriter hd).token w=true ∧ (texChildHeaderPackedWriter hd).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hd).last w=decide (i+1=e)) ∧
    (∀ l i,i≤4*m → E (stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) (child.tapeB (Bc+Int.ofNat e+Int.ofNat i)))))) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (before.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i)))) l) ∧
    (∀ i≤4*m,texEpochRecordLeftRead hg (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
    ∀ i≤4*m,stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))))))=(if i=4*m then (1:Fin 2) else 0) := by
  intro A D firstPaid middle c C stageSeed cut n bill total out seed pTime aTime branchPaid secondPaid paid child P wrap Work raw U headerObserve permanentA enterHeader enterA
  let old:=phaseSpliceView (0:Fin 2) before
  let ownsLocal (z:Int):=ownsA z ∧ Aj≤z ∧ z<Aj+Int.ofNat (K*m)
  have slotLocal (i:Nat)(hi:i≤4*m):ownsLocal (Aj+Int.ofNat i) ∧ writeA (Aj+Int.ofNat i) := by
    have h:=slot i hi
    have cap:4*m<K*m:=by
      have four:4<K:=by omega
      exact Nat.mul_lt_mul_of_pos_right four mp
    have ltNat:i<K*m:=lt_of_le_of_lt hi cap
    have nz:(0:Int)≤Int.ofNat i:=Int.natCast_nonneg _
    have ltInt:Int.ofNat i<Int.ofNat (K*m):=Int.ofNat_lt.mpr ltNat
    exact ⟨⟨h.1,by omega,by omega⟩,h.2⟩
  have lease4 (i:Nat)(hi:i<m):ownsLocal (before.headA+Int.ofNat i) ∧ writeA (before.headA+Int.ofNat i) := by
    rw [atA]
    exact slotLocal i (by omega)
  have shortActual:=texActualR6LateNextShortAtReachedBranchMaterial W kp C3 hN hw ha hA hp E F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4
    rest lift S zero returned nonzero4 covered4 old before before atMode4 ALo B0 Bc u m up mp fit atB arithEnd shortHigh arith4 short4
    (fun _=>⟨rfl,rfl⟩) (fun _=>rfl) shortFactor4 ownsLocal ownsB writeA lease4 arithLease shortLease
    launch workHigh unit fixed source coins ordinal coin cursor latch
  obtain ⟨_quiet4,_replay4,mode4,head4,atB4,heldB,visit4,shortNow,navHeld,_ext,_datum,_bound⟩:=shortActual
  have prefix4:=texActualR6LateNextShortAtReachedBranchPrefixFieldsMaterial W kp ha0 C3 hN hw ha hA hp E F4 loB4 hiB4 guide4 low4 home4 stop4 homeB4
    rest lift S zero returned nonzero4 nonreturn4 covered4 old before before atMode4 ALo B0 Bc u m up mp fit atB arithEnd shortHigh arith4 short4
    (fun _=>⟨rfl,rfl⟩) (fun _=>rfl) shortFactor4 ownsLocal ownsB writeA lease4 arithLease shortLease
    launch workHigh unit fixed source coins ordinal coin cursor latch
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
  have stageActual:=texActualSelectedLatePositiveMountedQuietReachedCurrentSlotMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E middle
    Aj Bp Bc ALo B0 m s L K u mp sp up room atMid atB4 layout arithEnd
    (by rw [midB]; exact arithChart) (by rw [midB]; exact arithHigh) shortHigh (by rw [midB]; exact shortBChart) center left right
    (by rw [midB]; exact guide) bSpan (by rw [midB]; exact header) midShort midTile (by rw [midB]; exact marked)
    e mScale (by rw [midB]; exact corrected) ownsLocal ownsB writeA slotLocal arithLease shortLease homeLease readLease bLease
    pos permitCode grantChild writeRecord parentShelfLease donorCorridor rightLease code childRead childWrite recordB backLease
    rest lift S zero returned mode4 nonzero covered launch workHigh unit fixed source coins ordinal coin cursor latch
  obtain ⟨_quiet2,_raw2,visit2,mode2,headA2,headB2,opcode,headers,cols,leftNow,endNow⟩:=stageActual
  have phase2:=texActualSelectedLatePositiveMountedCurrentSlotPrefixFieldsMaterial W ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E c rfl
    Aj Bp Bc ALo B0 m s L K u mp sp up room atMid atB4 layout arithEnd
    (by rw [show c.tapeB=before.tapeB from midB]; exact arithChart)
    (by rw [show c.tapeB=before.tapeB from midB]; exact arithHigh) shortHigh
    (by rw [show c.tapeB=before.tapeB from midB]; exact shortBChart) center left right
    (by rw [show c.tapeB=before.tapeB from midB]; exact guide) bSpan (by rw [show c.tapeB=before.tapeB from midB]; exact header)
    midShort midTile (by rw [show c.tapeB=before.tapeB from midB]; exact marked) e mScale
    (by rw [show c.tapeB=before.tapeB from midB]; exact corrected) ownsLocal ownsB writeA slotLocal arithLease shortLease homeLease readLease bLease
    pos permitCode grantChild writeRecord parentShelfLease donorCorridor rightLease code childRead childWrite recordB backLease
    rest lift S zero returned nonzero covered nonreturn2 returnedCore
  let initial2:Configuration Q A D:=texActualMovingRetagCfgMaterial (fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 0
      (texActualR6LateStageRoomMaterial W) (texActualR6LateStageExitMaterial q W) i)) stageSeed
  have exactSeam:initial2=middle:=texActualR6LateStageSeedFromReachedMaterial W lift middle mode4
  let obs2:=fun w:Fin A=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
  have rawPhase2:
      (∀ t≤secondPaid,(∀ z,obs2 ((run S initial2 t).tapeA z)=obs2 (initial2.tapeA z)) ∧
        ∀ z,z<Bc-1→(run S initial2 t).tapeB z=initial2.tapeB z) ∧
      (∀ t<secondPaid,(run S initial2 t).state≠returned) ∧
      (∀ t<secondPaid,(run S initial2 t).state≠zero) ∧
      (∀ t≤secondPaid,ownsLocal (run S initial2 t).headA ∧ ownsB (run S initial2 t).headB):=phase2
  rw [exactSeam] at rawPhase2
  have fence:=texActualSelectedLatePreTwoPhaseI4FenceMaterial ha0 hN hw ha hA hp hB hd hr hg hinner
    S zero returned launch workHigh unit fixed source coins ordinal coin cursor firstPaid secondPaid K SB L s A1 Bp (Bc-1)
    latch before origin ownsA ownsB headerBelow insideA insideB
    (fun t ht=>⟨(visit4 t ht).1.1,(visit4 t ht).2⟩)
    (fun t ht=>⟨(visit2 t ht).1.1,(visit2 t ht).2⟩)
    (fun t ht=>⟨prefix4.2.2 t ht,prefix4.2.1 t ht⟩)
    (fun t ht=>⟨rawPhase2.2.2.1 t ht,rawPhase2.2.1 t ht⟩)
    (fun t ht=>⟨(prefix4.1 t ht).1,fun z _=>congrFun (prefix4.1 t ht).2 z⟩)
    rawPhase2.1 enterHeader enterA
  obtain ⟨work,quiet,allFence,avoid⟩:=fence
  have away (t:Nat)(ht:t<paid):(run S before t).state≠zero := by
    by_cases first:t<firstPaid
    · exact prefix4.2.2 t first
    · have date:firstPaid+(t-firstPaid)=t:=by omega
      have cap:t-firstPaid<secondPaid:=by unfold paid at ht; omega
      rw [←date,texActualMovingRunAddMaterial]
      exact rawPhase2.2.2.1 (t-firstPaid) cap
  have fullQuiet:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch workHigh unit fixed before source coins ordinal coin cursor paid latch away
  have tileVisits (t:Nat)(ht:t≤paid):Aj≤(run S before t).headA ∧ (run S before t).headA<Aj+Int.ofNat (K*m) := by
    by_cases first:t≤firstPaid
    · exact (visit4 t first).1.2
    · have date:firstPaid+(t-firstPaid)=t:=by omega
      have cap:t-firstPaid≤secondPaid:=by unfold paid at ht; omega
      rw [←date,texActualMovingRunAddMaterial]
      exact (visit2 (t-firstPaid) cap).1.2
  have exterior (t:Nat)(ht:t≤paid)(z:Int)(outside:z<Aj ∨ Aj+Int.ofNat (K*m)≤z):
      (run S before t).tapeA z=before.tapeA z := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have prev:t≤paid:=by omega
      let x:=run S before t
      have visited:=tileVisits t prev
      have away:z≠x.headA:=by
        change Aj≤x.headA ∧ x.headA<Aj+Int.ofNat (K*m) at visited
        omega
      change overwrite x.tapeA x.headA (S x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeA z=before.tapeA z
      rw [overwrite,ite_eq_right away]
      exact ih prev
  have exteriorB:=
    texActualLateDirectBExteriorBelowJoinMaterial S before middle firstPaid secondPaid (Bc-1) rfl
      (fun t ht z _=>congrFun (prefix4.1 t ht).2 z) (fun t ht=>(rawPhase2.1 t ht).2)
  have exactChild:child=run S before paid := (texActualMovingRunAddMaterial S before firstPaid secondPaid).symm
  rw [←exactChild] at work
  have copied:∀ l i,i≤4*m → E (stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) (child.tapeB (Bc+Int.ofNat e+Int.ofNat i)))))) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (before.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i)))) l := by
    intro l i hi
    have eq:=cols l i hi
    change _ = texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (middle.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i)))) l at eq
    rw [midB] at eq
    exact eq
  exact ⟨work,fullQuiet,quiet,allFence,avoid,exterior,exteriorB,exactChild,mode2,headA2,headB2,opcode,headers,copied,leftNow,endNow⟩

end TwoTapes.Physical.Preparation
