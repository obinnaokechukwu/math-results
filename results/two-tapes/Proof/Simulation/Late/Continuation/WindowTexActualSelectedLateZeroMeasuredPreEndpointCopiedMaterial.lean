module
public import WindowTexActualLateZeroMeasuredPreRawPredicatesMaterial
public import WindowTexActualSelectedLateZeroMeasuredPreChildColumnsMaterial
public import WindowTexActualLateZeroCompactOutcomeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

theorem texActualSelectedLateZeroMeasuredPreEndpointCopiedMaterial {q Q uu vv p a b g gamma ar : Nat}
    (W:TexActualR6CoreWidthsMaterial) (_ha0:0<a)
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
    (hm:m=1)
    (ownsA ownsB writeA : Int→Prop)
    (slot : ∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ writeA (Aj+Int.ofNat i))
    (arithLease : ∀ i<u,ownsB (ALo+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (homeLease : ∀ z,Bp≤z → z≤Bc-2 → ownsB z)
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (permitCode writeRecord writeHeader:Int→Prop)
    (rightLease:∀ z,Bp+Int.ofNat s≤z → z≤Bc-1 → ownsB z)
    (code:permitCode (Bc-1))
    (recordB:∀ i≤4,ownsB (Bc+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat i))
    (zeroGrant:writeHeader Bc)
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
    (_workHighExact:∀ w,workHigh w=rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) w))))
    (unit:OriginalPaperPreWorkProgram 2 W.lanes (TexUnitMountedControl uu vv W.lanes gamma) (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (Fin gamma))
    (fixed:Fin vv) (source:CommandSchedule (OriginalPaperParallelAction W.lanes (Fin gamma))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction W.lanes (Fin gamma))))
    (child:Configuration Q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (childEq:let middle:=run S before (u+(m+(m+m))+u)
      let c:=phaseSpliceView (0:Fin 2) middle
      let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E
      child=run S middle (texActualLateZeroCompactOutcomeMaterial C c Bp Bc m s u center).1) :
    (∀ l i,i≤4*m → E (stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) (child.tapeB (Bc+Int.ofNat i)))))) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (before.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i)))) l) := by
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
  let branchPaid:=((Bc-1)-seed.headB).toNat+1+1+11
  let secondPaid:=cut+total+1+branchPaid
  let paid:=firstPaid+secondPaid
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
  have stageActual:=texActualSelectedLateZeroCompactReachedReplayMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E middle
    Aj Bp Bc ALo B0 m s L K u mp sp up room atMid atB4 layout arithEnd
    (by rw [midB]; exact arithChart) (by rw [midB]; exact arithHigh) shortHigh (by rw [midB]; exact shortBChart) center left right
    (by rw [midB]; exact guide) bSpan (by rw [midB]; exact header) midShort midTile (by rw [midB]; exact marked)
    hm ownsLocal ownsB writeA slotLocal arithLease shortLease homeLease readLease bLease
    permitCode writeRecord writeHeader rightLease code recordB zeroGrant
    rest lift S zero returned mode4 nonzero covered launch workHigh unit fixed source coins ordinal coin cursor latch
  obtain ⟨_quiet2,raw2,visit2,mode2⟩:=stageActual
  let localOut:=(texActualLateZeroCompactOutcomeMaterial C c Bp Bc m s u center).2
  let branchOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 (texActualR6LateStageCountMaterial W+3+32)
    (texActualR6LateZeroRoomMaterial W) (texActualR6LateZeroExitMaterial q W) i)
  have sameRun:child=run S middle secondPaid:=childEq
  have same:child=texActualMovingRetagCfgMaterial branchOut localOut:=sameRun.trans raw2
  have sameA:child.tapeA=localOut.tapeA:=congrArg Configuration.tapeA same
  have sameB:child.tapeB=localOut.tapeB:=congrArg Configuration.tapeB same
  obtain ⟨localA,localB,_,localHigh,localCode,_,localCols⟩:=
    texActualSelectedLateZeroFieldsFromStageEnlargedCurrentSlotMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E c rfl
    Aj Bp Bc ALo B0 m s L K u mp sp up room atMid atB4 layout arithEnd
    (by rw [show c.tapeB=before.tapeB from midB]; exact arithChart)
    (by rw [show c.tapeB=before.tapeB from midB]; exact arithHigh) shortHigh
    (by rw [show c.tapeB=before.tapeB from midB]; exact shortBChart) center left right
    (by rw [show c.tapeB=before.tapeB from midB]; exact guide) bSpan (by rw [show c.tapeB=before.tapeB from midB]; exact header)
    midShort midTile (by rw [show c.tapeB=before.tapeB from midB]; exact marked) hm
    ownsLocal ownsB writeA slotLocal arithLease shortLease homeLease readLease bLease
    permitCode writeRecord writeHeader rightLease code recordB zeroGrant
  have cols:∀ l i,i≤4*m→ E (stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) (localOut.tapeB (Bc+Int.ofNat i)))))) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i)))) l:=localCols
  have copied:∀ l i,i≤4*m → E (stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) (child.tapeB (Bc+Int.ofNat i)))))) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (before.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i)))) l := by
    intro l i hi
    have eq:=cols l i hi
    rw [←sameB] at eq
    change _ = texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (middle.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center l-2*m+i)))) l at eq
    rw [midB] at eq
    exact eq
  exact copied

end TwoTapes.Physical.Preparation
