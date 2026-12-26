module
public import WindowTexActualSelectedLatePositiveCompactLocalOpcodeGuideMaterial
public import WindowTexActualSelectedLatePositiveCompactReachedOpcodeReplayMaterial
public import WindowTexActualSelectedLatePositiveMountedQuietReachedCurrentSlotMaterial
public import WindowTexActualSelectedLatePositiveMountedQuietEnlargedCurrentSlotMaterial
public import WindowTexActualR6LateStageSeedFromReachedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual reached current-slot range2 input is the literal mounted
late stage seed. The same fixed physical S reaches the real
selected caller's prepared or zero child mode with exact actual
Work and visits; all child header/record data/independent markers
are projected from the attained physical endpoint. -/
theorem texActualSelectedLatePositiveCompactReachedOpcodeGuideMaterial {q Q uu vv kk gg p a b g gamma : Nat}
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
    (reached:Configuration Q (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (Aj Bp Bc ALo B0 : Int) (m s L K u : Nat)
    (mp : 0<m) (sp : 0<s) (up:0<u) (room : 8≤K)
    (atA : reached.headA=Aj) (atB : reached.headB=ALo)
    (layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(W.blocks+2)*m))
    (arithEnd : ALo+Int.ofNat (u-1)=Bc-2)
    (arithChart : let gr:=texEpochRecordGuidePos hg
      let G:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
      ∀ i<u,G.hi (reached.tapeB (ALo+Int.ofNat i))=decide (i+1=u))
    (arithHigh : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (reached.tapeB (Bc-2)))))=true)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (shortBChart : ∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (reached.tapeB (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (center : Fin W.lanes→Nat) (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (guide : ∀ z,Bp≤z → z≤Bc-1 →
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (reached.tapeB z)=
        if z=Bp ∨ z=Bc-1 then 1 else 0)
    (bSpan : Bp≤Bc-2)
    (header : ∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (reached.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (shortAChart : ∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (reached.tapeA (Aj+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i+1=m))
    (tileChart : ∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (reached.tapeA (Aj+Int.ofNat t))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (t=0))
    (marked : ∀ j i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg)
        (reached.tapeB ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j))
    (e:Nat) (mScale:m=2^e)
    (corrected : ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (reached.tapeB (Bp+Int.ofNat i)));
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
    (atMode:reached.state=lift (texActualR6CoreModeMaterial q W 2 ⟨0,by change 0<61+11*W.lanes; omega⟩))
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠zero)
    (covered:let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E
      ∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 2)) x y,
      let cm:=texActualR6CoreModeMaterial q W 2 loc
      let zz:=texActualR6RangeExtraIndexMaterial W 2 loc
      let row:=texActualR6LateRangeTwoDirectMaterial W C rest zz x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (launch:Fin uu) (workHigh:Fin (2*TexSelectedAllocatorFullA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 kk (TexUnitMountedControl uu vv kk gg) (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (Fin gg))
    (fixed:Fin vv) (source:CommandSchedule (OriginalPaperParallelAction kk (Fin gg))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction kk (Fin gg)))) :
    let c:=phaseSpliceView (0:Fin 2) reached
    let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E
    let outcome:=texActualLatePositiveCompactOutcomeMaterial C c Bp Bc m s u e center
    let _z:=outcome.2
    let _branchOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 (texActualR6LateStageCountMaterial W+3)
      (texActualR6LatePositiveRoomMaterial W) (texActualR6LatePositiveExitMaterial q W) i)
    let initial:=reached
    let paid:=outcome.1
    let finish:=run S initial paid
    let _P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let _wrap (x:Configuration Q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b)):=texActualNonrootPhysicalWrap (u:=uu) x fixed ordinal coin cursor latch
    let _Work:=texUnitOriginalRunWork (originalPaperPreDriver _P) source coins
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (finish.tapeB (Bc-1))=
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (reached.tapeB (Bc-1)) := by
  intro c C outcome z branchOut initial paid finish P wrap Work
  have replay:finish=texActualMovingRetagCfgMaterial branchOut z:=
    texActualSelectedLatePositiveCompactReachedOpcodeReplayMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E reached
    Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right
    guide bSpan header shortAChart tileChart marked e mScale corrected ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease
    pos permitCode grantChild writeRecord parentShelfLease donorCorridor rightLease code childRead childWrite recordB backLease
    rest lift S zero returned atMode nonzero covered launch workHigh unit fixed source coins ordinal coin cursor latch
  have guideNow:texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (z.tapeB (Bc-1))=
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (c.tapeB (Bc-1)) :=
    texActualSelectedLatePositiveCompactLocalOpcodeGuideMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E c rfl
      Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right
      guide bSpan header shortAChart tileChart marked e mScale corrected ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease
      pos permitCode grantChild writeRecord parentShelfLease donorCorridor rightLease code childRead childWrite recordB backLease
  have held:finish.tapeB=z.tapeB:=congrArg (fun x=>x.tapeB) replay
  have wordHeld:finish.tapeB (Bc-1)=z.tapeB (Bc-1):=congrFun held (Bc-1)
  have startHeld:c.tapeB (Bc-1)=reached.tapeB (Bc-1):=rfl
  calc
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (finish.tapeB (Bc-1))=
        texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (z.tapeB (Bc-1)):=
      congrArg (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr) wordHeld
    _=texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (c.tapeB (Bc-1)):=guideNow
    _=texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (reached.tapeB (Bc-1)):=
      congrArg (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr) startHeld

end TwoTapes.Physical.Preparation
