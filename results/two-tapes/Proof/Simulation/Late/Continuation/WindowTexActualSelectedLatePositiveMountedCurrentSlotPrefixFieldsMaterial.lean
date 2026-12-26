module
public import WindowTexActualR6LatePositiveStageChoiceBranchMountMaterial
public import WindowTexActualSelectedLatePositiveFromStageCurrentSlotPrefixBExteriorMaterial
public import WindowTexActualSelectedLateStageChoiceDeepRowsMaterial
public import WindowTexActualSelectedLatePositiveBranchDonorRowsMaterial
public import WindowTexActualSelectedLateDonorDeepFactorMaterial
public import WindowTexActualR6LatePositiveStageChoiceBranchMountedPrefixFieldsMaterial
public import WindowTexActualSelectedLatePositiveFromStageEnlargedCurrentSlotMaterial
public import WindowTexActualR6LatePositiveStageChoiceBranchMountMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
import Lean.Elab.Tactic.Omega


@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual currently attained selected slot, not a fresh full
relative allocation. Actual stage/choice/child branch measurements
and selected literal row fields give genuine permanent A and earlier
parent B custody through the actual mounted preparatory clock. -/
theorem texActualSelectedLatePositiveMountedCurrentSlotPrefixFieldsMaterial {q Q p a b g gamma : Nat}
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
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (entry : c.state=0)
    (Aj Bp Bc ALo B0 : Int) (m s L K u : Nat)
    (mp : 0<m) (sp : 0<s) (up:0<u) (room : 8≤K)
    (atA : c.headA=Aj) (atB : c.headB=ALo)
    (layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(W.blocks+2)*m))
    (arithEnd : ALo+Int.ofNat (u-1)=Bc-2)
    (arithChart : let gr:=texEpochRecordGuidePos hg
      let G:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
      ∀ i<u,G.hi (c.tapeB (ALo+Int.ofNat i))=decide (i+1=u))
    (arithHigh : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bc-2)))))=true)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (shortBChart : ∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (center : Fin W.lanes→Nat) (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (guide : ∀ z,Bp≤z → z≤Bc-1 →
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (c.tapeB z)=
        if z=Bp ∨ z=Bc-1 then 1 else 0)
    (bSpan : Bp≤Bc-2)
    (header : ∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (shortAChart : ∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i+1=m))
    (tileChart : ∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (c.tapeA (Aj+Int.ofNat t))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (t=0))
    (marked : ∀ j i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j))
    (e:Nat) (mScale:m=2^e)
    (corrected : ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bp+Int.ofNat i)));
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
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠zero)
    (covered:let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E
      ∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 2)) x y,
      let cm:=texActualR6CoreModeMaterial q W 2 loc
      let zz:=texActualR6RangeExtraIndexMaterial W 2 loc
      let row:=texActualR6LateRangeTwoDirectMaterial W C rest zz x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (nonreturn:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),lift (texActualR6CoreModeMaterial q W 2 loc)≠returned)
    (returnedCore:returned=lift (texActualR6ReturnedModeMaterial q W)) :
    let _view:=texOriginalDirectActualAFieldOrder
      (h:=TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))) hp
    let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E
    let stageSeed:=phaseSpliceOldCfg (11*W.lanes+1) (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 8 c))
    let R:=run C.stages stageSeed
    let cut:=(u+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin W.lanes=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let total:=(List.ofFn bill).sum
    let out:=R (cut+total)
    let _exit:Fin (texActualR6LateStageCountMaterial W):=phaseSpliceNewMode 15 (Fin.last (11*W.lanes))
    let _pickHigh:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
      (stationarySlotOld (by decide : 0<2) w)))
    let seed:=phaseSpliceView (0:Fin 2) out
    let pTime:=(s+1)+(e+(e+e))+s
    let aTime:=((Bc-1)-seed.headB).toNat+1+1
    let branchPaid:=pTime+aTime+(e+(e+e)+e)+(n+(n+n+(e+e)))
    let stageOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 2 0 (texActualR6LateStageRoomMaterial W)
      (texActualR6LateStageExitMaterial q W) i)
    let initial:=texActualMovingRetagCfgMaterial stageOut stageSeed
    let paid:=cut+total+1+branchPaid
    let obs:=fun w:Fin (TexActualSuccessShiftA p a)=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    (∀ t≤paid,(∀ z,obs ((run S initial t).tapeA z)=obs (initial.tapeA z)) ∧
      ∀ z,z<Bc-1 → (run S initial t).tapeB z=initial.tapeB z) ∧
    (∀ t<paid,(run S initial t).state≠returned) ∧
    (∀ t<paid,(run S initial t).state≠zero) ∧
    (∀ t≤paid,ownsA (run S initial t).headA ∧ ownsB (run S initial t).headB) := by
  intro view C stageSeed R cut n bill total out exit pickHigh seed pTime aTime branchPaid stageOut initial paid obs
  obtain ⟨stageEarly,stageHit,stageVisits,chart,branchEarly,branchHit,branchVisits,_headA,_headB,_opcode,_headers,_cols,_leftNow,_endNow⟩ :=
    texActualSelectedLatePositiveFromStageEnlargedCurrentSlotMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E c entry
      Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right
      guide bSpan header shortAChart tileChart marked e mScale corrected ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease
      pos permitCode grantChild writeRecord parentShelfLease donorCorridor rightLease code childRead childWrite recordB backLease
  have branchB:=
    texActualSelectedLatePositiveFromStageCurrentSlotPrefixBExteriorMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E c entry
      Aj Bp Bc ALo B0 m s L K u mp sp up room atA atB layout arithEnd arithChart arithHigh shortHigh shortBChart center left right
      guide bSpan header shortAChart tileChart marked e mScale corrected ownsA ownsB writeA slot arithLease shortLease homeLease readLease bLease
      pos permitCode grantChild writeRecord parentShelfLease donorCorridor rightLease code childRead childWrite recordB backLease
  have stageRows:=
    (texActualSelectedLateStageChoiceDeepRowsMaterial W ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E).1
  have rawRows:=
    texActualSelectedLatePositiveBranchDonorRowsMaterial W hp hN hw ha hA h0 hc hb hB hd hh hr hg kp E C.positive rfl
  have branchRows (i:Fin 32) (x:Fin (2*TexSelectedAllocatorFullA p a)) (y:Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
      obs (C.positive i x y).writeA=obs x :=
    texActualSelectedLateDonorDeepFactorMaterial ha0 hp hN hw ha hA _ _ (rawRows i x y)
  have away : ∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 2),
      lift (texActualR6CoreModeMaterial q W 2 loc)≠lift (texActualR6ReturnedModeMaterial q W) := by
    rw [←returnedCore]
    exact nonreturn
  have actual:=texActualR6LatePositiveStageChoiceBranchMountedPrefixFieldsMaterial W C pickHigh rfl rest lift S zero nonzero covered stageSeed
    (cut+total) branchPaid e pos stageEarly stageHit ownsA ownsB stageVisits chart branchEarly branchHit branchVisits obs (Bc-1)
    stageRows branchRows branchB away
  have measured:=texActualR6LatePositiveStageChoiceBranchMountMaterial W C pickHigh rfl rest lift S zero nonzero covered stageSeed
    (cut+total) branchPaid e pos stageEarly stageHit ownsA ownsB stageVisits chart branchEarly branchHit branchVisits
  exact ⟨actual.1,(fun t ht=>fun bad=>actual.2 t ht (bad.trans returnedCore)),measured.2.1,measured.2.2.1⟩

end TwoTapes.Physical.Preparation
