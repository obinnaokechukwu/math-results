module
public import WindowTexActualInitialLaneFrontReceiptMaterial
public import WindowTexActualInitialLaneMiddleReceiptMaterial
public import WindowTexActualInitialLaneTailReceiptMaterial
public import WindowTexActualInitialLaneFinalBChartMaterial
public import WindowTexActualInitialLaneOutsideSelectedGuideCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Given the actual consecutive named front and middle traces (linked by the very
same reached broadcast configuration), construct the actual measured tail. The
only subsequent clocks are genuine existential clear/trailing coordinates. -/
theorem texActualInitialLaneNamedFinalBChartsMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (negative lastLane : Bool)
    (F0 : TexActualInitialLaneFrontTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (F : TexActualInitialLaneMiddleTraceMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (Q : TexActualInitialLaneTailTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (same : F.seed=F0.broadcasted) (tailSame : Q.seed=phaseSpliceView (0:Fin 2) F.advanced)
    (A1 Dp Bc B0 mirror sign start trailing W : Int) (K N m L q used j j2 : Nat)
    (ownsA ownsB : Int→Prop)
    (front : TexActualInitialLaneFrontReceiptMaterial h0 hN hw ha hA hp hb hB hd hh hr hg E lane F0
      A1 Dp Bc B0 K N m L q used ownsA ownsB)
    (middle : TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane F F0.seed.tapeB A1 Dp mirror sign K m L ownsA ownsB)
    (tail : TexActualInitialLaneTailReceiptMaterial hp hd hh hr G hg E lane filler negative Q
      A1 Dp start trailing W K N m L used j j2 ownsA ownsB)
    (Lp : 0<L) (adjacent : W=Dp+Int.ofNat (4*L+1)) (stationGap : Dp+Int.ofNat (4*L)<B0)
    (gap : W+Int.ofNat (6*m)<B0) (signLo : W+Int.ofNat (6*m)<sign) (signHi : sign<mirror)
    (trailCap : trailing≤Dp+Int.ofNat (4*L))
    (oldUnique : ∀ z,Dp≤z → z≤mirror → texEpochMirrorHighMarker G hg (F0.seed.tapeB z)=decide (z=mirror))
    (oldDLeft : ∀ i≤4*L,texEpochRecordLeftRead hg (F0.seed.tapeB (Dp+Int.ofNat i))=decide (i=0))
    (oldWLeft : ∀ z,W≤z → z<mirror → texEpochRecordLeftRead hg (F0.seed.tapeB z)=decide (z=W))
    (oldWHigh : ∀ i≤6*m,texEpochLaneGuideRead G hg (F0.seed.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (oldClean : ∀ l : Fin k,∀ z,W+Int.ofNat (6*m)<z → z≤mirror →
      texEpochLaneGuideRead G hg (F0.seed.tapeB z) l.castSucc=false) :
    (∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (Q.returned.tapeB (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (F0.seed.tapeB (Dp+Int.ofNat i))) ∧
    (∀ i≤4*L,texEpochRecordLeftRead hg (Q.returned.tapeB (Dp+Int.ofNat i))=decide (i=0)) ∧
    (∀ i≤4*L,texEpochLaneGuideRead G hg (Q.returned.tapeB (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L)) ∧
    (∀ j : Fin k,j≠lane → ∀ i≤4*L,texEpochLaneGuideRead G hg (Q.returned.tapeB (Dp+Int.ofNat i)) j.castSucc=
      texEpochLaneGuideRead G hg (F0.seed.tapeB (Dp+Int.ofNat i)) j.castSucc) ∧
    (∀ z,W≤z → z<mirror → texEpochRecordLeftRead hg (Q.returned.tapeB z)=decide (z=W)) ∧
    (∀ i≤6*m,texEpochLaneGuideRead G hg (Q.returned.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) ∧
    (∀ z,W≤z → z≤mirror → texEpochLaneGuideRead G hg (Q.returned.tapeB z) (Fin.last k)=
      (if z=sign then negative else if z=mirror∧lastLane=true then false else texEpochLaneGuideRead G hg (F0.seed.tapeB z) (Fin.last k))) ∧
    (∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (Q.returned.tapeB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m)) ∧
    (∀ z,Dp≤z → z≤mirror → texEpochMirrorHighMarker G hg (Q.returned.tapeB z)=(if lastLane then false else decide (z=mirror))) ∧
    (∀ l : Fin k,∀ z,W+Int.ofNat (6*m)<z → z≤mirror →
      texEpochLaneGuideRead G hg (Q.returned.tapeB z) l.castSucc=false) := by
  have seedB : Q.seed.tapeB=F.advanced.tapeB := by rw [tailSame]; rfl
  have cleanEq : F.seed.tapeB=F0.reflected.tapeB := by rw [same]; exact front.bEcho
  have finalEcho : Q.returned.tapeB=Q.staged.tapeB := congrArg Configuration.tapeB tail.backPose
  have reflectShort (i : Nat) (h : i<m) :
      let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (F0.reflected.tapeB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m) := by
    rw [←front.bEcho]
    exact front.rBShort i h
  have reflectStation (i : Nat) (h : i≤4*L) : F0.reflected.tapeB (Dp+Int.ofNat i)=F0.seed.tapeB (Dp+Int.ofNat i) := by
    apply front.rBExterior
    intro j hj
    exact ne_of_lt (((Int.add_le_add_left (Int.ofNat_le.mpr h) Dp).trans_lt stationGap).trans_le
      (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le j))))
  have cleanExt (z : Int) (h : z≠mirror) : F.cleaned.tapeB z=F0.reflected.tapeB z :=
    (middle.cleanExterior z h).trans (congrFun cleanEq z)
  have cleanRaw (z : Int) : stationarySlotOld (texEpochRecordGuidePos hg) (F.cleaned.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (F0.reflected.tapeB z) := by
    rw [←cleanEq]; exact middle.cleanRaw z
  have cleanEcho (h : lastLane=false) : F.cleaned.tapeB=F0.reflected.tapeB := (middle.cleanEcho h).trans cleanEq
  have clearHeld (z : Int) : stationarySlotOld (texEpochRecordGuidePos hg) (Q.cleared.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (F.advanced.tapeB z) ∧
      texEpochRecordLeftRead hg (Q.cleared.tapeB z)=texEpochRecordLeftRead hg (F.advanced.tapeB z) ∧
      ∀ l : Fin (k+1),l≠lane.castSucc → texEpochLaneGuideRead G hg (Q.cleared.tapeB z) l=
        texEpochLaneGuideRead G hg (F.advanced.tapeB z) l := by
    rw [←seedB]; exact tail.clearHeld z
  have clearExterior (z : Int) (h : ∀ i≤4*L,z≠Dp+Int.ofNat i) : Q.cleared.tapeB z=F.advanced.tapeB z := by
    rw [←seedB]; exact tail.clearExterior z h
  have trailRaw (i : Nat) (h : i≤4*L) : stationarySlotOld (texEpochRecordGuidePos hg) (Q.staged.tapeB (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (Q.cleared.tapeB (Dp+Int.ofNat i)) := by
    rw [←tail.clearB]; exact tail.stageRaw i h
  obtain ⟨bRaw,bLeft,bHigh,bFuture,bWLeft,bWHigh,bSign,bShort,bMirror⟩:=
    texActualInitialLaneFinalBChartMaterial G hg lane hb hp hB hd hr F0.seed.tapeB F0.reflected.tapeB F.cleaned.tapeB
      F.signed.tapeB F.advanced.tapeB Q.cleared.tapeB Q.staged.tapeB Q.returned.tapeB
      Dp W B0 mirror sign trailing L m Lp negative lastLane adjacent gap signLo signHi trailCap oldUnique oldDLeft oldWLeft oldWHigh
      reflectShort reflectStation front.rGuide cleanExt cleanRaw middle.cleanClear cleanEcho middle.signRaw middle.signLeft middle.signOther
      middle.signRead middle.signExterior middle.highChart middle.highHeld middle.highExterior clearHeld clearExterior trailRaw tail.stageGuides tail.stageExterior finalEcho
  have stationBefore : Dp+Int.ofNat (4*L)<W := by
    rw [adjacent]
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr (Nat.lt_succ_self _)) Dp
  have outside:=texActualInitialLaneOutsideSelectedGuideCustodyMaterial G hg F0.seed.tapeB F0.reflected.tapeB F.cleaned.tapeB
    F.signed.tapeB F.advanced.tapeB Q.cleared.tapeB Q.staged.tapeB Q.returned.tapeB Dp W mirror trailing L m lastLane
    stationBefore trailCap oldClean front.rGuide cleanExt (fun h=>(middle.cleanClear h).2) cleanEcho middle.signOther
    middle.highExterior clearExterior tail.stageExterior finalEcho
  exact ⟨bRaw,bLeft,bHigh,bFuture,bWLeft,bWHigh,bSign,bShort,bMirror,outside⟩

end TwoTapes.Physical.Preparation
