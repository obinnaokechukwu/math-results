module
public import WindowTexActualInitialLaneInvariantMaterial
public import WindowTexActualInitialLaneInvariantStepMaterial
public import WindowTexActualInitialLaneConcreteChartScalarsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Companion moving charts on exactly the same reached local configuration.
The navigation reference is the one genuine cue input tape, not a new witness. -/
def TexActualInitialLaneMovingChartsMaterial {p a b k r : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (A1 Dp Bc : Int) (K N m L n : Nat)
    (beforeA : Int→Fin (TexActualSuccessShiftA p a))
    (beforeB : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (x : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) : Prop :=
  (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (beforeA z)) ∧
  (0<n → ∀ j<N,∀ i<m,texActualDetectorFixedShortRead hp ha hA (x.tapeA
    (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))=rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
  (∀ l : Fin k,∀ z,Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z → z≤Bc-2 →
    texEpochLaneGuideRead G hg (x.tapeB z) l.castSucc=false) ∧
  (∀ z,Bc-2<z → x.tapeB z=beforeB z)

theorem texActualInitialLaneMovingChartsInitialMaterial {p a b k r : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (A1 Dp Bc : Int) (K N m L : Nat)
    (x : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (clean : ∀ l : Fin k,∀ z,Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z → z≤Bc-2 →
      texEpochLaneGuideRead G hg (x.tapeB z) l.castSucc=false) :
    TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L 0 x.tapeA x.tapeB x :=
  ⟨fun _=>rfl,fun impossible=>False.elim (Nat.not_lt_zero _ impossible),clean,fun _ _=>rfl⟩

theorem texActualInitialLaneNormalizeMovingStepChartsMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (A1 Bp Dp Bc B0 W0 high0 : Int) (K N m L s u : Nat) (q : Fin k→Nat) (lane : Fin k)
    (kp : 0<k) (up : 0<u) (uScale : u≤2*m) (Kroom : 8≤K) (header : s+1≤L)
    (parentPose : Dp=Bp+Int.ofNat s) (layout : Bc=Dp+Int.ofNat (4*L+1+(k+10+2)*m))
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (wEq : W0=Dp+Int.ofNat (4*L+1)) (highEq : high0=Bc-2)
    (mp : 0<m) (scale : L=(N+2)*m) (qCap : ∀ l,q l≤4*L)
    (fit : texActualInitialLaneUsedMaterial L (q lane)≤m)
    (beforeB : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (x y : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (old : TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB lane.val x)
    (entry : y.state=texActualR6LaneEntryMaterial k) (headA : y.headA=A1) (headB : y.headB=Dp)
    (aShort : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (y.tapeA (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (aCap : ∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (aOrigin : ∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (y.tapeA (A1+Int.ofNat i))=decide (i=0))
    (aFirst : ∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m))
    (aWhole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (y.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m))
    (aSentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2) (y.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0))
    (bRaw : ∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (Dp+Int.ofNat i)))
    (bLeft : ∀ i≤4*L,texEpochRecordLeftRead hg (y.tapeB (Dp+Int.ofNat i))=decide (i=0))
    (bHigh : ∀ i≤4*L,texEpochLaneGuideRead G hg (y.tapeB (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L))
    (otherCue : ∀ l : Fin k,l≠lane → ∀ i≤4*L,texEpochLaneGuideRead G hg (y.tapeB (Dp+Int.ofNat i)) l.castSucc=
      texEpochLaneGuideRead G hg (x.tapeB (Dp+Int.ofNat i)) l.castSucc)
    (wLeft : ∀ z,W0≤z → z<high0 → texEpochRecordLeftRead hg (y.tapeB z)=decide (z=W0))
    (wHigh : ∀ i≤6*m,texEpochLaneGuideRead G hg (y.tapeB (W0+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (bShort : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (y.tapeB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m))
    (mirror : ∀ z,Dp≤z → z≤high0 → texEpochMirrorHighMarker G hg (y.tapeB z)=(if decide (lane.val+1=k) then false else decide (z=high0)))
    (otherA : ∀ l≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) l=texEpochIncomingSlotDatum hp E (x.tapeA z) l)
    (otherB : ∀ l≠lane,∀ z,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z)) l)
    (currentSign : ∀ z,W0≤z → z≤high0 →
      texEpochLaneGuideRead G hg (y.tapeB z) (Fin.last k)=
      (if z=W0+Int.ofNat (8*m+1+lane.val) then decide (q lane<2*L)
       else if z=high0∧decide (lane.val+1=k)=true then false else texEpochLaneGuideRead G hg (x.tapeB z) (Fin.last k)))
    (currentIncoming : ∀ j<N,∀ i<m,texEpochIncomingSlotDatum hp E (y.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i))) lane=
      if i<texActualInitialLaneUsedMaterial L (q lane) then
        ((texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
          (x.tapeB (texWindowTemplateBAddress (texActualInitialLaneReverseMaterial L (q lane))
            (texActualInitialLaneIncomingStartMaterial Dp N m L (q lane)) (j*texActualInitialLaneUsedMaterial L (q lane)+i)))) lane).1,true)
      else (filler,false))
    (currentWindow : ∀ i≤6*m,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (y.tapeB (Dp+Int.ofNat (4*L+1)+Int.ofNat i))) lane=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (x.tapeB (texWindowTemplateBAddress (texActualInitialLaneReverseMaterial L (q lane))
        (texActualInitialLaneTrailingAtMaterial Dp m L (q lane)) i))) lane)
    (currentCue : ∀ i≤4*L,texEpochLaneGuideRead G hg (y.tapeB (Dp+Int.ofNat i)) lane.castSucc=
      decide (Dp+Int.ofNat i=texActualInitialLaneTrailingAtMaterial Dp m L (q lane)))
    (beforeA : Int→Fin (TexActualSuccessShiftA p a))
    (moving : TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L lane.val beforeA beforeB x)
    (nav : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z))
    (later : ∀ j<N,∀ i<m,texActualDetectorFixedShortRead hp ha hA (y.tapeA
      (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))=rulerTwoBits (decide (i=0)) (decide (i+1=m)))
    (inclusive : ∀ l : Fin k,∀ z,Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z → z≤Bc-2 →
      texEpochLaneGuideRead G hg (y.tapeB z) l.castSucc=false)
    (exterior : ∀ z,Bc-2<z→y.tapeB z=x.tapeB z) :
    TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB (lane.val+1) y ∧
    TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp G hg A1 Dp Bc K N m L (lane.val+1) beforeA beforeB y := by
  rw [wEq,highEq] at wLeft currentSign
  rw [wEq] at wHigh
  rw [highEq] at mirror
  have mirror' (z : Int) (lo : Dp≤z) (hi : z≤Bc-2) : texEpochMirrorHighMarker G hg (y.tapeB z)=
      (if lane.val+1=k then false else decide (z=Bc-2)) := by
    have h:=mirror z lo hi
    simpa only [decide_eq_true_eq] using h
  have sign' (z : Int) (lo : Dp+Int.ofNat (4*L+1)≤z) (hi : z≤Bc-2) :
      texEpochLaneGuideRead G hg (y.tapeB z) (Fin.last k)=
      (if z=Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m+1+lane.val) then texActualInitialLaneReverseMaterial L (q lane)
       else if z=Bc-2∧lane.val+1=k then false else texEpochLaneGuideRead G hg (x.tapeB z) (Fin.last k)) := by
    have h:=currentSign z lo hi
    simpa only [decide_eq_true_eq,texActualInitialLaneReverseMaterial] using h
  have signBounds (l : Fin k) : Dp+Int.ofNat (4*L+1)≤Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m+1+l.val) ∧
      Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m+1+l.val)<Bc-2 := by
    have lo : Dp+Int.ofNat (4*L+1)≤Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m+1+l.val) :=
      Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    obtain ⟨_,wp,hp0,_,_,_,signHi,_,_,_⟩:=texActualInitialLaneConcreteChartScalarsMaterial
      Bp Dp Bc B0 k K s u m L l.val N (q lane) kp l.isLt mp up uScale Kroom scale header parentPose layout shortHigh fit
    rw [←wp,hp0]
    exact ⟨by rw [wp]; exact lo,signHi⟩
  refine ⟨?_,?_⟩
  · exact texActualInitialLaneInvariantStepMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q lane
      mp scale qCap fit beforeB x y old entry headA headB aShort aCap aOrigin aFirst aWhole aSentinel bRaw bLeft bHigh otherCue wLeft wHigh
      bShort mirror' otherA otherB signBounds sign' currentIncoming currentWindow currentCue
  · exact ⟨fun z=>(nav z).trans (moving.1 z),fun _=>later,inclusive,
      fun z h=>(exterior z h).trans (moving.2.2.2 z h)⟩

end TwoTapes.Physical.Preparation
