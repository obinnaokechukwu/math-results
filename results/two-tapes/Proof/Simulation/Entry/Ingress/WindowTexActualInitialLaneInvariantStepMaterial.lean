module
public import WindowTexActualInitialLaneInvariantMaterial
public import WindowTexActualInitialLaneFinalBChartMaterial
public import WindowTexActualInitialLaneFinalSelectedDataMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact logical-lane induction step from one genuine measured
physical output. Current selected incoming/W words are tied to
the original stationary record by actual raw D custody. Existing
earlier and future lanes survive only via their own independent
actual field preservation. The physical next mirror is never
deduced from a logical lane number without its measured chart. -/
theorem texActualInitialLaneInvariantStepMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (A1 Dp Bc B0 : Int) (K N m L : Nat) (q : Fin k→Nat) (lane : Fin k)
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
    (wLeft : ∀ z,Dp+Int.ofNat (4*L+1)≤z → z<Bc-2 → texEpochRecordLeftRead hg (y.tapeB z)=decide (z=Dp+Int.ofNat (4*L+1)))
    (wHigh : ∀ i≤6*m,texEpochLaneGuideRead G hg (y.tapeB (Dp+Int.ofNat (4*L+1)+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (bShort : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (y.tapeB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m))
    (mirror : ∀ z,Dp≤z → z≤Bc-2 → texEpochMirrorHighMarker G hg (y.tapeB z)=(if lane.val+1=k then false else decide (z=Bc-2)))
    (otherA : ∀ l≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) l=texEpochIncomingSlotDatum hp E (x.tapeA z) l)
    (otherB : ∀ l≠lane,∀ z,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z)) l)
    (signBounds : ∀ l : Fin k,Dp+Int.ofNat (4*L+1)≤Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m+1+l.val) ∧
      Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m+1+l.val)<Bc-2)
    (currentSign : ∀ z,Dp+Int.ofNat (4*L+1)≤z → z≤Bc-2 →
      texEpochLaneGuideRead G hg (y.tapeB z) (Fin.last k)=
      (if z=Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m+1+lane.val) then texActualInitialLaneReverseMaterial L (q lane)
       else if z=Bc-2∧lane.val+1=k then false else texEpochLaneGuideRead G hg (x.tapeB z) (Fin.last k)))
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
      decide (Dp+Int.ofNat i=texActualInitialLaneTrailingAtMaterial Dp m L (q lane))) :
    TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q beforeB (lane.val+1) y := by
  let used:=texActualInitialLaneUsedMaterial L (q lane)
  let reverse:=texActualInitialLaneReverseMaterial L (q lane)
  have usedFit : used≤m := fit
  have lower : 2*L≤q lane+m := by
    dsimp [used,texActualInitialLaneUsedMaterial] at usedFit
    split at usedFit <;> omega
  have upper : q lane≤2*L+m := by
    dsimp [used,texActualInitialLaneUsedMaterial] at usedFit
    split at usedFit <;> omega
  obtain ⟨_,_,inGeometry,_,windowGeometry⟩:=texActualInitialSignedStationaryGeometryMaterial Dp (N+2) m L (q lane) used
    (by omega) mp scale lower upper usedFit reverse
  have address (z : Int) (lo : Dp≤z) (hi : z≤Dp+Int.ofNat (4*L)) : ∃ i≤4*L,z=Dp+Int.ofNat i := by
    let i:=(z-Dp).toNat
    have cast : (i:Int)=z-Dp := Int.toNat_of_nonneg (by omega)
    have iCap : i≤4*L := by
      apply Int.ofNat_le.mp
      change z≤Dp+((4*L:Nat):Int) at hi
      rw [cast]
      omega
    exact ⟨i,iCap,by change z=Dp+(i:Int); rw [cast]; omega⟩
  have oldRawAt (z : Int) (lo : Dp≤z) (hi : z≤Dp+Int.ofNat (4*L)) :
      stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z) := by
    obtain ⟨i,h,pose⟩:=address z lo hi
    rw [pose]
    exact old.stationRaw i h
  have inBounds (j i : Nat) (hj : j<N) (hi : i<used) : j*used+i≤N*used := by
    have t:=Nat.mul_le_mul_right used (show j+1≤N by omega)
    rw [Nat.succ_mul] at t
    omega
  refine ⟨entry,headA,headB,aShort,fun _=>aCap,aOrigin,aFirst,aWhole,aSentinel,
    fun i h=>(bRaw i h).trans (old.stationRaw i h),bLeft,fun _=>bHigh,wLeft,wHigh,mirror,bShort,?_,?_,?_,?_,?_⟩
  · intro l later i h
    have ne : l≠lane := by intro eq; have v:=congrArg Fin.val eq; omega
    have bound : i≤4*L := h.trans (max_le (by omega) (qCap l))
    obtain ⟨enter,returned⟩:=old.future l (by omega) i h
    refine ⟨(otherCue l ne i bound).trans enter,?_⟩
    unfold texActualSelectedIncomingReturnedMarkMaterial texActualFirstReturnBDataMaterial texActualFirstReturnBRecordBodyMaterial
    rw [bRaw i bound]
    exact returned
  · intro l earlier j hj i hi
    by_cases eq : l=lane
    · subst l
      rw [currentIncoming j hj i hi]
      by_cases h : i<used
      · have bound : j*used+i≤(N+2-2)*used := by simpa using inBounds j i hj h
        have geo:=inGeometry (j*used+i) bound
        have actualGeo : Dp≤texWindowTemplateBAddress reverse (texActualInitialLaneIncomingStartMaterial Dp N m L (q lane)) (j*used+i) ∧
          texWindowTemplateBAddress reverse (texActualInitialLaneIncomingStartMaterial Dp N m L (q lane)) (j*used+i)≤Dp+Int.ofNat (4*L) := by
          simpa [texActualInitialLaneIncomingStartMaterial,used,reverse] using geo
        rw [ite_eq_left (show i<texActualInitialLaneUsedMaterial L (q lane) from h)]
        rw [oldRawAt _ actualGeo.1 actualGeo.2,ite_eq_left (show i<texActualInitialLaneUsedMaterial L (q lane) from h)]
      · simp only [ite_eq_right (show ¬i<texActualInitialLaneUsedMaterial L (q lane) from h)]
    · have prior : l.val<lane.val := by
        by_contra bad
        exact eq (Fin.ext (by omega))
      rw [otherA l eq]
      exact old.doneIncoming l prior j hj i hi
  · intro l earlier i h
    by_cases eq : l=lane
    · subst l
      rw [currentWindow i h]
      have geo := windowGeometry i h
      have actualGeo : Dp≤texWindowTemplateBAddress reverse (texActualInitialLaneTrailingAtMaterial Dp m L (q lane)) i ∧
          texWindowTemplateBAddress reverse (texActualInitialLaneTrailingAtMaterial Dp m L (q lane)) i≤Dp+Int.ofNat (4*L) := geo
      rw [oldRawAt _ actualGeo.1 actualGeo.2]
    · have prior : l.val<lane.val := by by_contra bad; exact eq (Fin.ext (by omega))
      rw [otherB l eq]
      exact old.doneWindow l prior i h
  · intro l earlier i h
    by_cases eq : l=lane
    · subst l; exact currentCue i h
    · have prior : l.val<lane.val := by by_contra bad; exact eq (Fin.ext (by omega))
      rw [otherCue l eq i h]
      exact old.doneCue l prior i h
  · intro l earlier
    let z:=Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m+1+l.val)
    have geo:=signBounds l
    change texEpochLaneGuideRead G hg (y.tapeB z) (Fin.last k)=_
    rw [currentSign z geo.1 geo.2.le]
    by_cases eq : l=lane
    · subst l
      rw [ite_eq_left rfl]
    · have noSign : z≠Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m+1+lane.val) := by
        intro same
        apply eq
        apply Fin.ext
        dsimp [z] at same
        omega
      have prior : l.val<lane.val := by by_contra bad; exact eq (Fin.ext (by omega))
      rw [ite_eq_right noSign,ite_eq_right (fun h=>(ne_of_lt geo.2) h.1)]
      exact old.doneSign l prior

end TwoTapes.Physical.Preparation
