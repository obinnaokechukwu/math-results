module
public import WindowTexActualSelectedTrailingAndInitialWindowMaterial
public import WindowTexActualSelectedInitialWindowStageMaterial
public import WindowTexActualSelectedIncoming24TableMaterial
public import WindowTexActualEpochMarkStationaryTrailing
public import WindowTexActualEpochFreshSourceOffset
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual trailing writeback flag and complete initial window
stage on the same physical 28-state table. The true current D
and A1, old stationary mark, actual cap and ruler charts are
inputs from the measured independent clear and prior preparation.
The stationary trailing guide is still present after W deposit;
the writeback flag is not conflated with the logical mark. -/
theorem texActualSelectedTrailingAndInitialWindowGuideCustodyOffTrailAndRawControlMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (L m q j : Nat) (mp : 0<m) (entry : c.state=0) (hj : j≤4*L)
    (markChart : ∀ i≤q,texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
      (c.tapeB (c.headB+Int.ofNat i))=decide (i=q))
    (clearChart : ∀ i≤4*L,texEpochLaneGuideRead D hg (c.tapeB (c.headB+Int.ofNat i)) lane.castSucc=false)
    (shortChart : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (c.tapeA (c.headA+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=6*m))
    (originChart : ∀ i≤6*m,texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (rightChart : ∀ i≤4*L,texEpochLaneGuideRead D hg (c.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*L))
    (trailingInside : ∃ i≤4*L,signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion (!reverse)) (3*m)=c.headB+Int.ofNat i)
    (leading : texWindowTemplateBAddress reverse
      (signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion (!reverse)) (3*m)) (6*m)=c.headB+Int.ofNat j)
    (ownsA ownsB writesA writesB : Int → Prop)
    (leaseA : ∀ i≤6*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (qLease : ∀ i≤q,ownsB (c.headB+Int.ofNat i))
    (strokeLease : ∀ i≤3*m,ownsB (signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion (!reverse)) i))
    (sourceLease : ∀ i≤6*m,ownsB (texWindowTemplateBAddress reverse
      (signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion (!reverse)) (3*m)) i))
    (stationaryLease : ∀ i≤4*L+1,ownsB (c.headB+Int.ofNat i))
    (trailingWrite : writesB (signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion (!reverse)) (3*m)))
    (windowLease : ∀ i≤6*m,ownsB (c.headB+Int.ofNat (4*L+1)+Int.ofNat i) ∧
      writesB (c.headB+Int.ofNat (4*L+1)+Int.ofNat i)) :
    let T:=texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse
    let seed:=phaseSpliceOldCfg 12 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 12 c))
    let paid:=(q+1)+6*m+1+(4*(6*m+1)+(4*L-j+2))
    let R:=run T seed
    let y:=R paid
    let trailing:=signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion (!reverse)) (3*m)
    let W:=c.headB+Int.ofNat (4*L+1)
    TexEpochMeasuredBankCut T seed paid 27 ownsA ownsB ∧ y.headA=c.headA ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀ i≤4*L,texEpochLaneGuideRead D hg (y.tapeB (c.headB+Int.ofNat i)) lane.castSucc=
      decide (c.headB+Int.ofNat i=trailing)) ∧
    (∀ i≤6*m,texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (W+Int.ofNat i))) lane=
      texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (texWindowTemplateBAddress reverse trailing i))) lane) ∧
    (∀ j≠lane,∀ z,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) j) ∧
    (∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (c.headB+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i))) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ j : Fin (k+1),j≠lane.castSucc → texEpochLaneGuideRead D hg (y.tapeB z) j=
        texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,z≠trailing → (∀ i≤6*m,z≠W+Int.ofNat i) → y.tapeB z=c.tapeB z) ∧
    (∀ z,z≠trailing → texEpochLaneGuideRead D hg (y.tapeB z) lane.castSucc=texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) := by
  intro T seed paid R y trailing W
  let seek:=texEpochActualBRightSeekTable (a:=TexActualSuccessShiftA p a)
    (texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane)
  let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let strokes:=texEpochFixedSignedPairs (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    lo hi (texWindowTemplateBMotion (!reverse)) 2
  let mark:=texEpochMarkStationaryTrailingTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) D hg lane
  let stage:=texActualSelectedInitialWindowStageTableMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse
  let firstPaid:=q+1
  let v:=run seek c firstPaid
  have park : ownsA c.headA := by simpa using (leaseA 0 (by omega)).1
  have first:=texActualSelectedIncomingReturnedSeekMaterial hp hd hh hr hg E lane c q entry markChart ownsA ownsB park qLease
  have cut1 : TexEpochMeasuredBankCut seek c firstPaid 1 ownsA ownsB :=
    ⟨first.1,congrArg Configuration.state first.2.1,first.2.2⟩
  let sIn:=phaseSpliceView (0:Fin 2) v
  have sPose : sIn=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat q⟩ := by
    unfold sIn v firstPaid
    rw [first.2.1]
    rfl
  have sChart (i : Nat) (h : i<m) : let w:=sIn.tapeA (sIn.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m) := by rw [sPose]; exact shortChart i h
  have sA (i : Nat) (h : i<m) : ownsA (sIn.headA+Int.ofNat i) := by
    rw [sPose]
    exact (leaseA i (by omega)).1
  have sB (i : Nat) (h : i≤3*m) : ownsB (signedRulerAddress sIn.headB (texWindowTemplateBMotion (!reverse)) i) := by
    rw [sPose]; exact strokeLease i h
  let sSeed:=texFixedForwardPairSeed 2 sIn
  have sMeasured:=texEpochFixedSignedPairsMeasured 2 m lo hi (texWindowTemplateBMotion (!reverse)) sIn mp rfl
    sChart ownsA ownsB sA sB
  have sEq : sSeed=phaseSpliceView (0:Fin 12) v := rfl
  have strokeBill : 3*(m+m)=6*m := by omega
  rw [strokeBill] at sMeasured
  have cut2 : TexEpochMeasuredBankCut strokes (phaseSpliceView (0:Fin 12) v) (6*m) 11 ownsA ownsB := by
    rw [←sEq]
    exact ⟨sMeasured.1,congrArg Configuration.state sMeasured.2.1,sMeasured.2.2⟩
  let A:=phaseSpliceTable seek strokes (1:Fin 2) (0:Fin 12)
  let aSeed:=phaseSpliceOldCfg 12 c
  let aPaid:=firstPaid+6*m
  let aOut:=run A aSeed aPaid
  obtain ⟨cutA,endA⟩:=texEpochMeasuredBankAppend seek strokes c firstPaid (6*m) (1:Fin 2) 0 11
    ownsA ownsB cut1 cut2 (by omega)
  have aPose : aOut=⟨13,c.tapeA,c.tapeB,c.headA,trailing⟩ := by
    change run A aSeed aPaid=_
    rw [endA,←sEq,sMeasured.2.1]
    change (⟨13,sIn.tapeA,sIn.tapeB,sIn.headA,signedRulerAddress sIn.headB (texWindowTemplateBMotion (!reverse)) (3*m)⟩ :
      Configuration 14 _ _)=_
    rw [sPose]
  let mIn:=phaseSpliceView (0:Fin 2) aOut
  have mAt : mIn.headB=trailing := congrArg Configuration.headB aPose
  have mClear (i : Nat) (h : i≤4*L) : texEpochLaneGuideRead D hg (mIn.tapeB (c.headB+Int.ofNat i)) lane.castSucc=false := by
    change texEpochLaneGuideRead D hg (aOut.tapeB (c.headB+Int.ofNat i)) lane.castSucc=false
    rw [aPose]; exact clearChart i h
  have mReadA : ownsA mIn.headA := by change ownsA aOut.headA; rw [aPose]; exact park
  let mOut:=run mark mIn 1
  let mWrite : Int→Prop:=fun z=>writesB z ∧ z=trailing
  obtain ⟨mHit,mA,mB,mTape,mVisits,mFlag,_exists,mHeld,mOutside⟩:=
    texEpochActuallyMarksStationaryTrailing D hg lane mIn rfl c.headB trailing L mAt trailingInside mClear
      ownsA ownsB mWrite mReadA (strokeLease _ (Nat.le_refl _)) ⟨trailingWrite,rfl⟩
  have mEarly (t : Nat) (ht : t<1) : (run mark mIn t).state≠1 := by
    have z : t=0 := by omega
    subst t
    change (0:Fin 2)≠1
    decide
  have cut3 : TexEpochMeasuredBankCut mark mIn 1 1 ownsA ownsB :=
    ⟨mEarly,mHit,mVisits⟩
  let B:=phaseSpliceTable A mark (13:Fin 14) (0:Fin 2)
  let bSeed:=phaseSpliceOldCfg 2 aSeed
  let bPaid:=aPaid+1
  let bOut:=run B bSeed bPaid
  obtain ⟨cutB,endB⟩:=texEpochMeasuredBankAppend A mark aSeed aPaid 1 (13:Fin 14) 0 1
    ownsA ownsB cutA cut3 (by decide)
  have bPose : bOut=⟨15,c.tapeA,mOut.tapeB,c.headA,trailing⟩ := by
    change run B bSeed bPaid=_
    rw [endB]
    change (⟨phaseSpliceNewMode 14 mOut.state,mOut.tapeA,mOut.tapeB,mOut.headA,mOut.headB⟩ : Configuration 16 _ _)=_
    rw [mHit,mTape,mA,mB]
    change (⟨15,aOut.tapeA,mOut.tapeB,aOut.headA,trailing⟩ : Configuration 16 _ _)=_
    rw [aPose]
  let wIn:=phaseSpliceView (0:Fin 2) bOut
  have wLeading : texWindowTemplateBAddress reverse wIn.headB (6*m)=c.headB+Int.ofNat j := by
    change texWindowTemplateBAddress reverse bOut.headB _=_
    rw [bPose]; exact leading
  have wCap (i : Nat) (h : i≤6*m) : texEpochSlotOneWindowCap (wIn.tapeA (wIn.headA+Int.ofNat i))=decide (i=6*m) := by
    change texEpochSlotOneWindowCap (bOut.tapeA (bOut.headA+Int.ofNat i))=_
    rw [bPose]; exact cap i h
  have wOrigin (i : Nat) (h : i≤6*m) : texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp (wIn.tapeA (wIn.headA+Int.ofNat i))=decide (i=0) := by
    change texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp (bOut.tapeA (bOut.headA+Int.ofNat i))=_
    rw [bPose]; exact originChart i h
  have wRight (i : Nat) (h : i≤4*L) : texEpochLaneGuideRead D hg (wIn.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*L) := by
    change texEpochLaneGuideRead D hg (bOut.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=_
    rw [bPose]
    have ne : Fin.last k≠lane.castSucc := by
      intro eq
      have e:=congrArg Fin.val eq
      have bound:=lane.isLt
      change k=lane.val at e
      omega
    have h1:=(mHeld (c.headB+Int.ofNat i)).2.2 (Fin.last k) ne
    change _=texEpochLaneGuideRead D hg (aOut.tapeB (c.headB+Int.ofNat i)) (Fin.last k) at h1
    rw [aPose] at h1
    exact h1.trans (rightChart i h)
  have wA (i : Nat) (h : i≤6*m) : ownsA (wIn.headA+Int.ofNat i) ∧ writesA (wIn.headA+Int.ofNat i) := by
    change ownsA (bOut.headA+Int.ofNat i) ∧ writesA (bOut.headA+Int.ofNat i)
    rw [bPose]; exact leaseA i h
  have wB (i : Nat) (h : i≤6*m) : ownsB (texWindowTemplateBAddress reverse wIn.headB i) := by
    change ownsB (texWindowTemplateBAddress reverse bOut.headB i)
    rw [bPose]; exact sourceLease i h
  let wSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 wIn)))
  let wPaid:=4*(6*m+1)+(4*L-j+2)
  let wOut:=run stage wSeed wPaid
  obtain ⟨wCut,wHead,wTail,wInk,wOther,wPayload,wRaw,wOutside,wProtected⟩:=
    texActualSelectedInitialWindowStageMeasuredMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse wIn c.headB L m j rfl hj
      wLeading wCap wOrigin wRight ownsA ownsB writesA writesB wA wB stationaryLease windowLease
  have wEq : wSeed=phaseSpliceView (0:Fin 12) bOut := rfl
  have cut4 : TexEpochMeasuredBankCut stage (phaseSpliceView (0:Fin 12) bOut) wPaid 11 ownsA ownsB := by
    rw [←wEq]; exact wCut
  obtain ⟨whole,finish⟩:=texEpochMeasuredBankAppend B stage bSeed bPaid wPaid (15:Fin 16) 0 11
    ownsA ownsB cutB cut4 (by dsimp [wPaid]; omega)
  have bill : paid=bPaid+wPaid := rfl
  have final : y=phaseSpliceNewCfg 16 wOut := by
    change run (phaseSpliceTable B stage (15:Fin 16) (0:Fin 12)) (phaseSpliceOldCfg 12 bSeed) paid=_
    rw [bill,finish,←wEq]
  refine ⟨whole,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [final]
    change wOut.headA=_
    rw [wHead]
    change bOut.headA=c.headA
    rw [bPose]
  · rw [final]
    exact wTail
  · intro i h
    rw [final]
    have away (j : Nat) (hj : j≤6*m) : c.headB+Int.ofNat i≠W+Int.ofNat j := by dsimp [W]; omega
    have h1 : wOut.tapeB (c.headB+Int.ofNat i)=bOut.tapeB (c.headB+Int.ofNat i) := wOutside _ away
    rw [bPose] at h1
    change texEpochLaneGuideRead D hg (wOut.tapeB (c.headB+Int.ofNat i)) lane.castSucc=_
    rw [h1]
    exact mFlag i h
  · intro i h
    rw [final]
    have h1 : texSharedWindowLaneWord hp hd hh hr E
       (stationarySlotOld (texEpochRecordGuidePos hg) (wOut.tapeB (W+Int.ofNat i))) lane=
      texSharedWindowLaneWord hp hd hh hr E
       (stationarySlotOld (texEpochRecordGuidePos hg) (bOut.tapeB (texWindowTemplateBAddress reverse bOut.headB i))) lane :=
      wInk i h
    rw [bPose] at h1
    change texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (wOut.tapeB (W+Int.ofNat i))) lane=_
    rw [h1]
    have h2 : stationarySlotOld (texEpochRecordGuidePos hg) (mOut.tapeB (texWindowTemplateBAddress reverse trailing i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (aOut.tapeB (texWindowTemplateBAddress reverse trailing i)) :=
      (mHeld (texWindowTemplateBAddress reverse trailing i)).1
    rw [aPose] at h2
    rw [h2]
  · intro j ne z
    rw [final]
    have h1 : texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (wOut.tapeB z)) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (bOut.tapeB z)) j := wOther j ne z
    rw [bPose] at h1
    change texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (wOut.tapeB z)) j=_
    rw [h1]
    have h2 : stationarySlotOld (texEpochRecordGuidePos hg) (mOut.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (aOut.tapeB z) := (mHeld z).1
    rw [aPose] at h2
    rw [h2]
  · intro i h
    rw [final]
    have away (j : Nat) (hj : j≤6*m) : c.headB+Int.ofNat i≠W+Int.ofNat j := by dsimp [W]; omega
    have h1 : wOut.tapeB (c.headB+Int.ofNat i)=bOut.tapeB (c.headB+Int.ofNat i) := wOutside _ away
    rw [bPose] at h1
    change stationarySlotOld (texEpochRecordGuidePos hg) (wOut.tapeB (c.headB+Int.ofNat i))=_
    rw [h1]
    have h2 : stationarySlotOld (texEpochRecordGuidePos hg) (mOut.tapeB (c.headB+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (aOut.tapeB (c.headB+Int.ofNat i)) := (mHeld _).1
    rw [aPose] at h2
    exact h2
  · intro z
    rw [final]
    have h:=wProtected z
    change _=texEpochIncomingSlotProtected hp (bOut.tapeA z) at h
    rw [bPose] at h
    exact h

  · intro z
    rw [final]
    have payload : stationarySlotPayload (texEpochRecordGuidePos hg) (wOut.tapeB z)=
        stationarySlotPayload (texEpochRecordGuidePos hg) (bOut.tapeB z) := wPayload z
    rw [bPose] at payload
    have beforeLeft := (mHeld z).2.1
    change texEpochRecordLeftRead hg (mOut.tapeB z)=texEpochRecordLeftRead hg (aOut.tapeB z) at beforeLeft
    rw [aPose] at beforeLeft
    have leftHeld : texEpochRecordLeftRead hg (wOut.tapeB z)=texEpochRecordLeftRead hg (mOut.tapeB z) := by
      unfold texEpochRecordLeftRead
      rw [payload]
    refine ⟨leftHeld.trans beforeLeft,?_⟩
    intro j ne
    have beforeGuide := (mHeld z).2.2 j ne
    change texEpochLaneGuideRead D hg (mOut.tapeB z) j=texEpochLaneGuideRead D hg (aOut.tapeB z) j at beforeGuide
    rw [aPose] at beforeGuide
    have guideHeld : texEpochLaneGuideRead D hg (wOut.tapeB z) j=texEpochLaneGuideRead D hg (mOut.tapeB z) j := by
      unfold texEpochLaneGuideRead texEpochRecordGuideRead
      rw [payload]
    exact guideHeld.trans beforeGuide
  · intro z noTrail noWindow
    rw [final]
    have wholeCell : wOut.tapeB z=bOut.tapeB z := wOutside z noWindow
    rw [bPose] at wholeCell
    have oldCell : mOut.tapeB z=aOut.tapeB z := mOutside z (fun h=>noTrail h.2)
    rw [aPose] at oldCell
    exact wholeCell.trans oldCell
  · intro z noTrail
    rw [final]
    have payload : stationarySlotPayload (texEpochRecordGuidePos hg) (wOut.tapeB z)=
        stationarySlotPayload (texEpochRecordGuidePos hg) (bOut.tapeB z) := wPayload z
    rw [bPose] at payload
    change texEpochLaneGuideRead D hg (wOut.tapeB z) lane.castSucc=_
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [payload]
    have oldCell : mOut.tapeB z=aOut.tapeB z := mOutside z (fun h=>noTrail h.2)
    rw [aPose] at oldCell
    rw [oldCell]
  · intro z
    rw [final]
    have h1 : texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (wOut.tapeB z))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (bOut.tapeB z)) := wRaw z
    rw [bPose] at h1
    change texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (wOut.tapeB z))=_
    rw [h1]
    have h2 : stationarySlotOld (texEpochRecordGuidePos hg) (mOut.tapeB z)=
        stationarySlotOld (texEpochRecordGuidePos hg) (aOut.tapeB z) := (mHeld z).1
    rw [aPose] at h2
    rw [h2]

end TwoTapes.Physical.Preparation
