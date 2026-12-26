module
public import WindowTexWindowTemplateAdvance
public import WindowTexActualSelectedInitialSlotStageRewindMaterial
public import WindowTexActualEpochStationaryRightSeekMaterial
public import WindowTexActualEpochInitialWindowDepositSigned
public import WindowTexActualDetectorSelectedSignedCapture
public import WindowTexOriginalWindowCopybackActualLaneFields
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fixed selected initial W stage: capture the actual signed
stationary interval, rewind A1, seek true stationary high and
cross to W, deposit complete selected tuple, rewind A1 again.
All phase boundaries are physical producing rows. -/
def texActualSelectedInitialWindowStageTableMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (reverse : Bool) :
    Table 12 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let capture:=texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg reverse (texEpochSlotOneWindowCap (p:=p) (a:=a))
  let origin:=fun w=>texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp w
  let rewind:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) origin .left .stay false
  let seek:=texEpochActualStationaryToWindowLowTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) D hg
  let deposit:=texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg false
  let A:=phaseSpliceTable capture rewind (1:Fin 2) (0:Fin 2)
  let B:=phaseSpliceTable A seek (3:Fin 4) (0:Fin 4)
  let C:=phaseSpliceTable B deposit (7:Fin 8) (0:Fin 2)
  phaseSpliceTable C rewind (9:Fin 10) (0:Fin 2)

/-- Actual selected initial W2 in one fixed local physical table,
starting at the true stationary trailing mark and actual A1 cap.
The real old source data and logical mark are copied in signed
order, then physically deposited at increasing local W addresses.
Other lanes and raw controls survive; A1 is actually reached
again. The exact cost includes both inclusive A rewinds, not a
claimed free positioning. -/
theorem texActualSelectedInitialWindowStageMeasuredMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (S : Int) (L m j : Nat) (entry : c.state=0) (hj : j≤4*L)
    (leading : texWindowTemplateBAddress reverse c.headB (6*m)=S+Int.ofNat j)
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=6*m))
    (originChart : ∀ i≤6*m,texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (rightChart : ∀ i≤4*L,texEpochLaneGuideRead D hg (c.tapeB (S+Int.ofNat i)) (Fin.last k)=decide (i=4*L))
    (ownsA ownsB writesA writesB : Int → Prop)
    (leaseA : ∀ i≤6*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseSource : ∀ i≤6*m,ownsB (texWindowTemplateBAddress reverse c.headB i))
    (leaseStationary : ∀ i≤4*L+1,ownsB (S+Int.ofNat i))
    (leaseWindow : ∀ i≤6*m,ownsB (S+Int.ofNat (4*L+1)+Int.ofNat i) ∧ writesB (S+Int.ofNat (4*L+1)+Int.ofNat i)) :
    let T:=texActualSelectedInitialWindowStageTableMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)))
    let paid:=4*(6*m+1)+(4*L-j+2)
    let R:=run T seed
    let y:=R paid
    let W:=S+Int.ofNat (4*L+1)
    TexEpochMeasuredBankCut T seed paid 11 ownsA ownsB ∧
    y.headA=c.headA ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀ i≤6*m,texSharedWindowLaneWord hp hd hh hr E
       (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (W+Int.ofNat i))) lane=
      texSharedWindowLaneWord hp hd hh hr E
       (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (texWindowTemplateBAddress reverse c.headB i))) lane) ∧
    (∀ j≠lane,∀ z,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) j) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ z,(∀ i≤6*m,z≠W+Int.ofNat i) → y.tapeB z=c.tapeB z) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) := by
  intro T seed paid R y W
  let capT:=texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg reverse (texEpochSlotOneWindowCap (p:=p) (a:=a))
  let origin:=fun w=>texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp w
  let rew:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) origin .left .stay false
  let seek:=texEpochActualStationaryToWindowLowTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) D hg
  let dep:=texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg false
  let n:=6*m+1
  let route:=4*L-j+2
  let v:=run capT c n
  obtain ⟨early,hit,vA,vB,vTape,captured,visit,vProtected,_,_⟩:=
    texActualDetectorSelectedSignedCapture hp hd hh hr E lane hg reverse (texEpochSlotOneWindowCap (p:=p) (a:=a)) c (6*m) entry cap ownsA ownsB writesA leaseA leaseSource
  have vOrigin (i : Nat) (hi : i≤6*m) : origin (v.tapeA (c.headA+Int.ofNat i))=decide (i=0) :=
    (texActualSelectedInitialSlotOriginFactorsMaterial h0 hN hw ha hA hp _ _ (vProtected n _)).trans (originChart i hi)
  have vCap (i : Nat) (hi : i≤6*m) : texEpochSlotOneWindowCap (v.tapeA (c.headA+Int.ofNat i))=decide (i=6*m) :=
    (texEpochIncomingWindowCapFactors hp _ _ (vProtected n _)).trans (cap i hi)
  have cut1 : TexEpochMeasuredBankCut capT c n 1 ownsA ownsB :=
    ⟨fun t ht bad=>by rw [early t ht] at bad; exact (by decide : (0:Fin 2)≠1) bad,hit,visit⟩
  let r1:=phaseSpliceView (0:Fin 2) v
  have parked : ownsB v.headB := by rw [vB]; exact leaseSource _ (Nat.le_refl _)
  have r1measured:=texActualSelectedInitialSlotStageRewindMaterial h0 hN hw ha hA hp r1 c.headA (6*m) rfl vA
    vOrigin ownsA ownsB (fun i h=>(leaseA i h).1) parked
  have cut2 : TexEpochMeasuredBankCut rew r1 n 1 ownsA ownsB :=
    ⟨r1measured.1,congrArg Configuration.state r1measured.2.1,r1measured.2.2⟩
  let A:=phaseSpliceTable capT rew (1:Fin 2) (0:Fin 2)
  let aSeed:=phaseSpliceOldCfg 2 c
  let aPaid:=n+n
  let aOut:=run A aSeed aPaid
  obtain ⟨cutA,endA⟩:=texEpochMeasuredBankAppend capT rew c n n (1:Fin 2) 0 1
    ownsA ownsB cut1 cut2 (by dsimp [n]; omega)
  have aPose : aOut=⟨3,v.tapeA,c.tapeB,c.headA,S+Int.ofNat j⟩ := by
    change run A aSeed aPaid=_
    rw [endA,r1measured.2.1]
    change (⟨3,v.tapeA,v.tapeB,c.headA,v.headB⟩ : Configuration 4 _ _)=_
    have vAt : v.headB=texWindowTemplateBAddress reverse c.headB (6*m) := vB
    rw [vTape,vAt,leading]
  let bLow:=phaseSpliceView (0:Fin 2) aOut
  have bChart (i : Nat) (hi : i≤4*L) : texEpochLaneGuideRead D hg (bLow.tapeB (S+Int.ofNat i)) (Fin.last k)=decide (i=4*L) := by
    change texEpochLaneGuideRead D hg (aOut.tapeB (S+Int.ofNat i)) (Fin.last k)=_
    rw [aPose]
    exact rightChart i hi
  have bPark : ownsA bLow.headA := by
    change ownsA aOut.headA
    rw [aPose]
    simpa using (leaseA 0 (by omega)).1
  have bAt : bLow.headB=S+Int.ofNat j := congrArg Configuration.headB aPose
  have bMeasured:=texEpochActualStationaryToWindowLow D hg bLow S L j rfl hj bAt bChart ownsA ownsB bPark leaseStationary
  have bSeedEq : phaseSpliceOldCfg 2 bLow=phaseSpliceView (0:Fin 4) aOut := rfl
  have cut3 : TexEpochMeasuredBankCut seek (phaseSpliceView (0:Fin 4) aOut) route 3 ownsA ownsB := by
    rw [←bSeedEq]
    exact ⟨bMeasured.1,congrArg Configuration.state bMeasured.2.1,bMeasured.2.2⟩
  let B:=phaseSpliceTable A seek (3:Fin 4) (0:Fin 4)
  let bSeed:=phaseSpliceOldCfg 4 aSeed
  let bPaid:=aPaid+route
  let bOut:=run B bSeed bPaid
  obtain ⟨cutB,endB⟩:=texEpochMeasuredBankAppend A seek aSeed aPaid route (3:Fin 4) 0 3
    ownsA ownsB cutA cut3 (by dsimp [route]; omega)
  have bPose : bOut=⟨7,v.tapeA,c.tapeB,c.headA,W⟩ := by
    change run B bSeed bPaid=_
    rw [endB,←bSeedEq,bMeasured.2.1]
    change (⟨7,aOut.tapeA,aOut.tapeB,aOut.headA,W⟩ : Configuration 8 _ _)=_
    rw [aPose]
  let dSeed:=phaseSpliceView (0:Fin 2) bOut
  have dCap (i : Nat) (hi : i≤6*m) : texEpochSlotOneWindowCap (dSeed.tapeA (dSeed.headA+Int.ofNat i))=decide (i=6*m) := by
    change texEpochSlotOneWindowCap (bOut.tapeA (bOut.headA+Int.ofNat i))=_
    rw [bPose]
    exact vCap i hi
  have dA (i : Nat) (hi : i≤6*m) : ownsA (dSeed.headA+Int.ofNat i) := by
    change ownsA (bOut.headA+Int.ofNat i)
    rw [bPose]
    exact (leaseA i hi).1
  let actualWrites:=fun z : Int=>∃ i≤6*m,z=W+Int.ofNat i
  have dB (i : Nat) (hi : i≤6*m) : ownsB (dSeed.headB+Int.ofNat i) ∧ actualWrites (dSeed.headB+Int.ofNat i) := by
    change ownsB (bOut.headB+Int.ofNat i) ∧ actualWrites (bOut.headB+Int.ofNat i)
    rw [bPose]
    exact ⟨(leaseWindow i hi).1,⟨i,hi,rfl⟩⟩
  let dOut:=run dep dSeed n
  obtain ⟨dEarly,dHit,dHead,dTail,dTape,dInk,dVisits,dGuide,dRaw,dOther,dOutside⟩:=
    texEpochActualInitialWindowDepositSigned hp hd hh hr E lane hg false dSeed m rfl dCap ownsA ownsB actualWrites dA dB
  have cut4 : TexEpochMeasuredBankCut dep dSeed n 1 ownsA ownsB :=
    ⟨fun t ht bad=>by rw [dEarly t ht] at bad; exact (by decide : (0:Fin 2)≠1) bad,dHit,dVisits⟩
  let C:=phaseSpliceTable B dep (7:Fin 8) (0:Fin 2)
  let cSeed:=phaseSpliceOldCfg 2 bSeed
  let cPaid:=bPaid+n
  let cOut:=run C cSeed cPaid
  obtain ⟨cutC,endC⟩:=texEpochMeasuredBankAppend B dep bSeed bPaid n (7:Fin 8) 0 1
    ownsA ownsB cutB cut4 (by dsimp [n]; omega)
  have cPose : cOut=⟨9,v.tapeA,dOut.tapeB,c.headA+Int.ofNat (6*m),W+Int.ofNat (6*m)⟩ := by
    change run C cSeed cPaid=_
    rw [endC]
    change (⟨phaseSpliceNewMode 8 dOut.state,dOut.tapeA,dOut.tapeB,dOut.headA,dOut.headB⟩ : Configuration 10 _ _)=_
    rw [dHit,dTape,dHead,dTail]
    simp only [texActualDetectorCaptureAddress]
    change (⟨9,bOut.tapeA,dOut.tapeB,bOut.headA+Int.ofNat (6*m),bOut.headB+Int.ofNat (6*m)⟩ : Configuration 10 _ _)=_
    rw [bPose]
  let r2:=phaseSpliceView (0:Fin 2) cOut
  have r2Chart (i : Nat) (hi : i≤6*m) : origin (r2.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    change origin (cOut.tapeA (c.headA+Int.ofNat i))=_
    rw [cPose]
    exact vOrigin i hi
  have r2High : r2.headA=c.headA+Int.ofNat (6*m) := congrArg Configuration.headA cPose
  have r2Park : ownsB r2.headB := by
    change ownsB cOut.headB
    rw [cPose]
    exact (leaseWindow _ (Nat.le_refl _)).1
  have r2Measured:=texActualSelectedInitialSlotStageRewindMaterial h0 hN hw ha hA hp r2 c.headA (6*m) rfl r2High
    r2Chart ownsA ownsB (fun i h=>(leaseA i h).1) r2Park
  have cut5 : TexEpochMeasuredBankCut rew r2 n 1 ownsA ownsB :=
    ⟨r2Measured.1,congrArg Configuration.state r2Measured.2.1,r2Measured.2.2⟩
  obtain ⟨whole,finish⟩:=texEpochMeasuredBankAppend C rew cSeed cPaid n (9:Fin 10) 0 1
    ownsA ownsB cutC cut5 (by dsimp [n]; omega)
  have bill : paid=cPaid+n := by dsimp [paid,cPaid,bPaid,aPaid,n,route]; omega
  have endPose : y=⟨11,v.tapeA,dOut.tapeB,c.headA,W+Int.ofNat (6*m)⟩ := by
    change run (phaseSpliceTable C rew (9:Fin 10) (0:Fin 2)) (phaseSpliceOldCfg 2 cSeed) paid=_
    rw [bill,finish,r2Measured.2.1]
    change (⟨11,cOut.tapeA,cOut.tapeB,c.headA,cOut.headB⟩ : Configuration 12 _ _)=_
    rw [cPose]
  refine ⟨?_,congrArg Configuration.headA endPose,congrArg Configuration.headB endPose,?_,?_,?_,?_,?_,?_⟩
  · rw [bill]
    exact whole
  · intro i hi
    rw [endPose]
    have h:=dInk i hi
    change texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (dOut.tapeB (bOut.headB+Int.ofNat i))) lane=
      texEpochIncomingSlotDatum hp E (bOut.tapeA (bOut.headA+Int.ofNat i)) lane at h
    rw [bPose] at h
    exact h.trans (captured i hi)
  · intro j ne z
    rw [endPose]
    have h:=dOther j ne n z
    change _=texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (bOut.tapeB z)) j at h
    rw [bPose] at h
    exact h
  · intro z
    rw [endPose]
    have h:=dGuide n z
    change _=stationarySlotPayload (texEpochRecordGuidePos hg) (bOut.tapeB z) at h
    rw [bPose] at h
    exact h
  · intro z
    rw [endPose]
    have h:=dRaw n z
    change _=texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (bOut.tapeB z)) at h
    rw [bPose] at h
    exact h
  · intro z away
    rw [endPose]
    have h:=dOutside n (Nat.le_refl _) z (fun ⟨i,hi,eq⟩=>away i hi eq)
    change dOut.tapeB z=bOut.tapeB z at h
    rw [bPose] at h
    exact h
  · intro z
    rw [endPose]
    exact vProtected n z

end TwoTapes.Physical.Preparation
