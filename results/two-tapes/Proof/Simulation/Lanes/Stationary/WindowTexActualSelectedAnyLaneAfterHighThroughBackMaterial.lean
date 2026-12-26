module
public import WindowTexActualSelectedAnyLaneIncomingClearAtReachedMaterial
public import WindowTexActualSelectedAnyLaneTrailingBackAtReachedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- From the actual attained high/advance endpoint, perform incoming distribution and current cue clear, then actual trailing/window author and read-only return to D. All next charts are proved on the exact attained clear configuration, not supplied as future evidence. -/
theorem texActualSelectedAnyLaneAfterHighThroughBackMaterial {a p b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (filler : Fin g) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (A1 Dp : Int) (K N m L q used : Nat) (kp : 0<K) (mp : 0<m) (Kroom : 8≤K)
    (layout : L=(N+2)*m) (lower : 2*L≤q+m) (upper : q≤2*L+m) (fit : used≤m)
    (atA2 : c.headA=A1+Int.ofNat (K*m)) (atDp : c.headB=Dp)
    (markChart : ∀ i≤q,texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
      (c.tapeB (Dp+Int.ofNat i))=decide (i=q))
    (reflected broadcast : Int→Fin (TexActualSuccessShiftA p a))
    (echo : c.tapeA=broadcast)
    (sentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2)
      (broadcast (c.headA+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0))
    (ink : ∀ j<N,∀ i<m,let w:=broadcast (c.headA+Int.ofNat (j*(K*m)+i))
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane=
        ((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E
          (reflected (c.headA+Int.ofNat (j*(K*m)+i))) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0)
    (whole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected (c.headA+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m))
    (navHeld : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (broadcast z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z))
    (origin : ∀ i≤(N+1)*(K*m),texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp
      (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (rightChart : ∀ i≤4*L,texEpochLaneGuideRead D hg (c.tapeB (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L))
    (leftChart : ∀ i≤4*L,texEpochRecordLeftRead hg (c.tapeB (Dp+Int.ofNat i))=decide (i=0))
    (firstShort : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (c.tapeA (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (firstCap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (wLeft : ∀ i<6*m,texEpochRecordLeftRead hg (c.tapeB (Dp+Int.ofNat (4*L+1+i)))=decide (i=0))
    (ownsA ownsB writesA writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i) ∧ writesA (A1+Int.ofNat i))
    (stationLease : ∀ z,Dp≤z→z≤Dp+Int.ofNat (4*L) → ownsB z∧writesB z)
    (parentB : ∀ z,Dp≤z→z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) → ownsB z∧writesB z) :
    let width:=K*m
    let T:=texActualSelectedIncoming24TableMaterial hN hw ha hA hp hd hh hr E lane hg filler reverse
    let seed:=phaseSpliceOldCfg 5 (phaseSpliceOldCfg 17 c)
    let start:=if N=0∨used=0 then c.headB+Int.ofNat q
      else signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion reverse) (3*m+1)
    let paid:=q+1+(if N=0∨used=0 then 1 else 6*m+2)+(N*(width+3)+1)
    let y:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 23 ownsA ownsB ∧ paid≤(K+12)*L ∧
    y.headA=c.headA+Int.ofNat (N*width) ∧
    y.headB=texWindowTemplateBAddress reverse start (N*used) ∧ y.tapeB=c.tapeB ∧
    (∀ j<N,∀ i<m,texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E
        (y.tapeA (c.headA+Int.ofNat (j*width+i))) lane=
      if i<used then ((texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (texWindowTemplateBAddress reverse start (j*used+i)))) lane).1,true)
      else (filler,false)) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    ∃ j≤4*L,y.headB=Dp+Int.ofNat j ∧
    let clearTable:=texActualSelectedClearStationaryAndReturnA1TableMaterial (b:=TexOriginalSharedFrameB p b) h0 hN hw ha hA hp D hg lane
    let clearSeed:=phaseSpliceView (0:Fin 6) y
    let clearPaid:=(4*L-j+1)+(4*L+1)+((N+1)*width+1)
    let z:=run clearTable clearSeed clearPaid
    TexEpochMeasuredBankCut clearTable clearSeed clearPaid 5 ownsA ownsB ∧ clearPaid≤(K+10)*L ∧
    z.headA=A1 ∧ z.headB=Dp ∧ z.tapeA=y.tapeA ∧
    (∀ i≤4*L,texEpochLaneGuideRead D hg (z.tapeB (Dp+Int.ofNat i)) lane.castSucc=false) ∧
    (∀ t,stationarySlotOld (texEpochRecordGuidePos hg) (z.tapeB t)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB t) ∧
      texEpochRecordLeftRead hg (z.tapeB t)=texEpochRecordLeftRead hg (c.tapeB t) ∧
      ∀ l : Fin (k+1),l≠lane.castSucc → texEpochLaneGuideRead D hg (z.tapeB t) l=texEpochLaneGuideRead D hg (c.tapeB t) l) ∧
    (∀ t,(∀ i≤4*L,t≠Dp+Int.ofNat i) → z.tapeB t=c.tapeB t) ∧
    let q2:=phaseSpliceView (0:Fin 2) z
    let trailing:=signedRulerAddress (q2.headB+Int.ofNat q) (texWindowTemplateBMotion (!reverse)) (3*m)
    let W:=q2.headB+Int.ofNat (4*L+1)
    ∃ j2≤4*L,texWindowTemplateBAddress reverse trailing (6*m)=q2.headB+Int.ofNat j2 ∧
    let stageTable:=texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse
    let stageSeed:=phaseSpliceOldCfg 12 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 12 q2))
    let stagePaid:=(q+1)+6*m+1+(4*(6*m+1)+(4*L-j2+2))
    let stageOut:=run stageTable stageSeed stagePaid
    TexEpochMeasuredBankCut stageTable stageSeed stagePaid 27 ownsA ownsB ∧ stagePaid≤26*L ∧
    stageOut.headA=q2.headA ∧ stageOut.headB=W+Int.ofNat (6*m) ∧
    (∀ i≤4*L,texEpochLaneGuideRead D hg (stageOut.tapeB (q2.headB+Int.ofNat i)) lane.castSucc=
      decide (q2.headB+Int.ofNat i=trailing)) ∧
    (∀ i≤6*m,texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (stageOut.tapeB (W+Int.ofNat i))) lane=
      texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (q2.tapeB (texWindowTemplateBAddress reverse trailing i))) lane) ∧
    (∀ l≠lane,∀ z,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (stageOut.tapeB z)) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (q2.tapeB z)) l) ∧
    (∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (stageOut.tapeB (q2.headB+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (q2.tapeB (q2.headB+Int.ofNat i))) ∧
    (∀ z,texEpochIncomingSlotProtected hp (stageOut.tapeA z)=texEpochIncomingSlotProtected hp (q2.tapeA z)) ∧
    (∀ z,texEpochRecordLeftRead hg (stageOut.tapeB z)=texEpochRecordLeftRead hg (q2.tapeB z) ∧
      ∀ l : Fin (k+1),l≠lane.castSucc → texEpochLaneGuideRead D hg (stageOut.tapeB z) l=
        texEpochLaneGuideRead D hg (q2.tapeB z) l) ∧
    (∀ z,z≠trailing → (∀ i≤6*m,z≠W+Int.ofNat i) → stageOut.tapeB z=q2.tapeB z) ∧
    (∀ l≠lane,∀ z,texEpochIncomingSlotDatum hp E (stageOut.tapeA z) l=texEpochIncomingSlotDatum hp E (q2.tapeA z) l) ∧
    (∀ z,(∀ i≤6*m,z≠q2.headA+Int.ofNat i) → stageOut.tapeA z=q2.tapeA z) ∧
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) hg
    let backSeed:=phaseSpliceView (0:Fin 8) stageOut
    let backPaid:=6*m+4*L+3
    let final:=run back backSeed backPaid
    ReadOnlyBankRun back backSeed backPaid 7 A1 Dp ownsA ownsB ∧ backPaid≤9*L ∧
    final=⟨7,stageOut.tapeA,stageOut.tapeB,A1,Dp⟩ := by
  intro width T seed start paid y
  obtain ⟨incomingCut,incomingClock,yA,yB,sameB,datum,protectedFields,otherA,
    j,jCap,jPose,clearCut,clearClock,zA,zB,zEcho,clearChart,clearHeld,clearExterior⟩:=
    texActualSelectedAnyLaneIncomingClearAtReachedMaterial h0 hN hw ha hA hp hd hh hr E lane D hg filler reverse
      c entry A1 Dp K N m L q used kp mp layout lower upper fit atA2 atDp markChart reflected broadcast echo sentinel
      ink whole navHeld origin rightChart leftChart ownsA ownsB writesA writesB parentA stationLease
  refine ⟨incomingCut,incomingClock,yA,yB,sameB,datum,protectedFields,otherA,
    j,jCap,jPose,clearCut,clearClock,zA,zB,zEcho,clearChart,clearHeld,clearExterior,?_⟩
  let clearTable:=texActualSelectedClearStationaryAndReturnA1TableMaterial (b:=TexOriginalSharedFrameB p b) h0 hN hw ha hA hp D hg lane
  let clearSeed:=phaseSpliceView (0:Fin 6) y
  let clearPaid:=(4*L-j+1)+(4*L+1)+((N+1)*width+1)
  let z:=run clearTable clearSeed clearPaid
  let q2:=phaseSpliceView (0:Fin 2) z
  have q2A : q2.headA=A1 := zA
  have q2B : q2.headB=Dp := zB
  have q2Held (t : Int) : texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (q2.tapeA t)=
      texEpochIncomingSlotProtected hp (c.tapeA t) := by
    change texEpochIncomingSlotProtected hp (z.tapeA t)=_
    rw [zEcho]
    exact protectedFields t
  have q2Mark (i : Nat) (h : i≤q) : texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
      (q2.tapeB (Dp+Int.ofNat i))=decide (i=q) := by
    change texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane (z.tapeB (Dp+Int.ofNat i))=_
    unfold texActualSelectedIncomingReturnedMarkMaterial texActualFirstReturnBDataMaterial texActualFirstReturnBRecordBodyMaterial
    rw [(clearHeld _).1]
    exact markChart i h
  have extraNe : Fin.last k≠lane.castSucc := by
    intro same
    have v:=congrArg (fun l : Fin (k+1)=>l.val) same
    change k=lane.val at v
    omega
  have q2Right (i : Nat) (h : i≤4*L) : texEpochLaneGuideRead D hg (q2.tapeB (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L) :=
    ((clearHeld _).2.2 _ extraNe).trans (rightChart i h)
  have q2ShortOrigin (i : Nat) (h : i≤6*m) : texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp
      (c.tapeA (A1+Int.ofNat i))=decide (i=0) := by
    have wide : 8*m≤K*m := Nat.mul_le_mul_right m Kroom
    have total : K*m≤(N+1)*(K*m) := by simpa using Nat.mul_le_mul_right (K*m) (show 1≤N+1 by omega)
    exact origin i (by omega)
  exact texActualSelectedAnyLaneTrailingBackAtReachedMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse q2 rfl
    A1 Dp K N m L q used Kroom mp layout lower upper fit q2A q2B q2Mark clearChart q2Right
    c.tapeA q2Held firstShort firstCap q2ShortOrigin c.tapeB leftChart wLeft (fun t=>(clearHeld t).2.1)
    ownsA ownsB writesA writesB parentA parentB

end TwoTapes.Physical.Preparation
