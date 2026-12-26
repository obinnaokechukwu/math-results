module
public import WindowTexActualEnlargedIncoming24AtReachedMaterial
public import WindowTexActualEnlargedClear6AtReachedMaterial
public import WindowTexActualEnlargedInitialIncoming24GrantsMaterial
public import WindowTexActualSelectedIncoming24MeasuredMaterial
public import WindowTexActualInitialIncomingFromBroadcastChartsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected incoming24 then genuine clear6 after reached A2,Dp. Its physical
A template observers come from the genuine completed broadcast and
actual whole A echo through cleanup/sign/high/advance. The signed
returned mark and original parent geometry provide all physical
leases; the original literal bank and exact clock are unchanged. -/
theorem texActualSelectedAnyLaneIncomingClearAtReachedMaterial {a p b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (filler : Fin g) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (A1 Dp : Int) (K N m L q used : Nat) (kp : 0<K) (mp : 0<m)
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
    (ownsA ownsB writesA writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i) ∧ writesA (A1+Int.ofNat i))
    (stationLease : ∀ z,Dp≤z→z≤Dp+Int.ofNat (4*L) → ownsB z∧writesB z) :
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
    (∀ t,(∀ i≤4*L,t≠Dp+Int.ofNat i) → z.tapeB t=c.tapeB t) := by
  intro width T seed start paid y
  obtain ⟨cut,clock,atA,atB,sameB,datum,protectedFields,other⟩:=texActualEnlargedIncoming24AtReachedMaterial
    hN hw ha hA hp hd hh hr E lane hg filler reverse c entry A1 Dp K N m L q used kp mp
      layout lower upper fit atA2 atDp markChart reflected broadcast echo sentinel ink whole navHeld
      ownsA ownsB writesA parentA (fun z lo hi=>(stationLease z lo hi).1)
  refine ⟨cut,clock,atA,atB,sameB,datum,protectedFields,other,?_⟩
  let cy:=phaseSpliceView (0:Fin 2) y
  have yPoseA : cy.headA=A1+Int.ofNat width+Int.ofNat (N*width) := atA.trans (by rw [atA2])
  have yPoseB : cy.headB=texWindowTemplateBAddress reverse
      (if N=0∨used=0 then Dp+Int.ofNat q else
        signedRulerAddress (Dp+Int.ofNat q) (texWindowTemplateBMotion reverse) (3*m+1)) (N*used) := by
    change y.headB=_
    rw [atB]
    rw [atDp]
  have yB : cy.tapeB=c.tapeB := sameB
  obtain ⟨j,jCap,jPose,clearCut,clearClock,zA,zB,zTape,clean,held,outside⟩:=
    texActualEnlargedClear6AtReachedMaterial h0 hN hw ha hA hp D hg lane cy rfl A1 Dp K N m L q used kp mp
      layout lower upper fit reverse c.tapeA origin protectedFields
      (fun i h=>by rw [yB]; exact rightChart i h) (fun i h=>by rw [yB]; exact leftChart i h)
      ownsA ownsB writesB (fun i h=>(parentA i h).1)
      (fun i h=>stationLease _ (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
        (Int.add_le_add_left (Int.ofNat_le.mpr h) Dp))
      yPoseA yPoseB
  refine ⟨j,jCap,jPose,clearCut,clearClock,zA,zB,zTape,clean,?_,?_⟩
  · intro t
    have h:=held t
    rw [yB] at h
    exact h
  · intro t away
    have h:=outside t away
    rw [yB] at h
    exact h

end TwoTapes.Physical.Preparation
