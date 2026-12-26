module
public import WindowTexActualEnlargedInitialIncoming24GrantsMaterial
public import WindowTexActualSelectedIncoming24MeasuredMaterial
public import WindowTexActualInitialIncomingFromBroadcastChartsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected incoming24 after reached A2,Dp. Its physical
A template observers come from the genuine completed broadcast and
actual whole A echo through cleanup/sign/high/advance. The signed
returned mark and original parent geometry provide all physical
leases; the original literal bank and exact clock are unchanged. -/
theorem texActualEnlargedIncoming24AtReachedMaterial {a p b k g r : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r) (filler : Fin g) (reverse : Bool)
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
    (ownsA ownsB writesA : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i) ∧ writesA (A1+Int.ofNat i))
    (stationLease : ∀ z,Dp≤z→z≤Dp+Int.ofNat (4*L) → ownsB z) :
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
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) := by
  intro width T seed start paid y
  obtain ⟨stopChart,templates,shortLow,wholeNav⟩:=texActualInitialIncomingFromBroadcastChartsMaterial
    hN hw ha hA hp E lane c.headA width N m used reflected broadcast c.tapeA echo sentinel ink whole navHeld
  obtain ⟨room,aLease,scratch,markLease,freshLease,sourceLease,clock⟩:=texActualEnlargedInitialIncoming24GrantsMaterial
    A1 Dp K N m L q used kp mp layout lower upper fit reverse ownsA ownsB writesA parentA stationLease
  obtain ⟨cut,rest⟩:=texActualSelectedIncoming24MeasuredMaterial hN hw ha hA hp hd hh hr E lane hg filler reverse
    c q N m used width mp fit room entry (fun i h=>by rw [atDp]; exact markChart i h)
    stopChart templates shortLow wholeNav ownsA ownsB writesA
    (fun i h=>by rw [atA2]; exact aLease i h)
    (fun j hj i hi=>by rw [atA2]; exact scratch j hj i hi)
    (fun i h=>by rw [atDp]; exact markLease i h)
    (fun n u i h=>by rw [atDp]; exact freshLease n u i h)
    (fun i h=>by rw [atDp]; exact sourceLease i h)
  exact ⟨cut,clock,rest⟩

end TwoTapes.Physical.Preparation
