module
public import WindowTexActualInitialLaneTailReceiptMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- True actual named final four lane bank producer after actual attained high/advance physical view. Retains measured j/j2 and native measured physical field output. -/
theorem texActualInitialLaneTailProducerMaterial {a p b k g r : Nat}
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
    ∃ j j2 : Nat,
    let width:=K*m
    let T:=texActualSelectedIncoming24TableMaterial hN hw ha hA hp hd hh hr E lane hg filler reverse
    let seed:=phaseSpliceOldCfg 5 (phaseSpliceOldCfg 17 c)
    let start:=if N=0∨used=0 then c.headB+Int.ofNat q
      else signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion reverse) (3*m+1)
    let paid:=q+1+(if N=0∨used=0 then 1 else 6*m+2)+(N*(width+3)+1)
    let y:=run T seed paid
    let clearTable:=texActualSelectedClearStationaryAndReturnA1TableMaterial (b:=TexOriginalSharedFrameB p b) h0 hN hw ha hA hp D hg lane
    let clearSeed:=phaseSpliceView (0:Fin 6) y
    let clearPaid:=(4*L-j+1)+(4*L+1)+((N+1)*width+1)
    let z:=run clearTable clearSeed clearPaid
    let q2:=phaseSpliceView (0:Fin 2) z
    let trailing:=signedRulerAddress (q2.headB+Int.ofNat q) (texWindowTemplateBMotion (!reverse)) (3*m)
    let W:=q2.headB+Int.ofNat (4*L+1)
    let stageTable:=texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane D hg reverse
    let stagePaid:=(q+1)+6*m+1+(4*(6*m+1)+(4*L-j2+2))
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) hg
    let backPaid:=6*m+4*L+3
    let F : TexActualInitialLaneTailTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b):=
      ⟨c,T,paid,clearTable,clearPaid,stageTable,stagePaid,back,backPaid⟩
    TexActualInitialLaneTailReceiptMaterial hp hd hh hr D hg E lane filler reverse F
      A1 Dp start trailing W K N m L used j j2 ownsA ownsB := by
  obtain ⟨incomingCut,incomingClock,yA,yB,sameB,datum,protectedFields,otherA,
    j,jCap,jPose,clearCut,clearClock,zA,zB,zEcho,clearChart,clearHeld,clearExterior,j2,j2Cap,j2Pose,
    stageCut,stageClock,stageA,stageB,stageFlag,stageWindow,stageOtherB,stageRaw,stageHeld,stageGuides,stageExterior,
    stageOtherA,stageExteriorA,backRun,backClock,backPose⟩:=
    texActualSelectedAnyLaneAfterHighThroughBackMaterial h0 hN hw ha hA hp hd hh hr E lane D hg filler reverse c entry
      A1 Dp K N m L q used kp mp Kroom layout lower upper fit atA2 atDp markChart reflected broadcast echo sentinel
      ink whole navHeld origin rightChart leftChart firstShort firstCap wLeft ownsA ownsB writesA writesB parentA stationLease parentB
  refine ⟨j,j2,?_⟩
  intro width T seed start paid y clearTable clearSeed clearPaid z q2 trailing W stageTable stagePaid back backPaid F
  exact ⟨incomingCut,incomingClock,yA,yB,sameB,datum,protectedFields,otherA,jCap,jPose,
    clearCut,clearClock,zA,zB,zEcho,clearChart,clearHeld,clearExterior,j2Cap,j2Pose,
    stageCut,stageClock,stageA,stageB,stageFlag,stageWindow,stageOtherB,stageRaw,stageHeld,stageGuides,stageExterior,
    stageOtherA,stageExteriorA,backRun,backClock,backPose⟩

end TwoTapes.Physical.Preparation
