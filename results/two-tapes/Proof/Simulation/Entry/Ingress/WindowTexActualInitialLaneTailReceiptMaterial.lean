module
public import WindowTexActualSelectedAnyLaneAfterHighThroughBackMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Last four actual finite banks begin on the true attained high/advance physical view. Every output is deterministic, not independently supplied. -/
structure TexActualInitialLaneTailTraceMaterial (a b : Nat) where
  seed : Configuration 2 a b
  incoming : Table 24 a b
  incomingPaid : Nat
  clear : Table 6 a b
  clearPaid : Nat
  stage : Table 28 a b
  stagePaid : Nat
  back : Table 8 a b
  backPaid : Nat

namespace TexActualInitialLaneTailTraceMaterial

def incomingSeed {a b : Nat} (F : TexActualInitialLaneTailTraceMaterial a b) : Configuration 24 a b := phaseSpliceOldCfg 5 (phaseSpliceOldCfg 17 F.seed)
def incomingOut {a b : Nat} (F : TexActualInitialLaneTailTraceMaterial a b) : Configuration 24 a b := run F.incoming F.incomingSeed F.incomingPaid
def clearSeed {a b : Nat} (F : TexActualInitialLaneTailTraceMaterial a b) : Configuration 6 a b := phaseSpliceView 0 F.incomingOut
def cleared {a b : Nat} (F : TexActualInitialLaneTailTraceMaterial a b) : Configuration 6 a b := run F.clear F.clearSeed F.clearPaid
def stageSeed {a b : Nat} (F : TexActualInitialLaneTailTraceMaterial a b) : Configuration 28 a b := phaseSpliceOldCfg 12 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 12 (phaseSpliceView (0:Fin 2) F.cleared)))
def staged {a b : Nat} (F : TexActualInitialLaneTailTraceMaterial a b) : Configuration 28 a b := run F.stage F.stageSeed F.stagePaid
def backSeed {a b : Nat} (F : TexActualInitialLaneTailTraceMaterial a b) : Configuration 8 a b := phaseSpliceView 0 F.staged
def returned {a b : Nat} (F : TexActualInitialLaneTailTraceMaterial a b) : Configuration 8 a b := run F.back F.backSeed F.backPaid

end TexActualInitialLaneTailTraceMaterial

theorem texActualInitialLaneTailTraceActualViewsMaterial {a b : Nat} (F : TexActualInitialLaneTailTraceMaterial a b) :
    F.incomingSeed=phaseSpliceOldCfg 5 (phaseSpliceOldCfg 17 F.seed) ∧
    F.stageSeed=phaseSpliceOldCfg 12 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 12 (phaseSpliceView (0:Fin 2) F.cleared))) := ⟨rfl,rfl⟩

structure TexActualInitialLaneTailReceiptMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (lane : Fin k) (filler : Fin g) (negative : Bool)
    (F : TexActualInitialLaneTailTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (A1 Dp start trailing W : Int) (K N m L used j j2 : Nat) (ownsA ownsB : Int→Prop) : Prop where
  incomingCut : TexEpochMeasuredBankCut F.incoming F.incomingSeed F.incomingPaid 23 ownsA ownsB
  incomingClock : F.incomingPaid≤(K+12)*L
  incomingA : F.incomingOut.headA=F.seed.headA+Int.ofNat (N*(K*m))
  incomingB : F.incomingOut.headB=texWindowTemplateBAddress negative start (N*used)
  incomingEcho : F.incomingOut.tapeB=F.seed.tapeB
  incomingDatum : ∀ j<N,∀ i<m,texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E
    (F.incomingOut.tapeA (F.seed.headA+Int.ofNat (j*(K*m)+i))) lane=
    if i<used then ((texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (F.seed.tapeB (texWindowTemplateBAddress negative start (j*used+i)))) lane).1,true) else (filler,false)
  incomingHeld : ∀ z,texEpochIncomingSlotProtected hp (F.incomingOut.tapeA z)=texEpochIncomingSlotProtected hp (F.seed.tapeA z)
  incomingOther : ∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (F.incomingOut.tapeA z) j=texEpochIncomingSlotDatum hp E (F.seed.tapeA z) j
  jCap : j≤4*L
  jPose : F.incomingOut.headB=Dp+Int.ofNat j
  clearCut : TexEpochMeasuredBankCut F.clear F.clearSeed F.clearPaid 5 ownsA ownsB
  clearClock : F.clearPaid≤(K+10)*L
  clearA : F.cleared.headA=A1
  clearB : F.cleared.headB=Dp
  clearAEcho : F.cleared.tapeA=F.incomingOut.tapeA
  clearChart : ∀ i≤4*L,texEpochLaneGuideRead G hg (F.cleared.tapeB (Dp+Int.ofNat i)) lane.castSucc=false
  clearHeld : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (F.cleared.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (F.seed.tapeB z) ∧
    texEpochRecordLeftRead hg (F.cleared.tapeB z)=texEpochRecordLeftRead hg (F.seed.tapeB z) ∧
    ∀ l : Fin (k+1),l≠lane.castSucc → texEpochLaneGuideRead G hg (F.cleared.tapeB z) l=texEpochLaneGuideRead G hg (F.seed.tapeB z) l
  clearExterior : ∀ z,(∀ i≤4*L,z≠Dp+Int.ofNat i) → F.cleared.tapeB z=F.seed.tapeB z
  j2Cap : j2≤4*L
  j2Pose : texWindowTemplateBAddress negative trailing (6*m)=F.cleared.headB+Int.ofNat j2
  stageCut : TexEpochMeasuredBankCut F.stage F.stageSeed F.stagePaid 27 ownsA ownsB
  stageClock : F.stagePaid≤26*L
  stageA : F.staged.headA=F.cleared.headA
  stageB : F.staged.headB=W+Int.ofNat (6*m)
  stageFlag : ∀ i≤4*L,texEpochLaneGuideRead G hg (F.staged.tapeB (F.cleared.headB+Int.ofNat i)) lane.castSucc=
    decide (F.cleared.headB+Int.ofNat i=trailing)
  stageWindow : ∀ i≤6*m,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (F.staged.tapeB (W+Int.ofNat i))) lane=
    texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (F.cleared.tapeB
      (texWindowTemplateBAddress negative trailing i))) lane
  stageOtherB : ∀ l≠lane,∀ z,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (F.staged.tapeB z)) l=
    texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (F.cleared.tapeB z)) l
  stageRaw : ∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (F.staged.tapeB (F.cleared.headB+Int.ofNat i))=
    stationarySlotOld (texEpochRecordGuidePos hg) (F.cleared.tapeB (F.cleared.headB+Int.ofNat i))
  stageHeld : ∀ z,texEpochIncomingSlotProtected hp (F.staged.tapeA z)=texEpochIncomingSlotProtected hp (F.cleared.tapeA z)
  stageGuides : ∀ z,texEpochRecordLeftRead hg (F.staged.tapeB z)=texEpochRecordLeftRead hg (F.cleared.tapeB z) ∧
    ∀ l : Fin (k+1),l≠lane.castSucc → texEpochLaneGuideRead G hg (F.staged.tapeB z) l=texEpochLaneGuideRead G hg (F.cleared.tapeB z) l
  stageExterior : ∀ z,z≠trailing → (∀ i≤6*m,z≠W+Int.ofNat i) → F.staged.tapeB z=F.cleared.tapeB z
  stageOtherA : ∀ l≠lane,∀ z,texEpochIncomingSlotDatum hp E (F.staged.tapeA z) l=texEpochIncomingSlotDatum hp E (F.cleared.tapeA z) l
  stageExteriorA : ∀ z,(∀ i≤6*m,z≠F.cleared.headA+Int.ofNat i) → F.staged.tapeA z=F.cleared.tapeA z
  backRun : ReadOnlyBankRun F.back F.backSeed F.backPaid 7 A1 Dp ownsA ownsB
  backClock : F.backPaid≤9*L
  backPose : F.returned=⟨7,F.staged.tapeA,F.staged.tapeB,A1,Dp⟩

end TwoTapes.Physical.Preparation
