module
public import WindowTexActualDetectorSelectedSignedCapture
public import WindowTexOriginalSharedFrameCarrierMaterial
public import WindowTexActualMovingStageObserversMaterial
public import WindowUnaryShortARulerRewind
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected A1 origin field underneath the outer
endpoint plane; this is the native allocated physical origin
reader, not the unavailable historical allocator alias. -/
def texActualRetainedOriginReadMaterial {p a : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (w : Fin (TexActualSuccessShiftA p a)) : Bool :=
  texSelectedAllocatorRawOrigin h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)

/-- Genuine full local W retained capture and A-only rewind at the
actual selected slot1 cap/allocated origin. Both physical banks
are the already-verified native rows on the current shared carrier.
The physical returned seed is their attained configuration, with
all logical words and every protected A observer preserved. -/
theorem texActualRetainedCapturesAndRewindsMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (m : Nat) (entry : c.state=0)
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=6*m))
    (origin : ∀ i≤6*m,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i≤6*m,ownsA (c.headA+Int.ofNat i)∧writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤6*m,ownsB (c.headB+Int.ofNat i)) :
    let capture:=texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg false texEpochSlotOneWindowCap
    let rewind:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
      (texActualRetainedOriginReadMaterial h0 hN hw ha hA hp) .left .stay false
    let T:=phaseSpliceTable capture rewind (1:Fin 2) (0:Fin 2)
    let seed:=phaseSpliceOldCfg 2 c
    let n:=6*m+1
    let R:=run T seed
    let y:=R (n+n)
    TexOriginalMeasuredWriteBank T seed (n+n) y ownsA ownsB ∧
    y.state=phaseSpliceNewMode 2 (1:Fin 2) ∧ y.headA=c.headA ∧ y.headB=c.headB+Int.ofNat (6*m) ∧ y.tapeB=c.tapeB ∧
    (∀ i≤6*m,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i))) lane) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) := by
  intro capture rewind T seed n R y
  have measure:=texActualDetectorSelectedSignedCapture (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg false
    texEpochSlotOneWindowCap c (6*m) entry cap ownsA ownsB writesA leaseA
      (fun i hi=>leaseB i hi)
  obtain ⟨early,hit,aEnd,bEnd,heldB,data,visits,protectedFields,other,_⟩ := measure
  let stop:=run capture c n
  have hitC : stop.state=1 := hit
  have captured : TexOriginalMeasuredWriteBank capture c n stop ownsA ownsB :=
    ⟨by rw [hitC]; intro t ht; rw [early t ht]; decide,rfl,visits⟩
  let x:=phaseSpliceView (0:Fin 2) stop
  have poseA : x.headA=c.headA+Int.ofNat (n-1) := by
    change stop.headA=c.headA+Int.ofNat (6*m)
    exact aEnd
  have poseB : x.headB=c.headB+Int.ofNat (6*m) := bEnd
  have parked : ownsB x.headB := by rw [poseB]; exact leaseB _ le_rfl
  have newOrigin (i : Nat) (hi : i<n) :
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (x.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    have field:=texActualMovingStageObserversHeldMaterial hN hw ha hA hp
      (x.tapeA (c.headA+Int.ofNat i)) (c.tapeA (c.headA+Int.ofNat i)) (protectedFields n _)
    unfold texActualRetainedOriginReadMaterial
    rw [field.2.1]
    exact origin i (by omega)
  have second:=shortARulerRewind (texActualRetainedOriginReadMaterial h0 hN hw ha hA hp) x c.headA n
    (Nat.succ_pos _) rfl poseA newOrigin ownsA ownsB (fun i hi=>(leaseA i (by omega)).1) parked
  let finish:=run rewind x n
  have endRewind : finish=⟨1,x.tapeA,x.tapeB,c.headA,x.headB⟩ := second.2.1
  have measuredRewind : TexOriginalMeasuredWriteBank rewind x n finish ownsA ownsB := by
    refine ⟨?_,rfl,second.2.2⟩
    intro t ht
    rw [endRewind]
    exact second.1 t ht
  have joined:=texOriginalMeasuredWriteBankAppend capture rewind c stop (0:Fin 2) finish n n (Nat.succ_pos _)
    ownsA ownsB captured measuredRewind
  rw [hitC] at joined
  have pose : y=phaseSpliceNewCfg 2 finish := joined.atStop
  have endExact : y=⟨phaseSpliceNewMode 2 (1:Fin 2),stop.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (6*m)⟩ := by
    rw [pose,endRewind]
    have rawB : x.tapeB=c.tapeB := heldB
    rw [rawB,poseB]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]
    exact joined
  · rw [endExact]
  · rw [endExact]
  · rw [endExact]
  · rw [endExact]
  · intro i hi
    rw [endExact]
    exact data i hi
  · intro i hi
    rw [endExact]
    exact (texEpochIncomingWindowCapFactors hp _ _ (protectedFields n _)).trans (cap i hi)
  · intro z
    rw [endExact]
    exact protectedFields n z
  · intro j hj z
    rw [endExact]
    exact other j hj n z

end TwoTapes.Physical.Preparation
