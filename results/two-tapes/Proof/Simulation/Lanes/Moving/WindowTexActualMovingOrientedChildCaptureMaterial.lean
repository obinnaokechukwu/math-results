module
public import WindowTexActualDetectorSelectedSignedCapture
public import WindowTexActualDetectorSelectedShortObserverFactors
public import WindowTexActualSuccessShiftCapPairMaterial
public import WindowTexActualSignedFitExitMaterial
public import WindowTexOriginalSharedFrameCarrierMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual signed logical W coordinate, with the same layout as the
native all-lane signed chart. -/
def texActualOrientedWindowColumnMaterial (center : Int) (m : Nat) (reverse : Bool) (i : Nat) : Int :=
  if reverse then center+((3*m:Nat):Int)-(i:Int) else center+(i:Int)-((3*m:Nat):Int)

theorem texActualOrientedWindowColumnMatchesChart {k : Nat}
    (center : Fin k→Int) (m : Nat) (reverse : Fin k→Bool) (i : Nat) (lane : Fin k) :
    texActualOrientedWindowColumnMaterial (center lane) m (reverse lane) i=
      texActualSignedWindowColumnMaterial center reverse m i lane := rfl

/-- Literal start index from a reached physical W head mark and
actual sign. Physical child record columns correspond to absolute
virtual entry+i−2m, even for the negative mirrored storage. -/
theorem texActualMovingOrientedChildCoordinatesFromMarkMaterial (W center entryHead : Int)
    (m h : Nat) (reverse : Bool) (headWithin : 2*m≤h ∧ h≤4*m)
    (headValue : texActualOrientedWindowColumnMaterial center m reverse h=entryHead) :
    let start := if reverse then h+2*m else h-2*m
    ∀ i≤4*m,∃ j≤6*m,
      texActualDetectorCaptureAddress reverse (W+Int.ofNat start) i=W+Int.ofNat j ∧
      texActualOrientedWindowColumnMaterial center m reverse j=entryHead+Int.ofNat i-Int.ofNat (2*m) := by
  intro start i hi
  cases reverse with
  | false =>
    let j := h-2*m+i
    have jBound : j≤6*m := by dsimp [j]; omega
    refine ⟨j,jBound,?_,?_⟩
    · change W+((h-2*m:Nat):Int)+(i:Int)=W+((h-2*m+i:Nat):Int)
      omega
    · change center+(h:Int)-((3*m:Nat):Int)=entryHead at headValue
      change center+((h-2*m+i:Nat):Int)-((3*m:Nat):Int)=entryHead+(i:Int)-((2*m:Nat):Int)
      omega
  | true =>
    let j := h+2*m-i
    have jBound : j≤6*m := by dsimp [j]; omega
    refine ⟨j,jBound,?_,?_⟩
    · change W+((h+2*m:Nat):Int)-(i:Int)=W+((h+2*m-i:Nat):Int)
      omega
    · change center+((3*m:Nat):Int)-(h:Int)=entryHead at headValue
      change center+((3*m:Nat):Int)-((h+2*m-i:Nat):Int)=entryHead+(i:Int)-((2*m:Nat):Int)
      omega

/-- Actual sign-aware selected W→A child record capture.
The physically reached logical-left cue (physical high on the
negative lane) is the true B inlet. The actual parent-owned sign
selects the literal signed copy; the stage's true 4m+1 cap stops
it. Every staged column is the child's increasing absolute
virtual coordinate from the actual old W chart. No new machine. -/
theorem texActualMovingOrientedChildCaptureMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (W center : Int) (m h : Nat)
    (v : TexActualVirtualRecordMaterial k g)
    (within : 2*m≤h ∧ h≤4*m)
    (headValue : texActualOrientedWindowColumnMaterial center m reverse h=v.head lane)
    (atCue : c.headB=W+Int.ofNat (if reverse then h+2*m else h-2*m))
    (wChart : ∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane=
      (v.data lane (texActualOrientedWindowColumnMaterial center m reverse i),decide (texActualOrientedWindowColumnMaterial center m reverse i=v.head lane)))
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤6*m,ownsB (W+Int.ofNat i)) :
    let T := texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg reverse
      (texEpochSlotOneWindowCap (p:=p) (a:=a))
    let R := run T c
    let y := R (4*m+1)
    (∀ t<4*m+1,(R t).state=0) ∧ y.state=1 ∧ y.headA=c.headA+Int.ofNat (4*m) ∧
    y.headB=texActualDetectorCaptureAddress reverse c.headB (4*m) ∧ y.tapeB=c.tapeB ∧
    (∀ i≤4*m,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=
      (v.data lane (v.head lane+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))) ∧
    (∀ t≤4*m+1,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t z,texEpochIncomingSlotProtected hp ((R t).tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ t z,texEpochIncomingSlotDatum hp E ((R t).tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ t≤4*m+1,∀ z,¬writesA z→(R t).tapeA z=c.tapeA z) := by
  intro T R y
  have coords := texActualMovingOrientedChildCoordinatesFromMarkMaterial W center (v.head lane) m h reverse within headValue
  have sourceLease (i : Nat) (hi : i≤4*m) : ownsB (texActualDetectorCaptureAddress reverse c.headB i) := by
    obtain ⟨j,hj,eq,_⟩ := coords i hi
    rw [atCue,eq]
    exact leaseB j hj
  obtain ⟨early,mode,aEnd,bEnd,heldB,data,visits,keptProtected,other,outside⟩ :=
    texActualDetectorSelectedSignedCapture hp hd hh hr E lane hg reverse (texEpochSlotOneWindowCap (p:=p) (a:=a))
      c (4*m) entry cap ownsA ownsB writesA leaseA sourceLease
  refine ⟨early,mode,aEnd,bEnd,heldB,?_,visits,keptProtected,other,outside⟩
  intro i hi
  obtain ⟨j,hj,eq,logical⟩ := coords i hi
  have h := data i hi
  rw [atCue,eq,wChart j hj,logical] at h
  have mark : decide (v.head lane+Int.ofNat i-Int.ofNat (2*m)=v.head lane)=decide (i=2*m) := by
    apply decide_eq_decide.mpr
    change (v.head lane+(i:Int)-((2*m:Nat):Int)=v.head lane)↔i=2*m
    omega
  exact h.trans (by rw [mark])

end TwoTapes.Physical.Preparation
