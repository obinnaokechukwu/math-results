module
public import WindowTexActualMovingSignedDepositMeasuredMaterial
public import WindowTexActualMovingOrientedChildCaptureMaterial
public import WindowTexActualVirtualRunSavedSuffixLocalityMaterial
public import WindowTexOriginalWindowCopybackActualLaneFields
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual negative/positive selected child return copyback.
The stage holds the actual child increasing absolute coordinate
record. The physically reached cue is child *logical-left*,
physical high for the negative lane. The literal signed writer
uses the parent-owned sign branch; every child returned mark
and glyph is written at its actual local W coordinate. Outside
the exact visited signed interval raw tape bytes are held. -/
theorem texOriginalActualOrientedChildReturnedDeposit {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (W center : Int) (m h : Nat)
    (v out : TexActualVirtualRecordMaterial k g)
    (within : 2*m≤h ∧ h≤4*m)
    (headValue : texActualOrientedWindowColumnMaterial center m reverse h=v.head lane)
    (atCue : c.headB=W+Int.ofNat (if reverse then h+2*m else h-2*m))
    (stage : ∀ i≤4*m,texEpochIncomingSlotDatum hp E (c.tapeA (c.headA+Int.ofNat i)) lane=
      (out.data lane (v.head lane+Int.ofNat i-Int.ofNat (2*m)),decide (v.head lane+Int.ofNat i-Int.ofNat (2*m)=out.head lane)))
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (ownsA ownsB writesB : Int  →  Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤6*m,ownsB (W+Int.ofNat i) ∧ writesB (W+Int.ofNat i)) :
    let T := texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg reverse
    let R := run T c
    let y := R (4*m+1)
    let word := fun w j=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    (∀ t<4*m+1,(R t).state=0) ∧ y.state=1 ∧ y.headA=c.headA+Int.ofNat (4*m) ∧
    y.headB=texActualDetectorCaptureAddress reverse c.headB (4*m) ∧ y.tapeA=c.tapeA ∧
    (∀ i≤4*m,word (y.tapeB (texActualDetectorCaptureAddress reverse c.headB i)) lane=
      (out.data lane (v.head lane+Int.ofNat i-Int.ofNat (2*m)),decide (v.head lane+Int.ofNat i-Int.ofNat (2*m)=out.head lane))) ∧
    (∀ z,(∀ i≤4*m,z≠texActualDetectorCaptureAddress reverse c.headB i) → y.tapeB z=c.tapeB z) ∧
    (∀ j≠lane,∀ z,word (y.tapeB z) j=word (c.tapeB z) j) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t≤4*m+1,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t<4*m+1,writesB (R t).headB) := by
  intro T R y word
  let writes := fun z=>writesB z ∧ ∃ i≤4*m,z=texActualDetectorCaptureAddress reverse c.headB i
  have coords := texActualMovingOrientedChildCoordinatesFromMarkMaterial W center (v.head lane) m h reverse within headValue
  have writeLease (i : Nat) (hi : i≤4*m) : ownsB (texActualDetectorCaptureAddress reverse c.headB i) ∧
      writes (texActualDetectorCaptureAddress reverse c.headB i) := by
    obtain ⟨j,hj,eq,_⟩ := coords i hi
    have lease : ownsB (texActualDetectorCaptureAddress reverse c.headB i) ∧ writesB (texActualDetectorCaptureAddress reverse c.headB i) := by
      rw [atCue,eq]; exact leaseB j hj
    exact ⟨lease.1,lease.2,i,hi,rfl⟩
  obtain ⟨early,mode,aEnd,bEnd,heldA,copied,visits,outer,_,other,outside,paidGrant⟩ :=
    texActualMovingSignedDepositMeasuredMaterial hp hd hh hr E lane hg reverse c (4*m) entry cap ownsA ownsB writes leaseA writeLease
  refine ⟨early,mode,aEnd,bEnd,heldA,?_,?_,?_,?_,visits,fun t ht=>(paidGrant t ht).1⟩
  · intro i hi
    exact (copied i hi).trans (stage i hi)
  · intro z away
    exact outside (4*m+1) le_rfl z (fun ⟨_,i,hi,eq⟩=>away i hi eq)
  · intro j hj z
    exact other j hj (4*m+1) z
  · intro z
    exact outer (4*m+1) z

/-- Correctness of actual sign-aware moving copyback into the
whole current W. Every physical destination in the child's
interval uses the actual returned child record; exterior follows
from the actual successful child trace with exactly m replies,
not an assumed final W profile. Head marks are correct everywhere
including old mark removal. -/
theorem texOriginalActualOrientedWChartRestored {q a b k g : Nat}
    (W center : Int) (m h : Nat) (lane : Fin k) (reverse : Bool)
    (v out : TexActualVirtualRecordMaterial k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (start : Nat)
    (rows : List (Fin k  →  Fin g)) (actual : texActualVirtualRun source m start v=some (out,rows))
    (within : 2*m≤h ∧ h≤4*m)
    (headValue : texActualOrientedWindowColumnMaterial center m reverse h=v.head lane)
    (read : Fin b → Fin k → Fin g×Bool)
    (before after : Configuration q a b)
    (old : ∀ j≤6*m,read (before.tapeB (W+Int.ofNat j)) lane=
      (v.data lane (texActualOrientedWindowColumnMaterial center m reverse j),decide (texActualOrientedWindowColumnMaterial center m reverse j=v.head lane)))
    (copy : ∀ i≤4*m,read (after.tapeB (texActualDetectorCaptureAddress reverse
      (W+Int.ofNat (if reverse then h+2*m else h-2*m)) i)) lane=
      (out.data lane (v.head lane+Int.ofNat i-Int.ofNat (2*m)),decide (v.head lane+Int.ofNat i-Int.ofNat (2*m)=out.head lane)))
    (exterior : ∀ z,(∀ i≤4*m,z≠texActualDetectorCaptureAddress reverse
      (W+Int.ofNat (if reverse then h+2*m else h-2*m)) i) → after.tapeB z=before.tapeB z) :
    ∀ j≤6*m,read (after.tapeB (W+Int.ofNat j)) lane=
      (out.data lane (texActualOrientedWindowColumnMaterial center m reverse j),decide (texActualOrientedWindowColumnMaterial center m reverse j=out.head lane)) := by
  have coords := texActualMovingOrientedChildCoordinatesFromMarkMaterial W center (v.head lane) m h reverse within headValue
  have inject (i j : Nat) (eq : texActualOrientedWindowColumnMaterial center m reverse i=texActualOrientedWindowColumnMaterial center m reverse j) : i=j := by
    unfold texActualOrientedWindowColumnMaterial at eq
    cases reverse
    · change center+(i:Int)-((3*m:Nat):Int)=center+(j:Int)-((3*m:Nat):Int) at eq
      omega
    · change center+((3*m:Nat):Int)-(i:Int)=center+((3*m:Nat):Int)-(j:Int) at eq
      omega
  have bounds := (texActualVirtualRunLengthAndHeadEnvelope source m start v out rows actual).2 lane
  have kept (z : Int) (away : z<v.head lane-Int.ofNat m∨v.head lane+Int.ofNat m<z) :=
    texActualVirtualRunOutsideHeadEnvelopeData source m start v out rows actual lane z away
  intro j hj
  let z := texActualOrientedWindowColumnMaterial center m reverse j
  by_cases inside : v.head lane-Int.ofNat (2*m)≤z ∧ z≤v.head lane+Int.ofNat (2*m)
  · let i := (z-v.head lane+Int.ofNat (2*m)).toNat
    have cast : Int.ofNat i=z-v.head lane+Int.ofNat (2*m) := Int.toNat_of_nonneg (by omega)
    have ib : i≤4*m := Int.ofNat_le.mp (show Int.ofNat i≤Int.ofNat (4*m) by
      have sum : Int.ofNat (4*m)=Int.ofNat (2*m)+Int.ofNat (2*m) :=
        (congrArg Int.ofNat (show 4*m=2*m+2*m by omega)).trans (Int.ofNat_add_ofNat _ _)
      omega)
    obtain ⟨j',hj',phys,virt⟩ := coords i ib
    have eq : j'=j := inject _ _ (virt.trans (by rw [cast]; omega))
    rw [eq] at phys
    have copied := copy i ib
    rw [phys,cast] at copied
    change _=(out.data lane z,decide (z=out.head lane))
    have eqz : v.head lane+(z-v.head lane+Int.ofNat (2*m))-Int.ofNat (2*m)=z := by omega
    rw [eqz] at copied
    exact copied
  · have away (i : Nat) (hi : i≤4*m) : W+Int.ofNat j≠texActualDetectorCaptureAddress reverse (W+Int.ofNat (if reverse then h+2*m else h-2*m)) i := by
      intro eq
      obtain ⟨j',hj',phys,virt⟩ := coords i hi
      rw [phys] at eq
      have same : j=j' := Int.ofNat_inj.mp (Int.add_left_cancel eq)
      rw [←same] at virt
      change z=_ at virt
      have nn : 0≤Int.ofNat i := Int.natCast_nonneg _
      have upper : Int.ofNat i≤Int.ofNat (4*m) := Int.ofNat_le.mpr hi
      apply inside
      have sum : Int.ofNat (4*m)=Int.ofNat (2*m)+Int.ofNat (2*m) :=
        (congrArg Int.ofNat (show 4*m=2*m+2*m by omega)).trans (Int.ofNat_add_ofNat _ _)
      omega
    have nn : 0≤Int.ofNat m := Int.natCast_nonneg _
    have double : Int.ofNat (2*m)=Int.ofNat m+Int.ofNat m :=
      (congrArg Int.ofNat (show 2*m=m+m by omega)).trans (Int.ofNat_add_ofNat _ _)
    have outOfSmall : z<v.head lane-Int.ofNat m∨v.head lane+Int.ofNat m<z := by omega
    have notOld : z≠v.head lane := by omega
    have notNew : z≠out.head lane := by omega
    rw [exterior _ away,old j hj]
    change (v.data lane z,decide (z=v.head lane))=(out.data lane z,decide (z=out.head lane))
    rw [←kept z outOfSmall,decide_eq_false notOld,decide_eq_false notNew]

end TwoTapes.Physical.Preparation
