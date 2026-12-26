module
public import WindowTexActualDetectorSelectedSignedCapture
public import WindowTexOriginalActualShiftRetainedCuePaid
public import WindowUnarySignedRulerSweepPair
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One real original short pair, with arbitrary fixed physical B
sign chosen by the parent-owned actual sign read. A returns to its
actual short low; B advances exactly m, including terminal row. -/
theorem texActualMovingSignedShortPairMaterial {a b : Nat} (low high : Fin a→Bool) (dir : Motion)
    (c : Configuration 2 a b) (entry : c.state=0) (m : Nat) (mp : 0<m)
    (chart : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m))
    (ownsA ownsB : Int→Prop) (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤m,ownsB (signedRulerAddress c.headB dir i)) :
    ReadOnlyBankRun (signedRulerSweepPair low high dir .stay true false) (phaseSpliceOldCfg 2 c)
      (m+m) 3 c.headA (signedRulerAddress c.headB dir m) ownsA ownsB := by
  have b1 (i : Nat) (hi : i≤(if true then m else m-1)) : ownsB (signedRulerAddress c.headB dir i) :=
    leaseB i hi
  have b2 (i : Nat) (_hi : i≤(if false then m else m-1)) :
      ownsB (signedRulerAddress (signedRulerAddress c.headB dir (if true then m else m-1)) .stay i) := by
    simpa [signedRulerAddress,Motion.delta] using leaseB m le_rfl
  obtain ⟨first,stop,visits⟩ := signedRulerSweepPairRun low high dir .stay true false c m mp entry chart ownsA ownsB
    leaseA b1 b2
  refine ⟨first,?_,visits⟩
  change run (signedRulerSweepPair low high dir .stay true false) (phaseSpliceOldCfg 2 c) (m+m)=
    ⟨3,c.tapeA,c.tapeB,c.headA,signedRulerAddress c.headB dir m⟩
  simpa [signedRulerAddress,Motion.delta] using stop

/-- Two real signed short pairs from the actual logical entry mark
inside W reach the child's actual logical-left physical column.
For negative orientation they move B RIGHT by 2m, not left;
subsequent child record transfer moves LEFT. -/
theorem texActualMovingOrientedChildLeftWalkMaterial {a b : Nat} (low high : Fin a→Bool) (reverse : Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (m : Nat) (mp : 0<m)
    (chart : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m))
    (ownsA ownsB : Int→Prop) (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤2*m,ownsB (texActualDetectorCaptureAddress (!reverse) c.headB i)) :
    let dir := texActualDetectorCaptureMotion (!reverse)
    let pair := signedRulerSweepPair low high dir .stay true false
    let T := phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4)
    ReadOnlyBankRun T (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)) (m+m+(m+m)) (phaseSpliceNewMode 4 (3:Fin 4))
      c.headA (texActualDetectorCaptureAddress (!reverse) c.headB (2*m)) ownsA ownsB := by
  intro dir pair T
  have addr (z : Int) (i : Nat) : signedRulerAddress z dir i=texActualDetectorCaptureAddress (!reverse) z i := by
    cases reverse <;> simp [dir,texActualDetectorCaptureMotion,texActualDetectorCaptureAddress,signedRulerAddress,Motion.delta,Int.sub_eq_add_neg]
  have first := texActualMovingSignedShortPairMaterial low high dir c entry m mp chart ownsA ownsB leaseA
    (fun i hi=>by rw [addr]; exact leaseB i (by omega))
  let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,signedRulerAddress c.headB dir m⟩
  have shift (i : Nat) : signedRulerAddress x.headB dir i=signedRulerAddress c.headB dir (m+i) := by
    change c.headB+dir.delta*Int.ofNat m+dir.delta*Int.ofNat i=c.headB+dir.delta*Int.ofNat (m+i)
    have cast : Int.ofNat (m+i)=Int.ofNat m+Int.ofNat i := rfl
    rw [cast,Int.mul_add,Int.add_assoc]
  have second := texActualMovingSignedShortPairMaterial low high dir x rfl m mp chart ownsA ownsB leaseA
    (fun i hi=>by rw [shift,addr]; exact leaseB _ (by omega))
  have finalPose : signedRulerAddress x.headB dir m=texActualDetectorCaptureAddress (!reverse) c.headB (2*m) := by
    rw [shift,addr,←Nat.two_mul]
  rw [finalPose] at second
  exact readOnlyBankAppend pair pair (phaseSpliceOldCfg 2 c) (m+m) (m+m) (3:Fin 4) (0:Fin 4) (3:Fin 4)
    c.headA (signedRulerAddress c.headB dir m) c.headA (texActualDetectorCaptureAddress (!reverse) c.headB (2*m))
    ownsA ownsB first second (by omega)

/-- Exact selected logical-left physical coordinate, derived from
the actual W entry-head index lying in its centered reach tube. -/
theorem texActualMovingOrientedChildStartFromHeadMaterial (W : Int) (m h : Nat) (reverse : Bool)
    (within : 2*m≤h ∧ h≤4*m) :
    texActualDetectorCaptureAddress (!reverse) (W+Int.ofNat h) (2*m)=
      W+Int.ofNat (if reverse then h+2*m else h-2*m) := by
  cases reverse with
  | false =>
    change W+(h:Int)-((2*m:Nat):Int)=W+((h-2*m:Nat):Int)
    omega
  | true =>
    change W+(h:Int)+((2*m:Nat):Int)=W+((h+2*m:Nat):Int)
    omega

/-- Concrete actual author of the child's logical-left cue, from
its actual logical head mark and actual parent sign read.
The two m-pairs are physical and the final marker is one paid
selective guide write. Positive starts at physical low,
negative starts at physical high. -/
theorem texActualMovingOrientedChildLeftAuthorsMaterial {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k) (reverse : Bool)
    (low high : Fin a→Bool) (c : Configuration 2 a (TexEpochRecordGuideSize r*b))
    (entry : c.state=0) (m : Nat) (mp : 0<m)
    (chart : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤2*m,ownsB (texActualDetectorCaptureAddress (!reverse) c.headB i))
    (grant : writesB (texActualDetectorCaptureAddress (!reverse) c.headB (2*m))) :
    let dir := texActualDetectorCaptureMotion (!reverse)
    let pair := signedRulerSweepPair low high dir .stay true false
    let walk := phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4)
    let mark := texOriginalActualShiftRetainedCueRows (a:=a) D hg lane true
    let T := phaseSpliceTable walk mark (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin 2)
    let R := run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)))
    let paid := m+m+(m+m)+1
    let y := R paid
    let target := texActualDetectorCaptureAddress (!reverse) c.headB (2*m)
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 8 (1:Fin 2)) ∧ y.state=phaseSpliceNewMode 8 (1:Fin 2) ∧
    y.headA=c.headA ∧ y.headB=target ∧ y.tapeA=c.tapeA ∧
    texEpochLaneGuideRead D hg (y.tapeB target) lane.castSucc=true ∧
    (∀ z,z≠target→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro dir pair walk mark T R paid y target
  let d := m+m+(m+m)
  let seed := phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)
  have path := texActualMovingOrientedChildLeftWalkMaterial low high reverse c entry m mp chart ownsA ownsB leaseA leaseB
  let x : Configuration 2 a (TexEpochRecordGuideSize r*b) := ⟨0,c.tapeA,c.tapeB,c.headA,target⟩
  have park : ownsA c.headA := by simpa using leaseA 0 mp
  obtain ⟨mode,aa,bb,ta,here,outside,other,leftHeld,rawHeld,visits,_⟩ :=
    texOriginalActualShiftRetainedCuePaid D hg lane true x rfl ownsA ownsB writesB park (leaseB _ le_rfl) grant
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst walk mark (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin 2) seed d
    (congrArg Configuration.state path.2.1) path.1
  have preR (t : Nat) (ht : t≤d) : R t=phaseSpliceOldCfg 2 (run walk seed t) := pre t ht
  have inlet : phaseSpliceView (0:Fin 2) (run walk seed d)=x := by rw [path.2.1]; rfl
  have endExact : y=phaseSpliceNewCfg 8 (run mark x 1) := by
    have h := post 0; rw [inlet] at h; exact h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht eq
    rw [preR t (by dsimp [paid,d] at *; omega)] at eq
    have v := congrArg Fin.val eq
    change (run walk seed t).state.val=9 at v
    have bound := (run walk seed t).state.isLt
    omega
  · rw [endExact]; exact congrArg (phaseSpliceNewMode 8) mode
  · rw [endExact]; exact aa
  · rw [endExact]; exact bb
  · rw [endExact]; exact ta
  · rw [endExact]; exact here
  · intro z hz; rw [endExact]; exact outside z hz
  · intro z j hj; rw [endExact]; exact other z j hj
  · intro z; rw [endExact]; exact leftHeld z
  · intro z; rw [endExact]; exact rawHeld z
  · intro t ht
    by_cases earlier : t≤d
    · rw [preR t earlier]; exact path.2.2 t earlier
    · have eq : t=paid := by dsimp [paid,d] at *; omega
      rw [eq,show R paid=y from rfl,endExact]
      exact visits 1 le_rfl

end TwoTapes.Physical.Preparation
