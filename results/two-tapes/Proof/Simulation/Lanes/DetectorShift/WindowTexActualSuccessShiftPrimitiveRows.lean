module
public import WindowPhysicalReadOnlyBankAppend
public import WindowUnarySignedRulerDrive

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual two one-tick geometric transitions from the paper's successful shift:
B leaves the right parent cue leftwards; A leaves its short high rightwards.
These are freshly named literal rows, not claims of an unavailable historical
module identity. Both tape words echo on the selected row. -/
def texActualSuccessShiftLeaveBLeft {a b : Nat} : Table 2 a b :=
  fun q x y=>if q=0 then ⟨1,x,y,.stay,.left⟩ else ⟨q,x,y,.stay,.stay⟩

def texActualSuccessShiftLeaveARight {a b : Nat} : Table 2 a b :=
  fun q x y=>if q=0 then ⟨1,x,y,.right,.stay⟩ else ⟨q,x,y,.stay,.stay⟩

/-- Actual native measured A-only marked scan on its original
signed ruler, B parked. Physical length is proof data, not a
control counter. -/
theorem texOriginalActualStageASeek {a b : Nat} (mark : Fin a→Bool) (dir : Motion)
    (c : Configuration 2 a b) (entry : c.state=0) (n : Nat) (np : 0<n)
    (chart : ∀ i<n,mark (c.tapeA (signedRulerAddress c.headA dir i))=decide (i+1=n))
    (ownsA ownsB : Int→Prop) (park : ownsB c.headB)
    (lease : ∀ i<n,ownsA (signedRulerAddress c.headA dir i)) :
    ReadOnlyBankRun (signedRulerDriveTable (b:=b) mark dir .stay false) c n 1
      (signedRulerAddress c.headA dir (n-1)) c.headB ownsA ownsB := by
  obtain ⟨early,done,visit⟩ := signedRulerDriveRun mark dir .stay false c n np entry chart
    ownsA ownsB lease (fun i _=>by simpa [signedRulerAddress,Motion.delta] using park)
  refine ⟨fun t ht=>by rw [early t ht]; change (0:Fin 2)≠1; decide,?_,visit⟩
  simpa [signedRulerAddress,Motion.delta] using done


end TwoTapes.Physical.Preparation
