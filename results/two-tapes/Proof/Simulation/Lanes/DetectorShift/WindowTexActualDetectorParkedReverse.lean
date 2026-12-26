module
public import WindowGeneralTaggedSeek
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual reverse tagged seek returns to its genuine high-wall
marker after exactly the measured distance and one real read tick.
A stays parked and both tapes retain their complete physical words. -/
theorem texActualDetectorParkedBReverse {a b : Nat}
    (mark : Fin b → Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (target : Int) (left : target≤c.headB)
    (chart : ∀ z,target≤z → z≤c.headB → mark (c.tapeB z)=decide (z=target))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ z,target≤z → z≤c.headB → ownsB z) :
    ReadOnlyBankRun (taggedSeekTable .b .reverse (fun _ : Fin a=>false) mark)
      c ((c.headB-target).toNat+1) 1 c.headA target ownsA ownsB := by
  let span := (c.headB-target).toNat
  let paid := span+1
  have cast : (span:Int)=c.headB-target := Int.toNat_of_nonneg (by omega)
  have markers (i : Nat) (hi : i<paid) :
      seekSees .b (fun _ : Fin a=>false) mark
        (c.tapeA (SeekSide.b.aColumn .reverse c.headA i))
        (c.tapeB (SeekSide.b.bColumn .reverse c.headB i))=decide (i+1=paid) := by
    change mark (c.tapeB (c.headB-Int.ofNat i))=_
    have lo : target≤c.headB-Int.ofNat i := by
      change target≤c.headB-(i:Int)
      dsimp [paid] at hi
      omega
    have up : c.headB-Int.ofNat i≤c.headB := by
      change c.headB-(i:Int)≤c.headB
      omega
    rw [chart _ lo up]
    apply decide_eq_decide.mpr
    change c.headB-(i:Int)=target ↔ i+1=paid
    dsimp [paid]
    omega
  obtain ⟨trace,early,hit⟩ := runTaggedSeek .b .reverse (fun _ : Fin a=>false) mark
    c paid (Nat.succ_pos _) entry markers ownsA ownsB
      (fun _ _=>park) (fun i hi=>by
        change ownsB (c.headB-Int.ofNat i)
        apply lease
        · change target≤c.headB-(i:Int)
          dsimp [paid] at hi
          omega
        · change c.headB-(i:Int)≤c.headB
          omega)
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [early t ht]
    decide
  · let z := run (taggedSeekTable .b .reverse (fun _ : Fin a=>false) mark) c paid
    obtain ⟨_,aa,bb,ta,tb,_,_⟩:=trace paid le_rfl
    have aHead : z.headA=c.headA := aa
    have bHead : z.headB=target := by
      change z.headB=c.headB-Int.ofNat (min paid (paid-1)) at bb
      have idx : min paid (paid-1)=span := by dsimp [paid]; omega
      rw [idx] at bb
      change z.headB=c.headB-(span:Int) at bb
      omega
    change z=_
    calc
      z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := by cases z; rfl
      _=⟨1,c.tapeA,c.tapeB,c.headA,target⟩ := by
        rw [show z.state=1 from hit,show z.tapeA=c.tapeA from ta,
          show z.tapeB=c.tapeB from tb,aHead,bHead]
  · intro t ht
    exact (trace t ht).2.2.2.2.2

end TwoTapes.Physical.Preparation
