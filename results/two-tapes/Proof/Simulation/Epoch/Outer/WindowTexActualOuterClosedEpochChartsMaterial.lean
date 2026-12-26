module
public import WindowTexActualRootNextEpochCentersMaterial
public import TwoTapes.Schedule
public import TwoTapes.Physical

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- At an actually reached closed epoch, retain the exact root
homes and logical permanent contents needed by the next
specific initializer. The physical master word is still the
completed size 2^s, and the raw header is still exponent s.
The next initializer, not this invariant, doubles both. -/
structure TexActualOuterClosedEpochChartsMaterial {q a b k g : Nat}
    (readA : Fin a→Fin k→Fin g×Bool)
    (low high token first last : Fin b→Bool)
    (growEntry : Fin q) (D0 : Int) (s : Nat) (c : Configuration q a b)
    (logical : TexActualVirtualRecordMaterial k g) : Prop where
  mode : c.state=growEntry
  aHome : c.headA=0
  bHome : c.headB=D0
  permanent : ∀ z j,readA (c.tapeA z) j=(logical.data j z,decide (z=logical.head j))
  nextLo : ∀ j,-Int.ofNat (2^(s+1)-1)≤logical.head j
  nextHi : ∀ j,logical.head j≤Int.ofNat (2^(s+1)-1)
  master : ∀ i<2^s,let w:=c.tapeB (D0+Int.ofNat i);low w=decide (i=0)∧high w=decide (i+1=2^s)
  header : ∀ i,0<i → i≤s → let w:=c.tapeB (D0-Int.ofNat i);token w=true∧first w=decide (i=s)∧last w=decide (i=1)
  empty : s=0 → token (c.tapeB (D0-1))=false

/-- The next actual chart comes from the same virtual run and
the actual measured close fields, with no guessed next centers.
The original input head bounds are advanced by the native
source-driven head envelope. -/
theorem texActualOuterClosedEpochChartsFromMeasuredCloseMaterial {q a b k g : Nat}
    (readA : Fin a→Fin k→Fin g×Bool)
    (low high token first last : Fin b→Bool)
    (growEntry : Fin q) (D0 : Int) (s : Nat) (c : Configuration q a b)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (input output : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g))
    (actual : texActualVirtualRun source (2^s) (epochTotal s) input=some (output,reports))
    (oldLo : ∀ j,-Int.ofNat (2^s-1)≤input.head j) (oldHi : ∀ j,input.head j≤Int.ofNat (2^s-1))
    (mode : c.state=growEntry) (aHome : c.headA=0) (bHome : c.headB=D0)
    (permanent : ∀ z j,readA (c.tapeA z) j=(output.data j z,decide (z=output.head j)))
    (master : ∀ i<2^s,let w:=c.tapeB (D0+Int.ofNat i);low w=decide (i=0)∧high w=decide (i+1=2^s))
    (header : ∀ i,0<i → i≤s → let w:=c.tapeB (D0-Int.ofNat i);token w=true∧first w=decide (i=s)∧last w=decide (i=1))
    (empty : s=0 → token (c.tapeB (D0-1))=false) :
    TexActualOuterClosedEpochChartsMaterial readA low high token first last growEntry D0 s c output :=by
  have pos : 0<2^s:=Nat.pow_pos (by decide)
  obtain ⟨nextLo,nextHi⟩:=texActualRootNextEpochCentersMaterial source (2^s) (epochTotal s)
    input output reports pos actual oldLo oldHi
  have scale : 2*2^s=2^(s+1):=by rw [Nat.pow_succ,Nat.mul_comm]
  rw [scale] at nextLo nextHi
  exact ⟨mode,aHome,bHome,permanent,nextLo,nextHi,master,header,empty⟩

end TwoTapes.Physical.Preparation
