module
public import WindowTexActualTreeEndpointMaterial
public import UpperPhysicalClockTreeActualFailureObservation
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact separation of consecutive child intervals from the original
measured parent and child clock recurrences. The two intervening ticks
are the actual return opcode, not an estimated local cost. -/
theorem texActualMeasuredChildClockSeam
    (beginAt opening : Nat) (parentAt childAt prePaid childPaid postPaid : Nat→Nat)
    (j : Nat)
    (parentStep : parentAt (j+1)=parentAt j+prePaid j+2+postPaid j)
    (childStep : childAt (j+1)=childAt j+childPaid j) :
    beginAt+opening+parentAt (j+1)+childAt (j+1)+prePaid (j+1)=
      (beginAt+opening+parentAt j+childAt j+prePaid j+childPaid j)+2+postPaid j+prePaid (j+1) := by
  omega

/-- Mathematical material of the original measured-edge certificate.
The paid durations and ordered dates are taken from the actual child
edge data by its original caller. The exact child clock telescope and
root local bill produce one real exponent invoice with the same tagged
failure observation on that very tree. This lemma does not construct
the physical child executions, their dates, or a detector outcome. -/
theorem texActualMeasuredForkCertificate
    {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (s row epochStart C beginAt stopAt opening closing : Nat) (failed : Bool)
    (parentAt childAt prePaid childPaid : Nat→Nat)
    (childZero : childAt 0=0)
    (childStep : ∀ j,j<arity s→childAt (j+1)=childAt j+childPaid j)
    (kids : Fin (arity s)→ClockTree) (positive : 0<s)
    (beginChild : ∀ j : Fin (arity s),
      texActualTreeBegin (kids j)=beginAt+opening+parentAt j.val+childAt j.val+prePaid j.val)
    (stopChild : ∀ j : Fin (arity s),
      texActualTreeStop (kids j)=beginAt+opening+parentAt j.val+childAt j.val+prePaid j.val+childPaid j.val)
    (childCert : ∀ j : Fin (arity s),ClockTree.TexActualExponentCertificate source epochStart C
      (s-decrement s) (row*arity s+j.val) (kids j))
    (exactClock : stopAt=beginAt+opening+parentAt (arity s)+childAt (arity s)+closing)
    (parentBound : opening+parentAt (arity s)+closing≤C*(2^s+if failed then arity s*2^s else 0))
    (failureGap : failed=true→TexOriginalPhysicalNodeGap source epochStart s row) :
    ClockTree.TexActualExponentCertificate source epochStart C s row
      (.fork beginAt stopAt (2^s) (arity s) failed kids) := by
  let paid (j : Nat) : Nat := if hj : j<arity s then (kids ⟨j,hj⟩).elapsed else 0
  have exactChild (j : Nat) (hj : j<arity s) : paid j=childPaid j := by
    change (if h : j<arity s then (kids ⟨j,h⟩).elapsed else 0)=childPaid j
    rw [dite_eq_left hj,texActualTreeElapsedAbsolute,stopChild,beginChild]
    change (beginAt+opening+parentAt j+childAt j+prePaid j+childPaid j)-
      (beginAt+opening+parentAt j+childAt j+prePaid j)=childPaid j
    omega
  have exactPrefix : ∀ n≤arity s,childAt n=clockSum paid n := by
    intro n
    induction n with
    | zero =>
      intro _bound
      exact childZero
    | succ n ih =>
      intro bound
      have live : n<arity s := by omega
      rw [childStep n live,ih (by omega),clockSum,exactChild n live]
  have exactChildren := exactPrefix (arity s) (Nat.le_refl _)
  have localClock : stopAt-beginAt≤clockSum paid (arity s)+C*(2^s+if failed then arity s*2^s else 0) := by
    omega
  refine ⟨?_,?_⟩
  · exact ClockTree.TexExponentInvoice.positive s beginAt stopAt failed kids positive localClock
      (fun j=>(childCert j).invoice)
  · exact ClockTree.TexFailureObservation.positive s row beginAt stopAt failed kids positive failureGap
      (fun j=>(childCert j).failure)

end TwoTapes.Physical.Preparation
