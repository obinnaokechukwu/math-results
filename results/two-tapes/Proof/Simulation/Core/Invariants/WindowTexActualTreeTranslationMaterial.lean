module
public import WindowTexActualTreeEndpointMaterial
public import UpperPhysicalClockTreeActualFailureObservation
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Schedule TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Rebase one genuinely measured relative physical child tree onto
the actual absolute starting tick of that same child. Every node's
clock is translated equally; no source interval, failed flag,
child count, or elapsed duration is changed. -/
def texActualTreeShift (offset:Nat) : ClockTree→ClockTree
  | .leaf u v=>.leaf (offset+u) (offset+v)
  | .fork u v length arity failed kids=>.fork (offset+u) (offset+v) length arity failed
      (fun j=>texActualTreeShift offset (kids j))

theorem texActualTreeShiftBegin (offset:Nat)(tree:ClockTree):
    texActualTreeBegin (texActualTreeShift offset tree)=offset+texActualTreeBegin tree:=by
  cases tree <;> rfl

theorem texActualTreeShiftStop (offset:Nat)(tree:ClockTree):
    texActualTreeStop (texActualTreeShift offset tree)=offset+texActualTreeStop tree:=by
  cases tree <;> rfl

theorem texActualTreeShiftElapsed (offset:Nat)(tree:ClockTree):
    (texActualTreeShift offset tree).elapsed=tree.elapsed:=by
  rw [texActualTreeElapsedAbsolute,texActualTreeShiftBegin,texActualTreeShiftStop,texActualTreeElapsedAbsolute]
  omega

theorem texActualTreeShiftInvoice {C exponent:Nat}{tree:ClockTree}
    (offset:Nat)(actual:ClockTree.TexExponentInvoice C exponent tree):
    ClockTree.TexExponentInvoice C exponent (texActualTreeShift offset tree):=by
  induction actual with
  | unit u v bill=>
    exact ClockTree.TexExponentInvoice.unit (offset+u) (offset+v) (by omega)
  | positive s u v failed kids sPos localClock recur ih=>
    have time:(offset+v)-(offset+u)=v-u:=by omega
    apply ClockTree.TexExponentInvoice.positive s (offset+u) (offset+v) failed
      (fun j=>texActualTreeShift offset (kids j)) sPos
    · rw [time]
      simpa only [texActualTreeShiftElapsed] using localClock
    · intro j
      exact ih j

theorem texActualTreeShiftFailure {k g:Nat}{source:CommandSchedule (OriginalPaperParallelAction k (Fin g))}
    {epochStart exponent row:Nat}{tree:ClockTree}(offset:Nat)
    (actual:ClockTree.TexFailureObservation source epochStart exponent row tree):
    ClockTree.TexFailureObservation source epochStart exponent row (texActualTreeShift offset tree):=by
  induction actual with
  | unit row u v=>exact ClockTree.TexFailureObservation.unit row (offset+u) (offset+v)
  | positive exponent row u v failed kids positive gap child ih=>
    exact ClockTree.TexFailureObservation.positive exponent row (offset+u) (offset+v) failed
      (fun j=>texActualTreeShift offset (kids j)) positive gap (fun j=>ih j)

theorem texActualTreeShiftCertificate {k g:Nat}{source:CommandSchedule (OriginalPaperParallelAction k (Fin g))}
    {epochStart C exponent row:Nat}{tree:ClockTree}(offset:Nat)
    (actual:ClockTree.TexActualExponentCertificate source epochStart C exponent row tree):
    ClockTree.TexActualExponentCertificate source epochStart C exponent row (texActualTreeShift offset tree):=
  ⟨texActualTreeShiftInvoice offset actual.invoice,texActualTreeShiftFailure offset actual.failure⟩

end TwoTapes.Physical.Preparation
