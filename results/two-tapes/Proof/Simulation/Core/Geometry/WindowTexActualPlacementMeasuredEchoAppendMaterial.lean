module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- An exact measured read-only scan of an actual finite table,
with first terminal and every paid physical landing. -/
def TexActualPlacementMeasuredEcho {q a b : Nat}
    (T : Table q a b) (seed : Configuration q a b)
    (terminal : Fin q) (paid : Nat) (endB : Int)
    (ownsA ownsB : Int → Prop) : Prop :=
  (∀ t<paid, (run T seed t).state≠terminal) ∧
  run T seed paid=⟨terminal,seed.tapeA,seed.tapeB,seed.headA,endB⟩ ∧
  (∀ t≤paid, ownsA (run T seed t).headA ∧ ownsB (run T seed t).headB)

/-- Actual measured echo concatenation at the real first terminal.
The next seed is the literal selected launch on the unchanged tapes
and reached heads. The splice executes its first real row at the
following tick: there is no extra launch charge. -/
theorem texActualPlacementMeasuredEchoAppend {q r a b : Nat}
    (old : Table q a b) (next : Table r a b)
    (gate : Fin q) (launch stop : Fin r)
    (c : Configuration q a b) (d e : Nat) (ep : 0<e)
    (midB endB : Int) (ownsA ownsB : Int → Prop)
    (left : TexActualPlacementMeasuredEcho old c gate d midB ownsA ownsB)
    (right : TexActualPlacementMeasuredEcho next
      ⟨launch,c.tapeA,c.tapeB,c.headA,midB⟩ stop e endB ownsA ownsB) :
    TexActualPlacementMeasuredEcho (phaseSpliceTable old next gate launch)
      (phaseSpliceOldCfg r c) (phaseSpliceNewMode q stop) (d+e) endB ownsA ownsB := by
  obtain ⟨leftEarly,leftEnd,leftLease⟩ := left
  obtain ⟨rightEarly,rightEnd,rightLease⟩ := right
  let tailSeed : Configuration r a b := ⟨launch,c.tapeA,c.tapeB,c.headA,midB⟩
  let R := run (phaseSpliceTable old next gate launch) (phaseSpliceOldCfg r c)
  have hit : (run old c d).state=gate :=
    congrArg (fun z : Configuration q a b => z.state) leftEnd
  have seedEq : phaseSpliceView launch (run old c d)=tailSeed := by
    (rw [leftEnd]; rfl)
  have joined := runPhaseSpliceAtFirst old next gate launch c d hit leftEarly
  have before (t : Nat) (ht : t≤d) : R t=phaseSpliceOldCfg r (run old c t) :=
    joined.1 t ht
  have after (j : Nat) (hj : 0<j) : R (d+j)=phaseSpliceNewCfg q (run next tailSeed j) := by
    have eq := joined.2 (j-1)
    rw [show j-1+1=j by omega,seedEq] at eq
    exact eq
  have rightEnd' : run next tailSeed e=⟨stop,c.tapeA,c.tapeB,c.headA,endB⟩ := rightEnd
  refine ⟨?_,?_,?_⟩
  · intro t ht bad
    change (R t).state=phaseSpliceNewMode q stop at bad
    by_cases pre : t≤d
    · rw [before t pre] at bad
      have v := congrArg (fun z : Fin (q+r) => z.val) bad
      change (run old c t).state.val=q+stop.val at v
      have bound := (run old c t).state.isLt
      omega
    · let j := t-d
      have pos : 0<j := by dsimp [j]; omega
      have bound : j<e := by dsimp [j]; omega
      have clock : d+j=t := by dsimp [j]; omega
      rw [←clock,after j pos] at bad
      have v := congrArg (fun z : Fin (q+r) => z.val) bad
      change q+(run next tailSeed j).state.val=q+stop.val at v
      exact (rightEarly j bound) (Fin.ext (Nat.add_left_cancel v))
  · change R (d+e)=_
    rw [after e ep]
    exact congrArg (phaseSpliceNewCfg q) rightEnd'
  · intro t ht
    change ownsA (R t).headA ∧ ownsB (R t).headB
    by_cases pre : t≤d
    · rw [before t pre]
      exact leftLease t pre
    · let j := t-d
      have pos : 0<j := by dsimp [j]; omega
      have bound : j≤e := by dsimp [j]; omega
      have clock : d+j=t := by dsimp [j]; omega
      rw [←clock,after j pos]
      exact rightLease j bound

end TwoTapes.Physical.Preparation
