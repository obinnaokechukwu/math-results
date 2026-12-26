module
public import WindowTexActualFirstIngressChoicePrefixMountedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The paid actual positive choice is already state 2 of the
three-row selector. The very next tick executes positive bank row 0
on the same physical tapes. The later zero handoff cannot fire in
this disjoint positive bank, even if its local state is 1. -/
theorem texActualFirstIngressPositiveFromPaidChoiceMaterial {k a b : Nat}
    (C : TexActualR6FirstDirectFixedBanksMaterial k a b)
    (y : Configuration 3 a b) (selected : y.state=2) :
    let n:=texActualR6FirstDirectStageModeCountMaterial k
    let full:=texActualR6FirstDirectFixedIngressTableMaterial C
    let old:=phaseSpliceOldCfg 35 (phaseSpliceNewCfg n y)
    let seed:=phaseSpliceView (0:Fin 35) y
    ∀ i, run full (phaseSpliceOldCfg 13 old) (i+1)=
      phaseSpliceOldCfg 13 (phaseSpliceNewCfg (n+3) (run C.positive seed (i+1))) := by
  intro n full old seed i
  let stageDone:=phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k)))
  let Q:=phaseSpliceTable C.stage C.choose stageDone (0:Fin 3)
  let gate:=phaseSpliceNewMode n (2:Fin 3)
  let entry:=phaseSpliceNewCfg n y
  let P:=phaseSpliceTable Q C.positive gate (0:Fin 35)
  let zeroGate:=phaseSpliceOldMode 35 (phaseSpliceNewMode n (1:Fin 3))
  have hit : (run Q entry 0).state=gate := by
    change phaseSpliceNewMode n y.state=gate
    exact congrArg (phaseSpliceNewMode n) selected
  have tail := (runPhaseSpliceAtFirst Q C.positive gate (0:Fin 35) entry 0 hit
    (fun t h=>by omega)).2
  have seedEq : phaseSpliceView (0:Fin 35) (run Q entry 0)=seed := rfl
  have positiveRun (j : Nat) : run P old (j+1)=phaseSpliceNewCfg (n+3) (run C.positive seed (j+1)) := by
    have h:=tail j
    rw [Nat.zero_add,seedEq] at h
    exact h
  have avoids (t : Nat) : (run P old t).state≠zeroGate := by
    by_cases hz:t=0
    · subst t
      intro bad
      have h:=congrArg Fin.val bad
      change n+y.state.val=n+1 at h
      rw [selected] at h
      change n+2=n+1 at h
      omega
    · let j:=t-1
      have time:j+1=t := by dsimp [j]; omega
      have eq : run P old t=phaseSpliceNewCfg (n+3) (run C.positive seed (j+1)) :=
        (congrArg (run P old) time.symm).trans (positiveRun j)
      rw [eq]
      intro bad
      have h:=congrArg Fin.val bad
      change n+3+(run C.positive seed (j+1)).state.val=n+1 at h
      omega
  have keep : run full (phaseSpliceOldCfg 13 old) (i+1)=phaseSpliceOldCfg 13 (run P old (i+1)) :=
    texActualFirstIngressOldSpliceBeforeCutMaterial P C.zero zeroGate (0:Fin 13) old (i+1)
      (fun t _=>avoids t) (i+1) le_rfl
  exact keep.trans (congrArg (phaseSpliceOldCfg 13) (positiveRun i))

/-- The paid actual zero choice is already state 1. The outer
literal zero-bank splice consumes that exact gate itself; it does
not execute any positive row or spend a new dispatch transition. -/
theorem texActualFirstIngressZeroFromPaidChoiceMaterial {k a b : Nat}
    (C : TexActualR6FirstDirectFixedBanksMaterial k a b)
    (y : Configuration 3 a b) (selected : y.state=1) :
    let n:=texActualR6FirstDirectStageModeCountMaterial k
    let full:=texActualR6FirstDirectFixedIngressTableMaterial C
    let old:=phaseSpliceOldCfg 35 (phaseSpliceNewCfg n y)
    let seed:=phaseSpliceView (0:Fin 13) y
    ∀ i, run full (phaseSpliceOldCfg 13 old) (i+1)=
      phaseSpliceNewCfg ((n+3)+35) (run C.zero seed (i+1)) := by
  intro n full old seed i
  let stageDone:=phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k)))
  let read:=phaseSpliceTable C.stage C.choose stageDone (0:Fin 3)
  let pos:=phaseSpliceTable read C.positive (phaseSpliceNewMode n (2:Fin 3)) (0:Fin 35)
  let zeroGate:=phaseSpliceOldMode 35 (phaseSpliceNewMode n (1:Fin 3))
  have hit : (run pos old 0).state=zeroGate := by
    change phaseSpliceOldMode 35 (phaseSpliceNewMode n y.state)=zeroGate
    exact congrArg (fun q=>phaseSpliceOldMode 35 (phaseSpliceNewMode n q)) selected
  have seedEq : phaseSpliceView (0:Fin 13) (run pos old 0)=seed := rfl
  have h := (runPhaseSpliceAtFirst pos C.zero zeroGate (0:Fin 13) old 0 hit
    (fun t h=>by omega)).2 i
  rw [Nat.zero_add,seedEq] at h
  exact h

end TwoTapes.Physical.Preparation
