module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fixed compile-time initial ingress sizes: actual mirror read,
original all-lane staged record, one actual short-high selector,
positive code1 branch35 and zero code1 branch13. No recursive
state or alphabet creation. -/
abbrev texActualR6FirstDirectStageModeCountMaterial (k : Nat) := 2+(15+(11*k+1))
abbrev texActualR6FirstDirectIngressModeCountMaterial (k : Nat) :=
  (((texActualR6FirstDirectStageModeCountMaterial k+3)+35)+13)

structure TexActualR6FirstDirectFixedBanksMaterial (k a b : Nat) where
  stage : Table (texActualR6FirstDirectStageModeCountMaterial k) a b
  choose : Table 3 a b
  positive : Table 35 a b
  zero : Table 13 a b

/-- Both actual first-call branches are allocated once. Their actual
early terminal controls 1/2 arise from the physical A short-high
classifier, never an arithmetic input to the fixed table. -/
def texActualR6FirstDirectFixedIngressTableMaterial {k a b : Nat}
    (C : TexActualR6FirstDirectFixedBanksMaterial k a b) :
    Table (texActualR6FirstDirectIngressModeCountMaterial k) a b :=
  let stageDone:=phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k)))
  let read:=phaseSpliceTable C.stage C.choose stageDone (0:Fin 3)
  let pos:=phaseSpliceTable read C.positive (phaseSpliceNewMode (texActualR6FirstDirectStageModeCountMaterial k) (2:Fin 3)) (0:Fin 35)
  phaseSpliceTable pos C.zero
    (phaseSpliceOldMode 35 (phaseSpliceNewMode (texActualR6FirstDirectStageModeCountMaterial k) (1:Fin 3))) (0:Fin 13)

def texActualR6FirstDirectPositiveTerminalMaterial (k : Nat) : Fin (texActualR6FirstDirectIngressModeCountMaterial k) :=
  phaseSpliceOldMode 13 (phaseSpliceNewMode (texActualR6FirstDirectStageModeCountMaterial k+3)
    (phaseSpliceNewMode 25 (phaseSpliceNewMode 2 (7:Fin 8))))

def texActualR6FirstDirectZeroTerminalMaterial (k : Nat) : Fin (texActualR6FirstDirectIngressModeCountMaterial k) :=
  phaseSpliceNewMode ((texActualR6FirstDirectStageModeCountMaterial k+3)+35) (phaseSpliceNewMode 10 (2:Fin 3))

theorem texActualR6FirstDirectTerminalsDifferentMaterial (k : Nat) :
    texActualR6FirstDirectPositiveTerminalMaterial k≠texActualR6FirstDirectZeroTerminalMaterial k := by
  intro eq
  have v:=congrArg Fin.val eq
  change texActualR6FirstDirectStageModeCountMaterial k+3+(25+(2+7))=
    texActualR6FirstDirectStageModeCountMaterial k+3+35+(10+2) at v
  omega

/-- The existing exact producing-row retag maps real prepared positive
to the native positive dispatcher and true zero directly to the unit
interception, with all writes/motions unchanged. -/
def texActualR6FirstDirectIngressExitMaterial {q : Nat} (k : Nat) (prepared zero : Fin q) :
    Fin (texActualR6FirstDirectIngressModeCountMaterial k)→Option (Fin q) :=
  fun i=>if i=texActualR6FirstDirectPositiveTerminalMaterial k then some prepared
    else if i=texActualR6FirstDirectZeroTerminalMaterial k then some zero else none


/-- Original actual four-bank ingress count, not the obsolete Fin58
description. The two distinct source branches are both allocated. -/
theorem texActualR6FirstDirectIngressCountExactMaterial (k : Nat) :
    texActualR6FirstDirectIngressModeCountMaterial k = 69+11*k := by
  unfold texActualR6FirstDirectIngressModeCountMaterial texActualR6FirstDirectStageModeCountMaterial
  omega

theorem texActualR6FirstDirectActualExitMapMaterial {q : Nat} (k : Nat)
    (prepared zero : Fin q) :
    texActualR6FirstDirectIngressExitMaterial k prepared zero
       (texActualR6FirstDirectPositiveTerminalMaterial k)=some prepared ∧
    texActualR6FirstDirectIngressExitMaterial k prepared zero
       (texActualR6FirstDirectZeroTerminalMaterial k)=some zero := by
  have apart := texActualR6FirstDirectTerminalsDifferentMaterial k
  constructor
  · simp [texActualR6FirstDirectIngressExitMaterial]
  · simp [texActualR6FirstDirectIngressExitMaterial,Ne.symm apart]

end TwoTapes.Physical.Preparation
