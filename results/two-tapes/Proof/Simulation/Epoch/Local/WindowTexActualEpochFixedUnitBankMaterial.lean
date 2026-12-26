module
public import WindowTexUnitFiveRecordRoundRows
public import WindowTexUnitSplitOriginalControl
public import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- The actual existing unit reader keeps 10 phase labels and five
physical B words, plus its actual returned mode. This current finite control bank uses Mathlib's explicit base-b
five-word enumeration. It is a genuine new bank installation, not
a claim of byte or numbering identity to the unavailable historical
tuple encoder; the bank tags remain disjoint from the old table. -/
def texActualEpochUnitStateEquivMaterial (b : Nat) : TexUnitRecordState b ≃ Fin (10*b^5+1) :=
  let one : Unit ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun i => Subsingleton.elim _ i }
  (Equiv.sumCongr
    ((Equiv.prodCongr (Equiv.refl (Fin 10)) (finFunctionFinEquiv (m:=b) (n:=5))).trans finProdFinEquiv)
    one).trans finSumFinEquiv

theorem texActualEpochUnitReadStateMaterial {b : Nat} (i : Fin 5) (mem : Fin 5→Fin b) :
    (texActualEpochUnitStateEquivMaterial b).symm
      (texUnitReadMode (texActualEpochUnitStateEquivMaterial b) i mem)=
    Sum.inl (⟨i.val,by have h:=i.isLt;omega⟩,mem) := by
  exact (texActualEpochUnitStateEquivMaterial b).symm_apply_apply _


/-- The original source, not the simulator, holds arbitrary virtual
finite control. Old physical frame modes and all parent records are
already explicit in the common table/tapes, so the extra unit
virtual marker may be the single finite state. Its unreachable
local old-mode fallback is a concrete echo and never asks for input
or a coin. Actual final write reembeds in the outer original return
mode before any fallback row can run. -/
def texActualEpochFixedUnitOldFallbackMaterial {u a b k g : Nat} :
    OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState u 1 k g)
      (TexTwoTapeOriginalWord a b) (Fin g) where
  asks := fun _ _=>false
  workTick := fun st xs _=>⟨st,xs,fun _=>.stay,none⟩
  accept := fun st _=>st

def texActualEpochFixedUnitVirtualNextMaterial {b k g : Nat}
    (_ : Fin 1) (_ : OriginalPaperParallelAction k (Fin g)) (_ : Fin 5→Fin b) : Fin 1 := 0

def texActualEpochFixedUnitReturnModeMaterial {b u : Nat} (E : TexUnitRecordState b≃Fin u)
    (_ : Fin 1) : Fin u := texUnitReturned E

def texActualEpochFixedUnitDummyMaterial {k g : Nat} (blank : Fin g) : TexUnitExternalCommand k g :=
  fun _=>(blank,.stay)

/-- A single fixed local physical five-record bank, with dummy
initial memory overwritten by the five actual paid reads. The
actual existing read/report/accept/write controller is unchanged. -/
def texActualEpochFixedUnitBankMaterial {a b k g : Nat}
    (blank : Fin g) (symbol : Fin b→Fin k→Fin g)
    (putRecord : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b) :
    OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl (10*b^5+1) 1 k g)
      (TexTwoTapeOriginalWord a b) (Fin g) :=
  let E := texActualEpochUnitStateEquivMaterial b
  let base := texUnitOriginalPreProgramReturn E symbol putRecord texActualEpochFixedUnitOldFallbackMaterial
    texActualEpochFixedUnitVirtualNextMaterial (texActualEpochFixedUnitReturnModeMaterial E)
  texUnitMountedPreProgram E symbol putRecord (texActualEpochFixedUnitDummyMaterial blank) base

def texActualEpochFixedUnitLaunchMaterial {b : Nat} (blankWord : Fin b) : Fin (10*b^5+1) :=
  texUnitReadMode (texActualEpochUnitStateEquivMaterial b) 0 (fun _=>blankWord)

/-- Literal finite reembedding of the only local terminal family.
There is no extra virtual-state tape, pointer or input history. -/
theorem texActualEpochFixedUnitReturnReembedsMaterial {q b k g : Nat} (ret : Fin q) :
    texUnitSplitReembed (u:=10*b^5+1) (v:=1) (k:=k) (g:=g) ret
      (.inr (.old (texActualEpochFixedUnitReturnModeMaterial (texActualEpochUnitStateEquivMaterial b) 0) 0))= .inl (ret,0) := rfl


end TwoTapes.Physical.Preparation
