module
public import WindowTexOriginalHierarchyPhysicalRigClockedMaterial
public import WindowTexOriginalHierarchyPhysicalInputClockReadyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- The ordinary decider D has exactly 26 tapes. Input is
tape 0. The physical clock constructor uses 1..12 and that
input; its paid clock remains on tape 12. The fixed interpreter
uses independent 13..24, input 0, prefix count 25, and that
existing clock 12. These charts are literal finite maps. -/
def texHierarchyPhysicalDiagonalClockPutMaterial (i : Fin 13):Fin 26 :=
  if i=12 then 0 else ⟨i.val+1,by omega⟩

def texHierarchyPhysicalDiagonalClockGetMaterial (i : Fin 26):Option (Fin 13) :=
  if i=0 then some 12 else if h:i.val≤12 then some ⟨i.val-1,by omega⟩ else none

theorem texHierarchyPhysicalDiagonalClockChartMaterial :
    ∀ i,texHierarchyPhysicalDiagonalClockGetMaterial (texHierarchyPhysicalDiagonalClockPutMaterial i)=some i:=by decide

def texHierarchyPhysicalDiagonalRigPutMaterial (i : Fin 15):Fin 26 :=
  if h:i.val<12 then ⟨i.val+13,by omega⟩ else if i=12 then 0 else if i=13 then 25 else 12

def texHierarchyPhysicalDiagonalRigGetMaterial (i : Fin 26):Option (Fin 15) :=
  if i=0 then some 12 else if i=12 then some 14 else if i=25 then some 13
  else if h:13≤i.val ∧ i.val<25 then some ⟨i.val-13,by omega⟩ else none

theorem texHierarchyPhysicalDiagonalRigChartMaterial :
    ∀ i,texHierarchyPhysicalDiagonalRigGetMaterial (texHierarchyPhysicalDiagonalRigPutMaterial i)=some i:=by decide

abbrev TexHierarchyPhysicalDiagonalClockControlMaterial:=(Fin 4⊕TexHierarchyPhysicalWholeClockControlMaterial)⊕Fin 4
abbrev TexHierarchyPhysicalDiagonalPhaseControlMaterial:=TexHierarchyPhysicalDiagonalClockControlMaterial⊕(TexHierarchyPhysicalRigUniversalControlMaterial⊕Bool)

def texHierarchyPhysicalDiagonalClockBankMaterial :=
  texHierarchyPhysicalIndexedLiftTableMaterial texHierarchyPhysicalDiagonalClockPutMaterial texHierarchyPhysicalDiagonalClockGetMaterial
    texHierarchyPhysicalInputClockReadyTableMaterial

def texHierarchyPhysicalDiagonalRigBankMaterial :=
  texHierarchyPhysicalIndexedLiftTableMaterial texHierarchyPhysicalDiagonalRigPutMaterial texHierarchyPhysicalDiagonalRigGetMaterial
    texHierarchyPhysicalRigClockedTableMaterial

def texHierarchyPhysicalDiagonalClockGateMaterial (q : TexHierarchyPhysicalDiagonalClockControlMaterial):
    Option (TexHierarchyPhysicalRigUniversalControlMaterial⊕Bool):=
  match q with
  | .inr j=>if j=2 then some (.inl texHierarchyPhysicalRigColdModeMaterial) else none
  | _=>none

def texHierarchyPhysicalDiagonalPhaseTableMaterial :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalDiagonalClockBankMaterial texHierarchyPhysicalDiagonalRigBankMaterial
    texHierarchyPhysicalDiagonalClockGateMaterial

/-- Empty input is rejected by one actual read; otherwise a
stationary physical seam enters the measured clock. Exactly
the same finite control/table is used for all original inputs. -/
def texHierarchyPhysicalDiagonalTableMaterial :
    TexHierarchyOrdinaryTableMaterial 26 (Fin 2⊕TexHierarchyPhysicalDiagonalPhaseControlMaterial) (Option Bool):=
  fun q xs=>match q with
  | .inl j=>
    if j=0 then
      if xs 0=none then ⟨.inl 1,xs,fun _=>.stay⟩
      else ⟨.inr (.inl (.inl (.inl 0))),xs,fun _=>.stay⟩
    else ⟨q,xs,fun _=>.stay⟩
  | .inr st=>
    let row:=texHierarchyPhysicalDiagonalPhaseTableMaterial st xs
    ⟨.inr row.state,row.write,row.move⟩

def texHierarchyPhysicalDiagonalAnswerMaterial (q : Fin 2⊕TexHierarchyPhysicalDiagonalPhaseControlMaterial):Option Bool:=
  match q with
  | .inl j=>if j=1 then some false else none
  | .inr (.inr (.inr verdict))=>some verdict
  | _=>none

theorem texHierarchyPhysicalDiagonalPhaseReplayMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 26 TexHierarchyPhysicalDiagonalPhaseControlMaterial (Option Bool)) (t : Nat):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial) t
      (texHierarchyOrdinaryRetagMaterial Sum.inr c)=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalPhaseTableMaterial) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    let next:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalPhaseTableMaterial c
    have one : texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial
      (texHierarchyOrdinaryRetagMaterial Sum.inr c)=texHierarchyOrdinaryRetagMaterial Sum.inr next:=rfl
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial) t
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial (texHierarchyOrdinaryRetagMaterial Sum.inr c))=_
    rw [one]
    exact ih next

end TwoTapes.Physical.Preparation
