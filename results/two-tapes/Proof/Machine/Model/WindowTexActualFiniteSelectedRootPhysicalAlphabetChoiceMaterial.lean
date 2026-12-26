module
public import WindowTexActualFiniteRootLogicalAlphabetChoiceMaterial
public import WindowTexActualFiniteSelectedRootAAlphabetMaterial
public import WindowTexActualFiniteSelectedRootBAlphabetMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The selected physical root alphabet, factored into its complete
independent A/B positivity charts. This removes a large dependent
structure elaboration without changing any physical word or
positivity assertion of the original never-qualified draft. -/
structure TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial (k g : Nat) where
  C : TexActualFiniteRootLogicalAlphabetChoiceMaterial k g
  base : Nat
  basePositive : 0<base
  A : TexActualFiniteSelectedRootAAlphabetMaterial C.perm C.guides C.p
  B : TexActualFiniteSelectedRootBAlphabetMaterial base C.p C.h
  blank : Fin g
  last : Fin k

noncomputable def texActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial (k g : Nat)
    (kPositive : 0<k) (gPositive : 0<g):
    TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g :=by
  let C:=texActualFiniteRootLogicalAlphabetChoiceMaterial k g gPositive
  let base:=1
  have basePositive : 0<base:=by decide
  let A:=texActualFiniteSelectedRootAAlphabetMaterial C.perm C.guides C.p C.permPositive C.guidePositive C.pPositive
  let B:=texActualFiniteSelectedRootBAlphabetMaterial base C.p C.h basePositive C.pPositive C.hPositive
  exact ⟨C,base,basePositive,A,B,⟨0,gPositive⟩,⟨k-1,by omega⟩⟩

/-- The original literal zero A word, derived from the actual
A chart instead of expanding it in a huge dependent structure. -/
def TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial.coldA {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g):
    Fin (2*TexSelectedAllocatorFullA X.C.p (TexActualEpochBaseAMaterial X.C.perm X.C.guides)):=
  ⟨0,X.A.fullA⟩

/-- The original literal zero B word, with the master ruler and
independent outer record-guide alphabet still included. -/
def TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial.coldB {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g):
    Fin (TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p (UnitRulerB X.base)):=
  ⟨0,X.B.fullB⟩

end TwoTapes.Physical.Preparation
