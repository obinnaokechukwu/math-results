module
public import WindowTexOriginalHierarchyPhysicalIndexedLiftMaterial
public import WindowTexOriginalHierarchyPhysicalDescriptionReadyMaterial
public import WindowTexOriginalHierarchyPhysicalDescriptionValidatorReadyMaterial
public import WindowTexOriginalHierarchyPhysicalInputLoaderReadyMaterial
public import WindowTexOriginalHierarchyPhysicalInitialStateAuthorMaterial
public import WindowTexOriginalHierarchyPhysicalHaltAwareRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Fixed disjoint fourteen-tape interpreter initializer rig.
Tapes 0..11 are the literal measured interpreter frame,
12 is the untouched original binary input, 13 is the prefix
length scratch. These are fixed finite maps, not supplied
coordinates or runtime routing instructions. -/
def texHierarchyPhysicalRigDescriptionPutMaterial (i : Fin 4):Fin 14 :=
  if i=0 then 12 else if i=1 then 13 else if i=2 then 0 else 11

def texHierarchyPhysicalRigDescriptionGetMaterial (i : Fin 14):Option (Fin 4) :=
  if i=12 then some 0 else if i=13 then some 1 else if i=0 then some 2 else if i=11 then some 3 else none

theorem texHierarchyPhysicalRigDescriptionChartMaterial :
    ∀ i,texHierarchyPhysicalRigDescriptionGetMaterial (texHierarchyPhysicalRigDescriptionPutMaterial i)=some i:=by decide

def texHierarchyPhysicalRigValidatorPutMaterial (i : Fin 2):Fin 14 :=
  if i=0 then 0 else 11

def texHierarchyPhysicalRigValidatorGetMaterial (i : Fin 14):Option (Fin 2) :=
  if i=0 then some 0 else if i=11 then some 1 else none

theorem texHierarchyPhysicalRigValidatorChartMaterial :
    ∀ i,texHierarchyPhysicalRigValidatorGetMaterial (texHierarchyPhysicalRigValidatorPutMaterial i)=some i:=by decide

def texHierarchyPhysicalRigLoaderPutMaterial (i : Fin 3):Fin 14 :=
  if i=0 then 12 else if i=1 then 11 else 9

def texHierarchyPhysicalRigLoaderGetMaterial (i : Fin 14):Option (Fin 3) :=
  if i=12 then some 0 else if i=11 then some 1 else if i=9 then some 2 else none

theorem texHierarchyPhysicalRigLoaderChartMaterial :
    ∀ i,texHierarchyPhysicalRigLoaderGetMaterial (texHierarchyPhysicalRigLoaderPutMaterial i)=some i:=by decide

abbrev TexHierarchyPhysicalRigDescriptionControlMaterial:=TexHierarchyPhysicalDescriptionReadyLeftControlMaterial⊕TexHierarchyPhysicalDescriptionWidthControlMaterial
abbrev TexHierarchyPhysicalRigValidateControlMaterial:=(Fin 8⊕TexHierarchyPhysicalDescriptionValidatorControlMaterial)⊕Fin 3
abbrev TexHierarchyPhysicalRigLoaderControlMaterial:=(TexHierarchyPhysicalInputBlockControlMaterial⊕Unit)⊕TexHierarchyPhysicalInputLoaderReturnControlMaterial

def texHierarchyPhysicalRigDescriptionBankMaterial :=
  texHierarchyPhysicalIndexedLiftTableMaterial texHierarchyPhysicalRigDescriptionPutMaterial texHierarchyPhysicalRigDescriptionGetMaterial texHierarchyPhysicalDescriptionReadyTableMaterial

def texHierarchyPhysicalRigValidateBankMaterial :=
  texHierarchyPhysicalIndexedLiftTableMaterial texHierarchyPhysicalRigValidatorPutMaterial texHierarchyPhysicalRigValidatorGetMaterial texHierarchyPhysicalDescriptionValidatorReadyTableMaterial

def texHierarchyPhysicalRigLoaderBankMaterial :=
  texHierarchyPhysicalIndexedLiftTableMaterial texHierarchyPhysicalRigLoaderPutMaterial texHierarchyPhysicalRigLoaderGetMaterial texHierarchyPhysicalInputLoaderReadyTableMaterial

def texHierarchyPhysicalRigDescriptionGateMaterial (q : TexHierarchyPhysicalRigDescriptionControlMaterial):Option TexHierarchyPhysicalRigValidateControlMaterial:=
  match q with
  | .inr (.inr j)=>if j=2 then some (.inl (.inl 0)) else none
  | _=>none

def texHierarchyPhysicalRigDescriptionValidatedTableMaterial :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalRigDescriptionBankMaterial texHierarchyPhysicalRigValidateBankMaterial texHierarchyPhysicalRigDescriptionGateMaterial

abbrev TexHierarchyPhysicalRigDescriptionValidatedControlMaterial:=TexHierarchyPhysicalRigDescriptionControlMaterial⊕TexHierarchyPhysicalRigValidateControlMaterial

def texHierarchyPhysicalRigValidateGateMaterial (q : TexHierarchyPhysicalRigDescriptionValidatedControlMaterial):Option TexHierarchyPhysicalRigLoaderControlMaterial:=
  match q with
  | .inr (.inr j)=>if j=2 then some (.inl (.inl (.inl 0))) else none
  | _=>none

def texHierarchyPhysicalRigInputLoadedTableMaterial :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalRigDescriptionValidatedTableMaterial texHierarchyPhysicalRigLoaderBankMaterial texHierarchyPhysicalRigValidateGateMaterial

abbrev TexHierarchyPhysicalRigInputLoadedControlMaterial:=TexHierarchyPhysicalRigDescriptionValidatedControlMaterial⊕TexHierarchyPhysicalRigLoaderControlMaterial

def texHierarchyPhysicalRigLoaderGateMaterial (q : TexHierarchyPhysicalRigInputLoadedControlMaterial):Option (Fin 5):=
  match q with
  | .inr (.inr (.inl j))=>if j=2 then some 0 else none
  | _=>none

def texHierarchyPhysicalRigInitializeTableMaterial :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalRigInputLoadedTableMaterial (texHierarchyPhysicalInitialStateTableMaterial (1:Fin 14)) texHierarchyPhysicalRigLoaderGateMaterial

abbrev TexHierarchyPhysicalRigInitializeControlMaterial:=TexHierarchyPhysicalRigInputLoadedControlMaterial⊕Fin 5

def texHierarchyPhysicalRigInitializeGateMaterial (q : TexHierarchyPhysicalRigInitializeControlMaterial):Option TexHierarchyPhysicalHaltAwareControlMaterial:=
  match q with
  | .inr j=>if j=4 then some (.inl 0) else none
  | _=>none

def texHierarchyPhysicalRigUniversalTableMaterial :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalRigInitializeTableMaterial
    (texHierarchyPhysicalPrefixLiftTableMaterial (r:=2) texHierarchyPhysicalHaltAwareTableMaterial)
    texHierarchyPhysicalRigInitializeGateMaterial

abbrev TexHierarchyPhysicalRigUniversalControlMaterial:=TexHierarchyPhysicalRigInitializeControlMaterial⊕TexHierarchyPhysicalHaltAwareControlMaterial

def texHierarchyPhysicalRigUniversalAnswerMaterial (q : TexHierarchyPhysicalRigUniversalControlMaterial):Option Bool :=
  match q with
  | .inr st=>texHierarchyPhysicalHaltAwareAnswerMaterial st
  | _=>none

end TwoTapes.Physical.Preparation
