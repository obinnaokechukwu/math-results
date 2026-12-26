module
public import WindowTexActualSelectedEnlargedCompleteCueCoreMaterial
public import WindowTexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial
public import WindowTexActualSelectedCompleteEpochPhaseFactoryMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Choose all unused fixed fallback rows as stationary echoes.
The literal selected core overrides its genuine recursive bank
ranges. These fallback rows are not counted as executed or
used to supply an unfinished physical bank. Their total finite
definition simply closes the remaining static argument. -/
def texActualSelectedCompleteFixedCoreFallbackMaterial (extra A B : Nat):
    Fin extra→Fin A→Fin B→Instruction (0+extra) A B:=
  fun q x y=>⟨phaseSpliceNewMode 0 q,x,y,.stay,.stay⟩

/-- One exact actual enlarged recursive core, chosen solely
from the fixed finite symbol product and k,K. The legacy
control width is zero (unique empty table), and all fallback
rows not overwritten by the completed static core have the
literal stationary echo definition above. No epoch, source,
input, or measured execution enters this choice. -/
noncomputable def texActualSelectedCompleteFixedCoreChoiceMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g)
    (kPos : 0<k) (K : Nat):
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    Table (0+texActualR6CoreExtraMaterial W)
      (2*TexSelectedAllocatorFullA X.C.p (TexActualEpochBaseAMaterial X.C.perm X.C.guides))
      (TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p (UnitRulerB X.base)) :=
  let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
  let A:=2*TexSelectedAllocatorFullA X.C.p (TexActualEpochBaseAMaterial X.C.perm X.C.guides)
  let B:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p (UnitRulerB X.base)
  let hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB X.base))):=
    Nat.mul_pos (Nat.mul_pos X.B.hb (by decide)) (by decide)
  let old : Table 0 A B:=fun q=>Fin.elim0 q
  texActualSelectedEnlargedCompleteCueCoreMaterial (q:=0) (K:=K)
    X.C.hPositive X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.C.pPositive
    X.B.hB X.B.hd X.B.hh X.B.hr hs X.B.hinner X.C.D X.C.E kPos X.blank old
    (texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A B)

/-- The exact same selected finite alphabet chooses the actual
complete eight epoch banks, including the actual closing bank.
This is a single static factory, independent of all later
root-service witnesses. -/
noncomputable def texActualSelectedCompleteFixedEpochBanksChoiceMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) :=
  texActualSelectedCompleteEpochPhaseFactoryMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    X.C.EP X.C.EG X.C.D X.C.E X.last

end TwoTapes.Physical.Preparation
