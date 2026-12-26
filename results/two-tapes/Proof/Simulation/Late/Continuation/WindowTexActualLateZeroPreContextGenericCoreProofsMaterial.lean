module
public import WindowTexActualLateZeroPreContextGenericControlDataMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

structure TexActualLateZeroPreCoreProofsMaterial (N H Q A B:Nat)
    (Mode Nonzero Covered : TexActualLateZeroPreControlDataMaterial N H Q A B→Prop) where
  data : TexActualLateZeroPreControlDataMaterial N H Q A B
  atMode4 : Mode data
  nonzero : Nonzero data
  covered : Covered data

structure TexActualLateZeroPreDependentPairMaterial (A:Type) (B:A→Type) where
  core : A
  short : B core

end TwoTapes.Physical.Preparation
