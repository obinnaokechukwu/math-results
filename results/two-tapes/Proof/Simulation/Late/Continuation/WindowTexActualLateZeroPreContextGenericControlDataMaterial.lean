module
public import WindowTexActualLateZeroPreContextAlphabetGeometryMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

structure TexActualLateZeroPreControlDataMaterial (N H Q A B:Nat) where
  rest : Fin N→Fin A→Fin B→Instruction H A B
  lift : Fin H→Fin Q
  S : Table Q A B
  zero : Fin Q
  returned : Fin Q

end TwoTapes.Physical.Preparation
