module
public import WindowTexActualSelectedCompleteFixedConcreteMovingProducerEpochMeasuredMaterial
public import WindowTexActualSelectedCompleteFixedPositiveLocalEpochFromConcreteMovingProducerMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualSelectedCompleteFixedPositiveLocalEpochMeasuredMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (K startupConstant epoch:Nat) (room:8≤K) (startupRoom:4*(k+10)+2*K+115≤startupConstant) (D0:Int)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable):
    TexActualSelectedCompleteFixedPositiveLocalEpochMaterial X hk K startupConstant epoch D0 source coins :=
  texActualSelectedCompleteFixedPositiveLocalEpochFromConcreteMovingProducerMaterial X hk K startupConstant epoch room startupRoom D0 source coins
    (texActualSelectedCompleteFixedConcreteMovingProducerEpochMeasuredMaterial X hk K startupConstant epoch room D0 source coins)

end TwoTapes.Physical.Preparation
