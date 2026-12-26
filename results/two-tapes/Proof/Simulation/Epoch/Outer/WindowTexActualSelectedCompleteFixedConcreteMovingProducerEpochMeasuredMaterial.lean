module
public import WindowTexActualSelectedCompleteFixedPositiveLocalEpochFromConcreteMovingProducerMaterial
public import WindowTexActualSelectedCompleteFixedConcreteMovingAdvanceMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualSelectedCompleteFixedConcreteMovingProducerEpochMeasuredMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (K startupConstant epoch:Nat) (room:8≤K) (D0:Int)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable):
    TexActualSelectedCompleteFixedConcreteMovingProducerEpochMaterial X hk K startupConstant epoch room D0 source coins :=by
  unfold TexActualSelectedCompleteFixedConcreteMovingProducerEpochMaterial
  intro arena writesA writesB epochStart price a b A BSize W pos close Q P raw base U V read marked token first last recordLeft
    lift zero entry returned high permanentA stationaryB recordEnd contract s positive row A1 Bp c logical ctrl ordinal coin cursor latch
    localA localB ih input _endChart _leftChart
  exact texActualSelectedCompleteFixedConcreteMovingAdvanceMeasuredMaterial (K:=K) X hk source coins s epochStart row startupConstant
    positive room A1 Bp logical ordinal coin cursor latch localA localB writesA writesB c input
    (fun _ h=>h) (fun _ h=>h) (fun t row ht Ac Bchild cc lg virt o co cur lat=>ih t ht row Ac Bchild cc lg virt o co cur lat)

end TwoTapes.Physical.Preparation
