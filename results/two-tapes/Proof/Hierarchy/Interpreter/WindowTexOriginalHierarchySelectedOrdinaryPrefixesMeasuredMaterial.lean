module
public import WindowTexOriginalHierarchySelectedOrdinaryPrefixesFromConcreteMovingProducerMaterial
public import WindowTexActualSelectedCompleteFixedConcreteMovingProducerEpochMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule
theorem texHierarchySelectedOrdinaryPrefixesMeasuredMaterial (D : TexHierarchyOrdinaryDeciderMaterial)
    (K startupConstant : Nat) (room : 8≤K) (startupRoom:4*(D.p+1+10)+2*K+115≤startupConstant):
    TexHierarchySelectedOrdinaryAttainedPrefixFamilyMaterial D K startupConstant :=by
  apply texHierarchySelectedOrdinaryPrefixesFromConcreteMovingProducerMaterial D K startupConstant room startupRoom
  intro X hk bits n epoch _npos _epos initial commands extended
  exact texActualSelectedCompleteFixedConcreteMovingProducerEpochMeasuredMaterial X hk K startupConstant epoch room 0 extended (fun _ _=>false)

end TwoTapes.Physical.Preparation
