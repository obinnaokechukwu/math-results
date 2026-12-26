module
public import WindowTexActualSelectedCompleteFixedOuterBoundaryNextMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- All attained dyadic boundary packets for one literal fixed
selected machine, one initial physical input, one actual source,
and one cost coefficient. Base is the genuine cold44 packet.
Each successor uses that same previous packet and exactly the
native positive-local antecedent for its actual epoch, supplied
to the already verified same-frame strong induction. This is
conditional only on that explicit still-open physical clause. -/
theorem texActualSelectedCompleteFixedDyadicBoundaryFromPositiveLocalMaterial {k g : Nat}
    (X : TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (kPos : 0<k)
    (K startupConstant : Nat) (room : 8≤K)
    (ordinary : Int→Fin g) (D0 : Int) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (totalSource : ∀ i,∃ cmd,source i=some cmd) (coins : CoinTable)
    (positive : ∀ epoch,0<epoch→
      TexActualSelectedCompleteFixedPositiveLocalEpochMaterial X kPos K startupConstant epoch D0 source coins):
    ∀ s,Nonempty (texActualSelectedCompleteFixedOuterBoundaryChoiceMaterial X kPos K startupConstant ordinary D0 source coins s):=by
  intro s
  induction s with
  | zero=>
    obtain ⟨first,_clock⟩:=texActualSelectedCompleteFixedOuterBoundaryBaseMaterial X kPos K startupConstant room
      ordinary D0 source totalSource coins
    exact ⟨first⟩
  | succ s ih=>
    obtain ⟨old⟩:=ih
    exact texActualSelectedCompleteFixedOuterBoundaryNextMaterial X kPos K startupConstant room ordinary D0 source totalSource coins s
      (positive (s+1) (Nat.zero_lt_succ s)) old

end TwoTapes.Physical.Preparation
