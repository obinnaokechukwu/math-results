module
public import WindowTexActualSelectedCompleteFixedPositiveLocalEpochFromConcreteMovingProducerMaterial
public import WindowTexOriginalHierarchySelectedOrdinaryPrefixesFromPositiveLocalMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texHierarchySelectedOrdinaryPrefixesFromConcreteMovingProducerMaterial (D : TexHierarchyOrdinaryDeciderMaterial)
    (K startupConstant : Nat) (room : 8≤K) (startupRoom:4*(D.p+1+10)+2*K+115≤startupConstant)
    (positive :
      let X:=texHierarchySelectedOrdinaryReferenceAlphabetMaterial D
      let hk : 0<D.p+1:=Nat.zero_lt_succ D.p
      ∀ bits : List Bool,∀ n epoch : Nat,0<n→0<epoch→
        let initial:=texHierarchyOrdinaryPaddedNumericColdMaterial D bits
        let commands:=texHierarchyOrdinaryFiniteCommandsMaterial (texHierarchyOrdinaryPaddedNumericTableMaterial D) initial n
        let extended:=texActualFiniteCommandExtensionMaterial commands (texActualFiniteParallelPaddingMaterial X.blank)
        TexActualSelectedCompleteFixedConcreteMovingProducerEpochMaterial X hk K startupConstant epoch room 0 extended (fun _ _=>false)):
    TexHierarchySelectedOrdinaryAttainedPrefixFamilyMaterial D K startupConstant :=by
  apply texHierarchySelectedOrdinaryPrefixesFromPositiveLocalMaterial D K startupConstant room
  intro X hk bits n epoch npos epos initial commands extended
  exact texActualSelectedCompleteFixedPositiveLocalEpochFromConcreteMovingProducerMaterial X hk K startupConstant epoch room startupRoom 0 extended
    (fun _ _=>false) (positive bits n epoch npos epos)

end TwoTapes.Physical.Preparation
