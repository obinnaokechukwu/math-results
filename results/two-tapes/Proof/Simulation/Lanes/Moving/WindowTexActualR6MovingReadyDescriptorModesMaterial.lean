module
public import WindowTexActualR6MovingPrefixStaticMaterial
public import WindowTexOriginalMeasuredWriteBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact descriptor 0 of chosen moving preparation: actual
ready28 entry maps to range9 mode0, measured produced stop
27 maps to the genuine decision mode. Every proper prefix
avoids the descriptor's sole producing exit. -/
theorem texActualR6MovingReadyDescriptorModesMaterial {q a b : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (prep : TexActualR6MovingPreparationBanksMaterial W.lanes a b)
    (incoming : Table (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) a b)
    (seed : Configuration 28 a b) (start : seed.state=0) (paid : Nat)
    (ownsA ownsB : Int→Prop)
    (measured : TexOriginalMeasuredWriteBank prep.ready seed paid (run prep.ready seed paid) ownsA ownsB)
    (stop : (run prep.ready seed paid).state=27) :
    let bank:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming (0:Fin 4)
    let retag:=texActualR6MovingRangeSubRetagMaterial q W bank.range bank.off bank.room bank.exit
    retag seed.state=texActualR6MovingFirstReadyModeMaterial q W ∧
    retag (run prep.ready seed paid).state=texActualR6MovingCurrentDecisionModeMaterial q W ∧
    ∀ t<paid,bank.exit (run prep.ready seed t).state=none :=by
  intro bank retag
  refine ⟨?_,?_,?_⟩
  · rw [start]
    rfl
  · rw [stop]
    rfl
  · intro t ht
    have no : (run prep.ready seed t).state≠(27:Fin 28):=by
      rw [←stop]
      exact measured.first t ht
    change (if (run prep.ready seed t).state=texActualInitialMovingReadyStopMaterial then
      some (texActualR6MovingCurrentDecisionModeMaterial q W) else none)=none
    have no' : (run prep.ready seed t).state≠texActualInitialMovingReadyStopMaterial:=no
    rw [ite_eq_right no']

end TwoTapes.Physical.Preparation
