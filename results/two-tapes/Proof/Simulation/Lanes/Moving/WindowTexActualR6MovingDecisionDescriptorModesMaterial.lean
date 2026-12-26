module
public import WindowTexActualR6MovingPrefixStaticMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Descriptor 1's exact first moving decision routes. Ordinary
15 produces genuine saver48; last19 produces genuine incoming16.
Every actual proper prefix avoids both producing exits. -/
theorem texActualR6MovingDecisionDescriptorModesMaterial {q a b : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (prep : TexActualR6MovingPreparationBanksMaterial W.lanes a b)
    (incoming : Table (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) a b)
    (seed : Configuration 20 a b) (start : seed.state=0) (paid : Nat) (last : Bool)
    (early : ∀ t<paid,(run prep.decision seed t).state≠(15:Fin 20)∧(run prep.decision seed t).state≠(19:Fin 20))
    (hit : (run prep.decision seed paid).state=if last then (19:Fin 20) else 15) :
    let bank:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming (1:Fin 4)
    let retag:=texActualR6MovingRangeSubRetagMaterial q W bank.range bank.off bank.room bank.exit
    retag seed.state=texActualR6MovingCurrentDecisionModeMaterial q W ∧
    retag (run prep.decision seed paid).state=
      (if last then texActualR6MovingIncomingModeMaterial q W else texActualR6MovingSaverModeMaterial q W) ∧
    ∀ t<paid,bank.exit (run prep.decision seed t).state=none :=by
  intro bank retag
  refine ⟨?_,?_,?_⟩
  · rw [start]
    rfl
  · rw [hit]
    cases last <;> rfl
  · intro t ht
    have n15 : (run prep.decision seed t).state≠texOriginalActualMovingOrdinaryStop:=(early t ht).1
    have n19 : (run prep.decision seed t).state≠texOriginalActualMovingLastStop:=(early t ht).2
    change (if (run prep.decision seed t).state=texOriginalActualMovingOrdinaryStop then
        some (texActualR6MovingSaverModeMaterial q W)
      else if (run prep.decision seed t).state=texOriginalActualMovingLastStop then
        some (texActualR6MovingIncomingModeMaterial q W) else none)=none
    rw [ite_eq_right n15,ite_eq_right n19]

end TwoTapes.Physical.Preparation
