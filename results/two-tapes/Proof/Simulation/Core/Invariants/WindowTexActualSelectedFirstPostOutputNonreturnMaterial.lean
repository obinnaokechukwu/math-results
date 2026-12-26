module
public import WindowTexActualR6Cue79ReturnDirectMaterial
public import WindowTexActualR6FirstOrderPrefixMaterial
public import WindowTexActualR6MovingPrefixStaticMaterial
public import WindowTexActualR6EpochSentinelCallerMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal actual cue79, initial all-lane bank and first moving
ready/decision outputs never retag to parent returned. The terminal
addresses really are range8, range9 or range16. This is a statement
about the chosen physical mode factory, not about a future run. -/
theorem texActualSelectedFirstPostOutputNonreturnMaterial
    {q a b n:Nat} (W:TexActualR6CoreWidthsMaterial)
    (hLane:0<W.lanes) (hOrder:13≤W.epochAllLaneModes)
    (zeroStop positiveStop:Fin 79)
    (room:0+n≤texActualR6CoreRangeWidthMaterial W 8) (stop:Fin n)
    (prep:TexActualR6MovingPreparationBanksMaterial W.lanes a b)
    (incoming:Table (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) a b) :
    let ret:=texActualR6ReturnedModeMaterial q W
    let ready:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming (0:Fin 4)
    let decision:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W prep incoming (1:Fin 4)
    (∀i,texActualR6Cue79ReturnOutputMaterial q W hLane zeroStop positiveStop
      (texActualR6FirstOrderEntryMaterial q W hOrder) i≠ret) ∧
    (∀i,texActualR6MovingRangeSubRetagMaterial q W 8 0 room
      (fun j=>if j=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) i≠ret) ∧
    (∀i,texActualR6MovingRangeSubRetagMaterial q W ready.range ready.off ready.room ready.exit i≠ret) ∧
    (∀i,texActualR6MovingRangeSubRetagMaterial q W decision.range decision.off decision.room decision.exit i≠ret) :=by
  intro ret ready decision
  have core (bank:Fin 23)(phys:bank.val<18)(i:Fin (texActualR6CoreRangeWidthMaterial W bank.val)):
      texActualR6CoreModeMaterial q W bank i≠ret:=
    (texActualR6CorePhysicalBankOutsideDispatchMaterial q W bank phys i).2.1
  have orderSafe:texActualR6FirstOrderEntryMaterial q W hOrder≠ret:=
    core 8 (by decide) (texActualR6FirstOrderEmbedIndexMaterial W hOrder 0)
  have readySafe:texActualR6MovingFirstReadyModeMaterial q W≠ret:=core 9 (by decide) _
  have decisionSafe:texActualR6MovingCurrentDecisionModeMaterial q W≠ret:=core 9 (by decide) _
  have saverSafe:texActualR6MovingSaverModeMaterial q W≠ret:=core 9 (by decide) _
  have incomingSafe:texActualR6MovingIncomingModeMaterial q W≠ret:=core 16 (by decide) _
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    unfold texActualR6Cue79ReturnOutputMaterial
    split
    · exact orderSafe
    · exact core 6 (by decide) (texActualR6Cue79ReturnEmbedIndexMaterial W hLane i)
  · intro i
    unfold texActualR6MovingRangeSubRetagMaterial
    dsimp only
    by_cases h:i=stop
    · rw [ite_eq_left h]
      exact readySafe
    · rw [ite_eq_right h]
      exact core 8 (by decide) (texActualR6MovingRangeSubLocalMaterial W 8 0 room i)
  · intro i
    change Fin 28 at i
    change texActualR6MovingRangeSubRetagMaterial q W 9 0 ready.room
      (fun j:Fin 28=>if j=texActualInitialMovingReadyStopMaterial then some (texActualR6MovingCurrentDecisionModeMaterial q W) else none) i≠ret
    unfold texActualR6MovingRangeSubRetagMaterial
    dsimp only
    by_cases h:i=texActualInitialMovingReadyStopMaterial
    · rw [ite_eq_left h]
      exact decisionSafe
    · rw [ite_eq_right h]
      exact core 9 (by decide) (texActualR6MovingRangeSubLocalMaterial W 9 0 ready.room i)
  · intro i
    change Fin 20 at i
    change texActualR6MovingRangeSubRetagMaterial q W 9 28 decision.room
      (fun j:Fin 20=>if j=texOriginalActualMovingOrdinaryStop then some (texActualR6MovingSaverModeMaterial q W)
        else if j=texOriginalActualMovingLastStop then some (texActualR6MovingIncomingModeMaterial q W) else none) i≠ret
    unfold texActualR6MovingRangeSubRetagMaterial
    dsimp only
    by_cases h:i=texOriginalActualMovingOrdinaryStop
    · rw [ite_eq_left h]
      exact saverSafe
    · rw [ite_eq_right h]
      by_cases last:i=texOriginalActualMovingLastStop
      · rw [ite_eq_left last]
        exact incomingSafe
      · rw [ite_eq_right last]
        exact core 9 (by decide) (texActualR6MovingRangeSubLocalMaterial W 9 28 decision.room i)

end TwoTapes.Physical.Preparation
