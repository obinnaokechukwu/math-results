module
public import WindowTexActualMovingARowObserverMaterial
public import WindowTexActualMovingReturnBRowObserverMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A real measured retag replay transfers a literal per-row
observer, one tape at a time. This small generic proof has no
nested actual codecs and never re-elaborates the chosen table. -/
theorem texActualMovingRetagAObserverReplayMaterial {m Q a b:Nat}{V:Type}
    (T:Table m a b)(S:Table Q a b)(obs:Fin a→V)(rows:TexActualARowObserverMaterial T obs)
    (seed:Configuration m a b)(x:Configuration Q a b)(output:Fin m→Fin Q)(paid:Nat)
    (initial:seed.tapeA=x.tapeA)
    (replay:∀ t≤paid,run S x t=texActualMovingRetagCfgMaterial output (run T seed t)):
    ∀ t≤paid,∀ z,obs ((run S x t).tapeA z)=obs (x.tapeA z):= by
  intro t ht z
  rw [replay t ht]
  exact (texActualARowObserverRunMaterial T obs rows seed t z).trans (congrArg (fun tape=>obs (tape z)) initial)

theorem texActualMovingRetagBObserverReplayMaterial {m Q a b:Nat}{V:Type}
    (T:Table m a b)(S:Table Q a b)(obs:Fin b→V)(rows:TexActualBRowObserverMaterial T obs)
    (seed:Configuration m a b)(x:Configuration Q a b)(output:Fin m→Fin Q)(paid:Nat)
    (initial:seed.tapeB=x.tapeB)
    (replay:∀ t≤paid,run S x t=texActualMovingRetagCfgMaterial output (run T seed t)):
    ∀ t≤paid,∀ z,obs ((run S x t).tapeB z)=obs (x.tapeB z):= by
  intro t ht z
  rw [replay t ht]
  exact (texActualBRowObserverRunMaterial T obs rows seed t z).trans (congrArg (fun tape=>obs (tape z)) initial)

end TwoTapes.Physical.Preparation
