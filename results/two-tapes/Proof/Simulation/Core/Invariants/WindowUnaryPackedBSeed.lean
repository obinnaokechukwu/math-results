module

public import WindowUnaryBFieldProtectedLift

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Physical original input with arbitrary old contents on the fresh
navigation track. No desired endpoint bit is premised. -/
def packedBFieldSeed {q a b : Nat} (word : 0<b) (tags : Int → Fin 4)
    (c : Configuration q a b) : Configuration q a (UnitRulerB b) :=
  ⟨c.state,c.tapeA,fun z => unitRulerPack word (c.tapeB z) (tags z),c.headA,c.headB⟩

theorem packedBFieldSeedProject {q a b : Nat} (word : 0<b) (tags : Int → Fin 4)
    (c : Configuration q a b) :
    packedBFieldProject word (packedBFieldSeed word tags c)=c := by
  have erase : (fun z => unitRulerOld word (unitRulerPack word (c.tapeB z) (tags z)))=c.tapeB := by
    funext z
    exact (unitRulerPackFields word (c.tapeB z) (tags z)).1
  cases c
  simp only [packedBFieldProject,packedBFieldSeed] at *
  rw [erase]

theorem packedBFieldOriginalTrace {q a b : Nat} (old : Table q a b) (word : 0<b)
    (tags : Int → Fin 4) (c : Configuration q a b) (t : Nat) :
    packedBFieldProject word (run (packedBFieldLiftTable old word) (packedBFieldSeed word tags c) t)=run old c t :=
  (packedBFieldLiftRun old word _ t).trans (congrArg (fun x => run old x t) (packedBFieldSeedProject word tags c))

end TwoTapes.Physical.Preparation
