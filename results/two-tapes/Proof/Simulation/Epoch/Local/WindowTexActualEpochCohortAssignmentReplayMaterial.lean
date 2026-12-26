module
public import WindowTexActualEpochCohortTwoStateReplayMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual old assignment-table embedding over the real
cohort modes 1 and 2, proven by the physical row rule. -/
theorem texEpochCohortAssignmentReplay {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (gr : 0<r)
    (prefRead cap slotHigh sentinel : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (filler : Fin g) (reverse : Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*(TexOriginalSharedFrameB p b)))
    (m : Nat)
    (early : ∀ t<m,
      (run (texEpochAssignIncomingLaneTable hp hd hh hr E lane gr prefRead cap filler reverse) c t).state=0) :
    let T:=texEpochIncomingCohortTable hp hd hh hr E lane gr prefRead cap slotHigh sentinel filler reverse
    let raw:=texEpochAssignIncomingLaneTable hp hd hh hr E lane gr prefRead cap filler reverse
    ∀ t≤m,run T (texEpochCohortEmbed c 1 2) t=texEpochCohortEmbed (run raw c t) 1 2 := by
  intro T raw
  have rows (x : Fin (2*TexOriginalDirectDonorA p h)) (y : Fin (TexEpochRecordGuideSize r*(TexOriginalSharedFrameB p b))) :
      let u:=raw 0 x y
      T 1 x y=⟨if u.state=0 then 1 else 2,u.writeA,u.writeB,u.moveA,u.moveB⟩ := by
    rfl
  exact texEpochActualCohortGenericReplayMaterial T raw 1 2 rows c m early

end TwoTapes.Physical.Preparation
