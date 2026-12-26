module
public import WindowTexActualEpochCohortTwoStateReplayMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual A-tail echo-bank embedding, same cohort modes
2 and 3. The original signed drive terminates at actual slot high
and holds B on every paid row. -/
theorem texEpochCohortTailReplay {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (gr : 0<r)
    (prefRead cap slotHigh sentinel : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (filler : Fin g) (reverse : Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*(TexOriginalSharedFrameB p b)))
    (u : Nat)
    (early : ∀ t<u,(run (signedRulerDriveTable slotHigh .right .stay false) c t).state=0) :
    let T:=texEpochIncomingCohortTable hp hd hh hr E lane gr prefRead cap slotHigh sentinel filler reverse
    let raw:=signedRulerDriveTable slotHigh .right .stay false
    ∀ t≤u,run T (texEpochCohortEmbed c 2 3) t=texEpochCohortEmbed (run raw c t) 2 3 := by
  intro T raw
  have rows (x : Fin (2*TexOriginalDirectDonorA p h)) (y : Fin (TexEpochRecordGuideSize r*(TexOriginalSharedFrameB p b))) :
      let u:=raw 0 x y
      T 2 x y=⟨if u.state=0 then 2 else 3,u.writeA,u.writeB,u.moveA,u.moveB⟩ := by
    rfl
  exact texEpochActualCohortGenericReplayMaterial T raw 2 3 rows c u early

end TwoTapes.Physical.Preparation
