module
public import WindowTexActualCodeThreeBranchQuietWorkJoinedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- A measured quiet bank and an already measured actual branch
are adjacent at their same physical configuration. The latter may
have a concatenated report list and gives the true Work fence
rather than a second single-bank quiet-report identity. -/
theorem texActualReachedQuietThenBranchWorkMaterial {Q a b u v k g:Nat}
    (S:Table Q a b) (zero returned:Fin Q) (launch:Fin u) (high:Fin a→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (fixed:Fin v) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (initial:Configuration Q a b) (firstPaid secondPaid:Nat) (ownsA ownsB:Int→Prop)
    (firstOwn:∀ t≤firstPaid,ownsA (run S initial t).headA ∧ ownsB (run S initial t).headB)
    (secondReports:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) :
    let reached:=run S initial firstPaid
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let wrap (x:Configuration Q a b):=texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    (∀ t≤firstPaid,Work t (wrap initial)=some (wrap (run S initial t),
      texTwoTapeOriginalQuietReports (run S initial) cursor ordinal 0 t)) →
    Work secondPaid (wrap reached)=some (wrap (run S reached secondPaid),secondReports) →
    (∀ t≤secondPaid,∀ z rs,Work t (wrap reached)=some (z,rs)→
      ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) →
    (∀ t≤secondPaid,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB) →
    let total:=firstPaid+secondPaid
    let out:=run S initial total
    out=run S reached secondPaid ∧
    Work total (wrap initial)=some (wrap out,
      texTwoTapeOriginalQuietReports (run S initial) cursor ordinal 0 firstPaid++secondReports) ∧
    (∀ t≤total,∀ z rs,Work t (wrap initial)=some (z,rs)→
      ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
    ∀ t≤total,ownsA (run S initial t).headA ∧ ownsB (run S initial t).headB := by
  intro reached P wrap Work firstWork secondWork secondFence secondOwn total out
  let fence:=fun z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))=>ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)
  have firstFence (t:Nat) (ht:t≤firstPaid) z rs (h:Work t (wrap initial)=some (z,rs)):fence z := by
    have eq:wrap (run S initial t)=z:=congrArg Prod.fst (Option.some.inj ((firstWork t ht).symm.trans h))
    rw [←eq]
    exact firstOwn t ht
  have full:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins firstPaid secondPaid
    (wrap initial) (wrap reached) (wrap (run S reached secondPaid))
    (texTwoTapeOriginalQuietReports (run S initial) cursor ordinal 0 firstPaid)
    secondReports fence (firstWork firstPaid le_rfl) secondWork firstFence secondFence
  have ending:out=run S reached secondPaid:=texActualMovingRunAddMaterial S initial firstPaid secondPaid
  refine ⟨ending,?_,full.2,?_⟩
  · rw [ending]
    exact full.1
  · intro t cap
    by_cases early:t≤firstPaid
    · exact firstOwn t early
    · let d:=t-firstPaid
      have date:firstPaid+d=t:=by dsimp [d]; omega
      have small:d≤secondPaid:=by
        have h:t≤firstPaid+secondPaid:=cap
        dsimp [d]
        omega
      rw [←date,texActualMovingRunAddMaterial]
      exact secondOwn d small

end TwoTapes.Physical.Preparation
