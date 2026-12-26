module
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
public import WindowTexActualRunWorkPrefixJoinMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual code3 physical prefix and actual subsequent measured
branch19 quiet Work are adjacent on the same fixed S. The second
starts at the attained first endpoint, and every total paid prefix
has genuine Work and ownership, with exact report concatenation. -/
theorem texActualCodeThreeBranchQuietWorkJoinedMaterial {Q a b u v k g:Nat}
    (S:Table Q a b) (zero returned:Fin Q) (launch:Fin u) (high:Fin a→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (fixed:Fin v) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (initial:Configuration Q a b) (firstPaid secondPaid:Nat) (ownsA ownsB:Int→Prop)
    (firstSafe:∀ t<firstPaid,(run S initial t).state≠zero)
    (firstOwn:∀ t≤firstPaid,ownsA (run S initial t).headA ∧ ownsB (run S initial t).headB) :
    let reached:=run S initial firstPaid
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let wrap (x:Configuration Q a b):=texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    (∀ t≤secondPaid,Work t (wrap reached)=some (wrap (run S reached t),
      texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) →
    (∀ t≤secondPaid,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB) →
    let total:=firstPaid+secondPaid
    let out:=run S initial total
    out=run S reached secondPaid ∧
    Work total (wrap initial)=some (wrap out,
      texTwoTapeOriginalQuietReports (run S initial) cursor ordinal 0 firstPaid++
      texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 secondPaid) ∧
    (∀ t≤total,∀ z rs,Work t (wrap initial)=some (z,rs)→
      ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
    ∀ t≤total,ownsA (run S initial t).headA ∧ ownsB (run S initial t).headB := by
  intro reached P wrap Work secondWork secondOwn total out
  have firstWork:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit fixed initial
    source coins ordinal coin cursor firstPaid latch firstSafe
  let fence:=fun z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))=>ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)
  have firstFence (t:Nat) (ht:t≤firstPaid) z rs (h:Work t (wrap initial)=some (z,rs)):fence z := by
    have eq:wrap (run S initial t)=z:=congrArg Prod.fst (Option.some.inj ((firstWork t ht).symm.trans h))
    rw [←eq]
    exact firstOwn t ht
  have secondFence (t:Nat) (ht:t≤secondPaid) z rs (h:Work t (wrap reached)=some (z,rs)):fence z := by
    have eq:wrap (run S reached t)=z:=congrArg Prod.fst (Option.some.inj ((secondWork t ht).symm.trans h))
    rw [←eq]
    exact secondOwn t ht
  have full:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins firstPaid secondPaid
    (wrap initial) (wrap reached) (wrap (run S reached secondPaid))
    (texTwoTapeOriginalQuietReports (run S initial) cursor ordinal 0 firstPaid)
    (texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 secondPaid) fence
    (firstWork firstPaid le_rfl) (secondWork secondPaid le_rfl) firstFence secondFence
  have ending:out=run S reached secondPaid:=texActualMovingRunAddMaterial S initial firstPaid secondPaid
  refine ⟨ending,?_,full.2,?_⟩
  · rw [ending]
    exact full.1
  · intro t cap
    by_cases before:t≤firstPaid
    · exact firstOwn t before
    · let d:=t-firstPaid
      have date:firstPaid+d=t:=by dsimp [d]; omega
      have small:d≤secondPaid:=by
        have h:t≤firstPaid+secondPaid:=cap
        dsimp [d]
        omega
      rw [←date,texActualMovingRunAddMaterial]
      exact secondOwn d small

end TwoTapes.Physical.Preparation
