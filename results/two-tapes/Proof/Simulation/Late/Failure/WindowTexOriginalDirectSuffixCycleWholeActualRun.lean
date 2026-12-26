module
public import WindowTexOriginalDirectSuffixCycleActuallyRewindsA
public import WindowTexStationarySourceLeftEveryPaidVisit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact physical assembly of consecutive selected direct lane
segments. Both bank-local view changes are proved from the preceding
actual producing row. This is one table, not four independent runs
whose endpoint labels happen to coincide. -/
theorem texOriginalDirectSuffixCycleWholeActualRun {a b : Nat}
    (mark : Fin b → Bool) (shortLow shortHigh slotLow : Fin a → Bool)
    (copy : Table 2 a b) (home last : Fin b → Bool)
    (c : Configuration 6 a b) (sourcePaid copyPaid rewindPaid homePaid : Nat)
    (sourceEarly : ∀ t<sourcePaid,(run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c t).state≠4)
    (actualSource : (run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c sourcePaid).state=4) :
    let T := texActualDirectSuffixThreePredicateLaneCycleTable mark shortLow shortHigh slotLow copy home last
    let x := run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c sourcePaid
    let d : Configuration 2 a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
    let q := run copy d copyPaid
    let A : Configuration 11 a b := ⟨7,q.tapeA,q.tapeB,q.headA,q.headB⟩
    let y := run T A rewindPaid
    let neck : Configuration 3 a b := ⟨0,y.tapeA,y.tapeB,y.headA,y.headB⟩
    let Q := run (texDirectSuffixStationaryInletTable home last) neck homePaid
    (∀ t<copyPaid,(run copy d t).state=0) →
    q.state=1 → y.state=8 →
    (∀ t<homePaid,(run (texDirectSuffixStationaryInletTable home last) neck t).state≠2) →
    run T (texOriginalDirectSuffixSourceCfg c) (sourcePaid+copyPaid+rewindPaid+homePaid)=
      texOriginalDirectSuffixHomeEmbed Q := by
  intro T x d q A y neck Q copyEarly copyDone rewindDone homeEarly
  let R := run T (texOriginalDirectSuffixSourceCfg c)
  have add (u v : Nat) : R (u+v)=run T (R u) v := by
    induction v with
    | zero => rfl
    | succ v ih =>
      change step T (R (u+v))=step T (run T (R u) v)
      rw [ih]
  have sourced : R sourcePaid=texOriginalDirectSuffixCopyEmbed d := by
    have replay : R sourcePaid=texOriginalDirectSuffixSourceCfg x :=
      texActualDirectSuffixThreePredicateSourceReplay mark shortLow shortHigh slotLow copy home last
        c sourcePaid sourceEarly sourcePaid (Nat.le_refl _)
    rw [replay]
    have h : x.state=4 := actualSource
    change texOriginalDirectSuffixSourceCfg x=texOriginalDirectSuffixCopyEmbed d
    simp [texOriginalDirectSuffixSourceCfg,texOriginalDirectSuffixCopyEmbed,h,d]
  have copied : R (sourcePaid+copyPaid)=A := by
    rw [add,sourced,texOriginalDirectSuffixCycleCopyReplay mark shortLow shortHigh slotLow copy home last
      d copyPaid copyEarly copyPaid (Nat.le_refl _)]
    change texOriginalDirectSuffixCopyEmbed q=A
    simp [texOriginalDirectSuffixCopyEmbed,copyDone,A]
  have arrivedAtHome : R (sourcePaid+copyPaid+rewindPaid)=texOriginalDirectSuffixHomeEmbed neck := by
    rw [add,copied]
    change y=texOriginalDirectSuffixHomeEmbed neck
    have h : (texOriginalDirectSuffixHomeEmbed neck).state=y.state := by
      apply Fin.ext
      change 8=y.state.val
      rw [rewindDone]
      rfl
    change y=⟨(texOriginalDirectSuffixHomeEmbed neck).state,y.tapeA,y.tapeB,y.headA,y.headB⟩
    rw [h]
  change R (sourcePaid+copyPaid+rewindPaid+homePaid)=_
  rw [add,arrivedAtHome]
  exact texOriginalDirectSuffixCycleHomeReplay mark shortLow shortHigh slotLow copy home last neck
    homePaid homeEarly homePaid (Nat.le_refl _)

end TwoTapes.Physical.Preparation
