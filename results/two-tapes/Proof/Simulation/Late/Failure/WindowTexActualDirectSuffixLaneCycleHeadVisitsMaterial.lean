module
public import WindowTexOriginalDirectSuffixCycleWholeActualRun
public import WindowTexStationarySourceLeftEveryPaidVisit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact physical assembly of consecutive selected direct lane
segments. Both bank-local view changes are proved from the preceding
actual producing row. This is one table, not four independent runs
whose endpoint labels happen to coincide. -/
theorem texActualDirectSuffixLaneCycleHeadVisitsMaterial {a b : Nat}
    (mark : Fin b → Bool) (shortLow shortHigh slotLow : Fin a → Bool)
    (copy : Table 2 a b) (home last : Fin b → Bool)
    (c : Configuration 6 a b) (sourcePaid copyPaid rewindPaid homePaid : Nat)
    (ownsA ownsB : Int→Prop)
    (sourceEarly : ∀ t<sourcePaid,(run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c t).state≠4)
    (actualSource : (run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c sourcePaid).state=4) :
    let T := texActualDirectSuffixThreePredicateLaneCycleTable mark shortLow shortHigh slotLow copy home last
    let x := run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c sourcePaid
    let d : Configuration 2 a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
    let q := run copy d copyPaid
    let A : Configuration 11 a b := ⟨7,q.tapeA,q.tapeB,q.headA,q.headB⟩
    let y := run T A rewindPaid
    let neck : Configuration 3 a b := ⟨0,y.tapeA,y.tapeB,y.headA,y.headB⟩
    let _Q := run (texDirectSuffixStationaryInletTable home last) neck homePaid
    (∀ t<copyPaid,(run copy d t).state=0) →
    q.state=1 → y.state=8 →
    (∀ t<homePaid,(run (texDirectSuffixStationaryInletTable home last) neck t).state≠2) →
    (∀ t≤sourcePaid,let v:=run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c t
      ownsA v.headA ∧ ownsB v.headB) →
    (∀ t≤copyPaid,let v:=run copy d t
      ownsA v.headA ∧ ownsB v.headB) →
    (∀ t≤rewindPaid,let v:=run T A t
      ownsA v.headA ∧ ownsB v.headB) →
    (∀ t≤homePaid,let v:=run (texDirectSuffixStationaryInletTable home last) neck t
      ownsA v.headA ∧ ownsB v.headB) →
    let R:=run T (texOriginalDirectSuffixSourceCfg c)
    ∀ t≤sourcePaid+copyPaid+rewindPaid+homePaid,
      ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro T x d q A y neck Q copyEarly copyDone rewindDone homeEarly sourceFacts copyFacts rewindFacts homeFacts R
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
  intro t cap
  by_cases early : t≤sourcePaid
  · have replay : R t=texOriginalDirectSuffixSourceCfg
        (run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c t) :=
      texActualDirectSuffixThreePredicateSourceReplay mark shortLow shortHigh slotLow copy home last
        c sourcePaid sourceEarly t early
    rw [replay]
    exact sourceFacts t early
  · by_cases inCopy : t≤sourcePaid+copyPaid
    · let u:=t-sourcePaid
      have tick : sourcePaid+u=t := by dsimp [u]; omega
      have bound : u≤copyPaid := by dsimp [u]; omega
      have replay : R t=texOriginalDirectSuffixCopyEmbed (run copy d u) := by
        rw [←tick,add,sourced]
        exact texOriginalDirectSuffixCycleCopyReplay mark shortLow shortHigh slotLow copy home last
          d copyPaid copyEarly u bound
      rw [replay]
      exact copyFacts u bound
    · by_cases inRewind : t≤sourcePaid+copyPaid+rewindPaid
      · let u:=t-(sourcePaid+copyPaid)
        have tick : sourcePaid+copyPaid+u=t := by dsimp [u]; omega
        have bound : u≤rewindPaid := by dsimp [u]; omega
        have replay : R t=run T A u := by rw [←tick,add,copied]
        rw [replay]
        exact rewindFacts u bound
      · let u:=t-(sourcePaid+copyPaid+rewindPaid)
        have tick : sourcePaid+copyPaid+rewindPaid+u=t := by dsimp [u]; omega
        have bound : u≤homePaid := by dsimp [u]; omega
        have replay : R t=texOriginalDirectSuffixHomeEmbed
            (run (texDirectSuffixStationaryInletTable home last) neck u) := by
          rw [←tick,add,arrivedAtHome]
          exact texOriginalDirectSuffixCycleHomeReplay mark shortLow shortHigh slotLow copy home last
            neck homePaid homeEarly u bound
        rw [replay]
        exact homeFacts u bound


end TwoTapes.Physical.Preparation
