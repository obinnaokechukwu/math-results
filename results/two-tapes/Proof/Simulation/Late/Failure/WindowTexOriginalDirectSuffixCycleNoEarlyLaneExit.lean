module
public import WindowTexOriginalDirectSuffixCycleWholeActualRun
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The first live terminal of one direct lane cycle is the paid
re-entry to the measured stationary left, not the preceding
selected write or the touch at Bp. This is the guard needed for a
static 11*k serial program, otherwise it could advance prematurely. -/
theorem texOriginalDirectSuffixCycleNoEarlyLaneExit {a b : Nat}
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
    (∀ t<copyPaid,(run copy d t).state=0) →
    q.state=1 → (∀ t<rewindPaid,(run T A t).state=7) → y.state=8 →
    (∀ t<homePaid,(run (texDirectSuffixStationaryInletTable home last) neck t).state≠2) →
    ∀ t<sourcePaid+copyPaid+rewindPaid+homePaid,
      (run T (texOriginalDirectSuffixSourceCfg c) t).state≠10 := by
  intro T x d q A y neck copyEarly copyDone rewindEarly rewindDone homeEarly t ht
  let R := run T (texOriginalDirectSuffixSourceCfg c)
  have append (u v : Nat) : R (u+v)=run T (R u) v := by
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
    rw [append,sourced,texOriginalDirectSuffixCycleCopyReplay mark shortLow shortHigh slotLow copy home last
      d copyPaid copyEarly copyPaid (Nat.le_refl _)]
    change texOriginalDirectSuffixCopyEmbed q=A
    simp [texOriginalDirectSuffixCopyEmbed,copyDone,A]
  have rewound : R (sourcePaid+copyPaid+rewindPaid)=texOriginalDirectSuffixHomeEmbed neck := by
    rw [append,copied]
    change y=texOriginalDirectSuffixHomeEmbed neck
    have st : (texOriginalDirectSuffixHomeEmbed neck).state=y.state := by
      apply Fin.ext
      change 8=y.state.val
      rw [rewindDone]
      rfl
    change y=⟨(texOriginalDirectSuffixHomeEmbed neck).state,y.tapeA,y.tapeB,y.headA,y.headB⟩
    rw [st]
  change (R t).state≠10
  by_cases src : t<sourcePaid
  · have replay : R t=texOriginalDirectSuffixSourceCfg
        (run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c t) :=
      texActualDirectSuffixThreePredicateSourceReplay mark shortLow shortHigh slotLow copy home last
        c sourcePaid sourceEarly t (Nat.le_of_lt src)
    rw [replay]
    intro bad
    have raw := congrArg Fin.val bad
    change (if (run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c t).state=4 then (6 : Fin 11)
      else ⟨(run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c t).state.val,by
        have h := (run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c t).state.isLt; omega⟩).val=10 at raw
    rw [ite_eq_right (sourceEarly t src)] at raw
    have bound := (run (texActualRestoredMarkSourceTable mark shortLow shortHigh) c t).state.isLt
    dsimp at raw
    omega
  · by_cases selected : t<sourcePaid+copyPaid
    · let u := t-sourcePaid
      have tick : sourcePaid+u=t := by dsimp [u]; omega
      have live : u<copyPaid := by dsimp [u]; omega
      rw [←tick,append,sourced,texOriginalDirectSuffixCycleCopyReplay mark shortLow shortHigh slotLow copy home last
        d copyPaid copyEarly u (Nat.le_of_lt live)]
      simp [texOriginalDirectSuffixCopyEmbed,copyEarly u live]
    · by_cases rewind : t<sourcePaid+copyPaid+rewindPaid
      · let u := t-(sourcePaid+copyPaid)
        have tick : sourcePaid+copyPaid+u=t := by dsimp [u]; omega
        have live : u<rewindPaid := by dsimp [u]; omega
        rw [←tick,append,copied,rewindEarly u live]
        decide
      · let u := t-(sourcePaid+copyPaid+rewindPaid)
        have tick : sourcePaid+copyPaid+rewindPaid+u=t := by dsimp [u]; omega
        have live : u<homePaid := by dsimp [u]; omega
        rw [←tick,append,rewound,texOriginalDirectSuffixCycleHomeReplay mark shortLow shortHigh slotLow copy home last
          neck homePaid homeEarly u (Nat.le_of_lt live)]
        intro bad
        have raw := congrArg Fin.val bad
        change 8+(run (texDirectSuffixStationaryInletTable home last) neck u).state.val=10 at raw
        apply homeEarly u live
        exact Fin.ext (by omega)

end TwoTapes.Physical.Preparation
