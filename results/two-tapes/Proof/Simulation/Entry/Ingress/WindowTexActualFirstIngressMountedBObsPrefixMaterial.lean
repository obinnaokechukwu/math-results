module
public import WindowTexActualFirstIngressBranchFromPaidChoiceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual stage and one paid physical choice preserve the
same selected B observer; after the *actual* chosen branch's
paid run, its true prefix custody transports to the one complete
literal ingress table. No later branch is elected or assumed. -/
theorem texActualFirstIngressMountedBObsPrefixMaterial {k a b:Nat}{β:Type}
    (C:TexActualR6FirstDirectFixedBanksMaterial k a b)
    (high:Fin a → Bool) (choice:C.choose=texActualFirstIngressChoiceTableMaterial high)
    (c:Configuration (texActualR6FirstDirectStageModeCountMaterial k) a b)
    (paid e branchPaid:Nat)
    (earlier:∀ t<paid,(run C.stage c t).state≠phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (hit:(run C.stage c paid).state=phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (chart:∀ i<2^e,high ((run C.stage c paid).tapeA ((run C.stage c paid).headA+Int.ofNat i))=decide (i+1=2^e))
    (ownsA ownsB:Int → Prop) (visits:∀ t≤paid,ownsA (run C.stage c t).headA∧ownsB (run C.stage c t).headB)
    (obs:Fin b → β) (cutoff:Int) :
    let _n:=texActualR6FirstDirectStageModeCountMaterial k
    let full:=texActualR6FirstDirectFixedIngressTableMaterial C
    let origin:=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 c))
    let R:=run full origin
    let y:=run C.stage c paid
    (∀ t≤paid,∀ z,z<cutoff → obs ((run C.stage c t).tapeB z)=obs (c.tapeB z)) →
    (0<e → ∀ t≤branchPaid,∀ z,z<cutoff → obs ((run C.positive (phaseSpliceView (0:Fin 35) y) t).tapeB z)=obs (y.tapeB z)) →
    (e=0 → ∀ t≤branchPaid,∀ z,z<cutoff → obs ((run C.zero (phaseSpliceView (0:Fin 13) y) t).tapeB z)=obs (y.tapeB z)) →
    ∀ t≤paid+1+branchPaid,∀ z,z<cutoff → obs ((R t).tapeB z)=obs (c.tapeB z):=by
  intro n full origin R y stageHeld posHeld zeroHeld
  let picked:Configuration 3 a b:=⟨if e=0 then 1 else 2,y.tapeA,y.tapeB,y.headA,y.headB⟩
  obtain ⟨pre,pick,_preVisits⟩:=texActualFirstIngressChoicePrefixMountedMaterial C high choice c paid e earlier hit chart ownsA ownsB visits
  have selected:R (paid+1)=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceNewCfg n picked)):=pick
  have concat (u v:Nat):R (u+v)=run full (R u) v:=by
    induction v with
    | zero=>rfl
    | succ v ih=>
      change step full (R (u+v))=step full (run full (R u) v)
      rw [ih]
  intro t ht z hz
  by_cases old:t≤paid
  · have eq:R t=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 (run C.stage c t))):=pre t old
    rw [eq]
    exact stageHeld t old z hz
  · by_cases atChoice:t=paid+1
    · rw [atChoice,selected]
      exact stageHeld paid le_rfl z hz
    · let j:=t-(paid+1)
      have jp:0<j:=by dsimp [j]; omega
      have bound:j≤branchPaid:=by dsimp [j]; omega
      have date:paid+1+j=t:=by dsimp [j]; omega
      by_cases h:e=0
      · have select:picked.state=1:=by simp [picked,h]
        have mounted:=concat (paid+1) j
        rw [selected] at mounted
        have after:=texActualFirstIngressZeroFromPaidChoiceMaterial C picked select (j-1)
        rw [show j-1+1=j by omega] at after
        have eq:R t=phaseSpliceNewCfg ((n+3)+35) (run C.zero (phaseSpliceView (0:Fin 13) y) j):=by
          rw [←date]
          exact mounted.trans after
        rw [eq]
        exact (zeroHeld h j bound z hz).trans (stageHeld paid le_rfl z hz)
      · have select:picked.state=2:=by simp [picked,h]
        have mounted:=concat (paid+1) j
        rw [selected] at mounted
        have after:=texActualFirstIngressPositiveFromPaidChoiceMaterial C picked select (j-1)
        rw [show j-1+1=j by omega] at after
        have eq:R t=phaseSpliceOldCfg 13 (phaseSpliceNewCfg (n+3) (run C.positive (phaseSpliceView (0:Fin 35) y) j)):=by
          rw [←date]
          exact mounted.trans after
        rw [eq]
        exact (posHeld (Nat.pos_of_ne_zero h) j bound z hz).trans (stageHeld paid le_rfl z hz)
end TwoTapes.Physical.Preparation
