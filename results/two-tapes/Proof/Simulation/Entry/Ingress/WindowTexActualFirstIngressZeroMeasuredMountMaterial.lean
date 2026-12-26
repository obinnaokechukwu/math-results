module
public import WindowTexActualFirstIngressBranchFromPaidChoiceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact same fixed ingress run. The physical stage and its single
paid actual reader choose the zero branch; the measured local
13-mode run is the same branch immediately mounted into the full
four-bank table. Firstness and all paid physical visits compose
without an extra launch, or an assumed future global trace. -/
theorem texActualFirstIngressZeroMeasuredMountMaterial {k a b : Nat}
    (C : TexActualR6FirstDirectFixedBanksMaterial k a b)
    (high : Fin a→Bool) (choice : C.choose=texActualFirstIngressChoiceTableMaterial high)
    (c : Configuration (texActualR6FirstDirectStageModeCountMaterial k) a b)
    (paid e branchPaid : Nat) (scale : e=0) (branchPos : 0<branchPaid)
    (earlier : ∀ t<paid,(run C.stage c t).state≠
      phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (hit : (run C.stage c paid).state=
      phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (chart : ∀ i<2^e,high ((run C.stage c paid).tapeA
      ((run C.stage c paid).headA+Int.ofNat i))=decide (i+1=2^e))
    (ownsA ownsB : Int→Prop)
    (visits : ∀ t≤paid,ownsA (run C.stage c t).headA ∧ ownsB (run C.stage c t).headB) :
    let n:=texActualR6FirstDirectStageModeCountMaterial k
    let full:=texActualR6FirstDirectFixedIngressTableMaterial C
    let origin:=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 c))
    let R:=run full origin
    let y:=run C.stage c paid
    let seed:=phaseSpliceView (0:Fin 13) y
    let localEnd:Fin 13:=phaseSpliceNewMode 10 (2:Fin 3)
    let total:=paid+1+branchPaid
    let terminal:=texActualR6FirstDirectZeroTerminalMaterial k
    (∀ t<branchPaid,(run C.zero seed t).state≠localEnd) →
    (run C.zero seed branchPaid).state=localEnd →
    (∀ t≤branchPaid,ownsA (run C.zero seed t).headA ∧ ownsB (run C.zero seed t).headB) →
    (∀ t<total,(R t).state≠terminal) ∧ (R total).state=terminal ∧
    R total=phaseSpliceNewCfg ((n+3)+35) (run C.zero seed branchPaid) ∧
    ∀ t≤total,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro n full origin R y seed localEnd total terminal branchFirst branchDone branchVisits
  let picked : Configuration 3 a b:=⟨if e=0 then 1 else 2,y.tapeA,y.tapeB,y.headA,y.headB⟩
  have select : picked.state=1 := by
    simp [picked,scale]
  obtain ⟨pre,pick,preVisits⟩:=texActualFirstIngressChoicePrefixMountedMaterial C high choice c
    paid e earlier hit chart ownsA ownsB visits
  have selected : R (paid+1)=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceNewCfg n picked)) := pick
  have concat (u v : Nat) : R (u+v)=run full (R u) v := by
    induction v with
    | zero => rfl
    | succ v ih =>
      change step full (R (u+v))=step full (run full (R u) v)
      rw [ih]
  have after (j : Nat) (jp : 0<j) : R (paid+1+j)=phaseSpliceNewCfg ((n+3)+35) (run C.zero seed j) := by
    have h:=concat (paid+1) j
    rw [selected] at h
    have q:=texActualFirstIngressZeroFromPaidChoiceMaterial C picked select (j-1)
    rw [show j-1+1=j by omega] at q
    exact h.trans q
  have finish : R total=phaseSpliceNewCfg ((n+3)+35) (run C.zero seed branchPaid) := after branchPaid branchPos
  refine ⟨?_,?_,finish,?_⟩
  · intro t cap bad
    by_cases old:t≤paid
    · have hp : R t=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 (run C.stage c t))) :=
        pre t old
      rw [hp] at bad
      have value:=congrArg Fin.val bad
      change (run C.stage c t).state.val=n+3+35+12 at value
      have fit:=(run C.stage c t).state.isLt
      change (run C.stage c t).state.val<n at fit
      omega
    · by_cases atChoice:t=paid+1
      · rw [atChoice,selected] at bad
        have value:=congrArg Fin.val bad
        change n+picked.state.val=n+3+35+12 at value
        rw [select] at value
        change n+1=n+3+35+12 at value
        omega
      · let j:=t-(paid+1)
        have jp:0<j := by dsimp [j]; omega
        have time:paid+1+j=t := by dsimp [j]; omega
        have h:=after j jp
        rw [time] at h
        rw [h] at bad
        have value:=congrArg Fin.val bad
        change n+3+35+(run C.zero seed j).state.val=n+3+35+12 at value
        have localBad : (run C.zero seed j).state=localEnd := by
          apply Fin.ext
          change (run C.zero seed j).state.val=12
          omega
        exact branchFirst j (by dsimp [j,total] at *; omega) localBad
  · rw [finish]
    change phaseSpliceNewMode ((n+3)+35) (run C.zero seed branchPaid).state=terminal
    exact congrArg (phaseSpliceNewMode ((n+3)+35)) branchDone
  · intro t cap
    by_cases old:t≤paid+1
    · exact preVisits t old
    · let j:=t-(paid+1)
      have jp:0<j := by dsimp [j]; omega
      have time:paid+1+j=t := by dsimp [j]; omega
      have h:=after j jp
      rw [time] at h
      rw [h]
      exact branchVisits j (by dsimp [j,total] at *; omega)

end TwoTapes.Physical.Preparation
