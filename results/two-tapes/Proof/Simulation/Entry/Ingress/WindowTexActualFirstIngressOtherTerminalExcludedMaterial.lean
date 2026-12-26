module
public import WindowTexActualFirstIngressBranchFromPaidChoiceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- After the actual paid physical selector, the positive branch
occupies its literal 35-mode block, so the other (zero) terminal is
never visited on the entire actual ingress run. This follows from
the concrete source splice, not an abstract terminal callback. -/
theorem texActualFirstIngressPositiveOtherTerminalExcludedMaterial {k a b : Nat}
    (C : TexActualR6FirstDirectFixedBanksMaterial k a b)
    (high : Fin a→Bool) (choice : C.choose=texActualFirstIngressChoiceTableMaterial high)
    (c : Configuration (texActualR6FirstDirectStageModeCountMaterial k) a b)
    (paid e : Nat) (scale : 0<e)
    (earlier : ∀ t<paid,(run C.stage c t).state≠
      phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (hit : (run C.stage c paid).state=
      phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (chart : ∀ i<2^e,high ((run C.stage c paid).tapeA
      ((run C.stage c paid).headA+Int.ofNat i))=decide (i+1=2^e))
    (ownsA ownsB : Int→Prop)
    (visits : ∀ t≤paid,ownsA (run C.stage c t).headA ∧ ownsB (run C.stage c t).headB) :
    let _n:=texActualR6FirstDirectStageModeCountMaterial k
    let full:=texActualR6FirstDirectFixedIngressTableMaterial C
    let R:=run full (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 c)))
    ∀ t,(R t).state≠texActualR6FirstDirectZeroTerminalMaterial k := by
  intro n full R
  let y:=run C.stage c paid
  let picked : Configuration 3 a b:=⟨if e=0 then 1 else 2,y.tapeA,y.tapeB,y.headA,y.headB⟩
  have select : picked.state=2 := by simp [picked,Nat.ne_of_gt scale]
  obtain ⟨pre,pick,_⟩:=texActualFirstIngressChoicePrefixMountedMaterial C high choice c
    paid e earlier hit chart ownsA ownsB visits
  have selected : R (paid+1)=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceNewCfg n picked)) := pick
  have concat (u v : Nat) : R (u+v)=run full (R u) v := by
    induction v with
    | zero => rfl
    | succ v ih =>
      change step full (R (u+v))=step full (run full (R u) v)
      rw [ih]
  intro t bad
  by_cases old : t≤paid
  · have hp : R t=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 (run C.stage c t))) :=
      pre t old
    rw [hp] at bad
    have val:=congrArg Fin.val bad
    change (run C.stage c t).state.val=n+3+35+12 at val
    have fit : (run C.stage c t).state.val<n := (run C.stage c t).state.isLt
    omega
  · by_cases atChoice : t=paid+1
    · rw [atChoice,selected] at bad
      have val:=congrArg Fin.val bad
      change n+picked.state.val=n+3+35+12 at val
      rw [select] at val
      omega
    · let j:=t-(paid+1)
      have jp : 0<j := by dsimp [j]; omega
      have time : paid+1+j=t := by dsimp [j]; omega
      have h:=concat (paid+1) j
      rw [selected] at h
      have after:=texActualFirstIngressPositiveFromPaidChoiceMaterial C picked select (j-1)
      rw [show j-1+1=j by omega] at after
      have eq:=h.trans after
      rw [time] at eq
      rw [eq] at bad
      have val:=congrArg Fin.val bad
      let seed:=phaseSpliceView (0:Fin 35) picked
      change n+3+(run C.positive seed j).state.val=n+3+35+12 at val
      have fit : (run C.positive seed j).state.val<35 := (run C.positive seed j).state.isLt
      omega

/-- The corresponding genuine zero branch can never enter the
positive 35-mode block. All earlier ticks are the actual stage and
paid physical selector, not supplied future endpoint states. -/
theorem texActualFirstIngressZeroOtherTerminalExcludedMaterial {k a b : Nat}
    (C : TexActualR6FirstDirectFixedBanksMaterial k a b)
    (high : Fin a→Bool) (choice : C.choose=texActualFirstIngressChoiceTableMaterial high)
    (c : Configuration (texActualR6FirstDirectStageModeCountMaterial k) a b)
    (paid e : Nat) (scale : e=0)
    (earlier : ∀ t<paid,(run C.stage c t).state≠
      phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (hit : (run C.stage c paid).state=
      phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (chart : ∀ i<2^e,high ((run C.stage c paid).tapeA
      ((run C.stage c paid).headA+Int.ofNat i))=decide (i+1=2^e))
    (ownsA ownsB : Int→Prop)
    (visits : ∀ t≤paid,ownsA (run C.stage c t).headA ∧ ownsB (run C.stage c t).headB) :
    let _n:=texActualR6FirstDirectStageModeCountMaterial k
    let full:=texActualR6FirstDirectFixedIngressTableMaterial C
    let R:=run full (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 c)))
    ∀ t,(R t).state≠texActualR6FirstDirectPositiveTerminalMaterial k := by
  intro n full R
  let y:=run C.stage c paid
  let picked : Configuration 3 a b:=⟨if e=0 then 1 else 2,y.tapeA,y.tapeB,y.headA,y.headB⟩
  have select : picked.state=1 := by simp [picked,scale]
  obtain ⟨pre,pick,_⟩:=texActualFirstIngressChoicePrefixMountedMaterial C high choice c
    paid e earlier hit chart ownsA ownsB visits
  have selected : R (paid+1)=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceNewCfg n picked)) := pick
  have concat (u v : Nat) : R (u+v)=run full (R u) v := by
    induction v with
    | zero => rfl
    | succ v ih =>
      change step full (R (u+v))=step full (run full (R u) v)
      rw [ih]
  intro t bad
  by_cases old : t≤paid
  · have hp : R t=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 (run C.stage c t))) :=
      pre t old
    rw [hp] at bad
    have val:=congrArg Fin.val bad
    change (run C.stage c t).state.val=n+3+34 at val
    have fit : (run C.stage c t).state.val<n := (run C.stage c t).state.isLt
    omega
  · by_cases atChoice : t=paid+1
    · rw [atChoice,selected] at bad
      have val:=congrArg Fin.val bad
      change n+picked.state.val=n+3+34 at val
      rw [select] at val
      omega
    · let j:=t-(paid+1)
      have jp : 0<j := by dsimp [j]; omega
      have time : paid+1+j=t := by dsimp [j]; omega
      have h:=concat (paid+1) j
      rw [selected] at h
      have after:=texActualFirstIngressZeroFromPaidChoiceMaterial C picked select (j-1)
      rw [show j-1+1=j by omega] at after
      have eq:=h.trans after
      rw [time] at eq
      rw [eq] at bad
      have val:=congrArg Fin.val bad
      let seed:=phaseSpliceView (0:Fin 13) picked
      change n+3+35+(run C.zero seed j).state.val=n+3+34 at val
      omega

end TwoTapes.Physical.Preparation
