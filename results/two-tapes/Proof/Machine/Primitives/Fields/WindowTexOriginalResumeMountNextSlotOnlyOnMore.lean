module
public import WindowTexOriginalResumeNextSlotLowFromActualPaintedFrame
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A real fixed same-table branch. The measured successor first hit
installs the actual next-slot seek; the actual last decision remains
an old terminal and does not run even one successor tick. -/
theorem texOriginalResumeMountNextSlotOnlyOnMore {n a b : Nat}
    (counter : Table n a b) (seed : Configuration n a b) (clock width : Nat)
    (more last : Fin n)
    (before : ∀ t<clock,(run counter seed t).state≠more)
    (low : Fin a → Bool) (nextA parkedB : Int)
    (ownsA ownsB : Int → Prop)
    (ownsPrefix : ∀ t≤clock,ownsA (run counter seed t).headA ∧ ownsB (run counter seed t).headB)
    (held : (run counter seed clock).headB=parkedB)
    (actualMore : (run counter seed clock).state=more →
      ReadOnlyBankRun (texOriginalResumeNextSlotLowTable low)
        (phaseSpliceView (0 : Fin 3) (run counter seed clock)) (1+width) 2 nextA parkedB ownsA ownsB) :
    let next := texOriginalResumeNextSlotLowTable (b:=b) low
    let T := phaseSpliceTable counter next more (0 : Fin 3)
    let R := run T (phaseSpliceOldCfg 3 seed)
    let y := run counter seed clock
    (∀ t≤clock,R t=phaseSpliceOldCfg 3 (run counter seed t)) ∧
    (y.state=last → (R clock).state=phaseSpliceOldMode 3 last ∧ (R clock).headB=parkedB) ∧
    (y.state=more →
      R (clock+(1+width))=⟨phaseSpliceNewMode n (2 : Fin 3),y.tapeA,y.tapeB,nextA,parkedB⟩ ∧
      ∀ t≤clock+(1+width),ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro next T R y
  have oldRow (q : Fin n) (x : Fin a) (z : Fin b) (away : q≠more) :
      let r := counter q x z
      T (phaseSpliceOldMode 3 q) x z=
        ⟨phaseSpliceOldMode 3 r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
    intro r
    have inside : (phaseSpliceOldMode 3 q).val<n := q.isLt
    have index : (⟨(phaseSpliceOldMode 3 q).val,inside⟩ : Fin n)=q := Fin.ext rfl
    unfold T phaseSpliceTable
    rw [dite_eq_left inside]
    dsimp only
    rw [index,ite_eq_right away]
  have prefRun (t : Nat) (cap : t≤clock) : R t=phaseSpliceOldCfg 3 (run counter seed t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let x := run counter seed t
      change step T (R t)=phaseSpliceOldCfg 3 (step counter x)
      rw [ih (by omega)]
      have h := oldRow x.state (x.tapeA x.headA) (x.tapeB x.headB) (before t (by omega))
      unfold step phaseSpliceOldCfg
      dsimp only at h ⊢
      rw [h]
  refine ⟨prefRun,?_,?_⟩
  · intro stop
    have state : (R clock).state=phaseSpliceOldMode 3 last := by
      rw [prefRun clock (Nat.le_refl _)]
      exact congrArg (phaseSpliceOldMode 3) stop
    refine ⟨state,?_⟩
    rw [prefRun clock (Nat.le_refl _)]
    exact held
  · intro go
    have paid := actualMore go
    obtain ⟨_,after⟩ := runPhaseSpliceAtFirst counter next more (0 : Fin 3) seed clock go before
    have final : R (clock+(1+width))=
        ⟨phaseSpliceNewMode n (2 : Fin 3),y.tapeA,y.tapeB,nextA,parkedB⟩ := by
      have eq := after width
      rw [Nat.add_comm width 1] at eq
      exact eq.trans (congrArg (phaseSpliceNewCfg n) paid.2.1)
    refine ⟨final,?_⟩
    intro t cap
    by_cases oldTime : t≤clock
    · rw [prefRun t oldTime]
      exact ownsPrefix t oldTime
    · let u := t-clock-1
      have pay : clock+(u+1)=t := by dsimp [u]; omega
      have within : u+1≤1+width := by dsimp [u]; omega
      have q := after u
      rw [pay] at q
      change R t=phaseSpliceNewCfg n (run next (phaseSpliceView (0:Fin 3) y) (u+1)) at q
      rw [q]
      exact paid.2.2 (u+1) within

end TwoTapes.Physical.Preparation
