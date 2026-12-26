module
public import WindowTexActualDirectSuffixThreePredicateLaneCycleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texOriginalDirectSuffixCopyEmbed {a b : Nat} (c : Configuration 2 a b) : Configuration 11 a b :=
  ⟨if c.state=1 then 7 else 6,c.tapeA,c.tapeB,c.headA,c.headB⟩

def texOriginalDirectSuffixHomeEmbed {a b : Nat} (c : Configuration 3 a b) : Configuration 11 a b :=
  ⟨⟨8+c.state.val,by have h := c.state.isLt; omega⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩

theorem texOriginalDirectSuffixCycleCopyReplay {a b : Nat}
    (mark : Fin b → Bool) (shortLow shortHigh slotLow : Fin a → Bool)
    (copy : Table 2 a b) (home last : Fin b → Bool) (c : Configuration 2 a b)
    (paid : Nat) (early : ∀ t<paid,(run copy c t).state=0) :
    let T := texActualDirectSuffixThreePredicateLaneCycleTable mark shortLow shortHigh slotLow copy home last
    ∀ t≤paid,run T (texOriginalDirectSuffixCopyEmbed c) t=
      texOriginalDirectSuffixCopyEmbed (run copy c t) := by
  intro T t bound
  induction t with
  | zero => rfl
  | succ t ih =>
    let x := run copy c t
    let r := copy x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have mode : x.state=0 := early t (by omega)
    have image : (texOriginalDirectSuffixCopyEmbed x).state=6 := by
      simp [texOriginalDirectSuffixCopyEmbed,mode]
    have row : T (texOriginalDirectSuffixCopyEmbed x).state (x.tapeA x.headA) (x.tapeB x.headB)=
        ⟨if r.state=1 then 7 else 6,r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
      rw [image]
      have h : copy 0 (x.tapeA x.headA) (x.tapeB x.headB)=r := by unfold r; rw [mode]
      unfold T texActualDirectSuffixThreePredicateLaneCycleTable
      rw [dite_eq_right (by decide : ¬(6:Fin 11).val<6),ite_eq_left (by decide : (6:Fin 11).val=6),h]
    change step T (run T (texOriginalDirectSuffixCopyEmbed c) t)=texOriginalDirectSuffixCopyEmbed (step copy x)
    rw [ih (by omega)]
    unfold step
    change (⟨_,_,_,_,_⟩ : Configuration 11 a b)=_
    have actualRow : T (texOriginalDirectSuffixCopyEmbed x).state
        ((texOriginalDirectSuffixCopyEmbed x).tapeA (texOriginalDirectSuffixCopyEmbed x).headA)
        ((texOriginalDirectSuffixCopyEmbed x).tapeB (texOriginalDirectSuffixCopyEmbed x).headB)=
        ⟨if r.state=1 then 7 else 6,r.writeA,r.writeB,r.moveA,r.moveB⟩ := row
    rw [actualRow]
    rfl

theorem texOriginalDirectSuffixCycleHomeReplay {a b : Nat}
    (mark : Fin b → Bool) (shortLow shortHigh slotLow : Fin a → Bool)
    (copy : Table 2 a b) (home last : Fin b → Bool) (c : Configuration 3 a b)
    (paid : Nat) (early : ∀ t<paid,(run (texDirectSuffixStationaryInletTable home last) c t).state≠2) :
    let T := texActualDirectSuffixThreePredicateLaneCycleTable mark shortLow shortHigh slotLow copy home last
    ∀ t≤paid,run T (texOriginalDirectSuffixHomeEmbed c) t=
      texOriginalDirectSuffixHomeEmbed (run (texDirectSuffixStationaryInletTable home last) c t) := by
  intro T t bound
  induction t with
  | zero => rfl
  | succ t ih =>
    let x := run (texDirectSuffixStationaryInletTable home last) c t
    let z := texOriginalDirectSuffixHomeEmbed x
    let r := texDirectSuffixStationaryInletTable home last x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have no : x.state≠2 := early t (by omega)
    have val : z.state.val=8+x.state.val := rfl
    have live : z.state.val<10 := by
      have cap := x.state.isLt
      have nh : x.state.val≠2 := fun h=>no (Fin.ext h)
      omega
    have row : T z.state (x.tapeA x.headA) (x.tapeB x.headB)=
        ⟨⟨8+r.state.val,by have h := r.state.isLt; omega⟩,r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
      unfold T texActualDirectSuffixThreePredicateLaneCycleTable
      rw [dite_eq_right (by omega : ¬z.state.val<6),ite_eq_right (by omega : z.state.val≠6),
        ite_eq_right (by omega : z.state.val≠7),dite_eq_left live]
      have same : (⟨z.state.val-8,by omega⟩ : Fin 3)=x.state := by
        apply Fin.ext
        change z.state.val-8=x.state.val
        omega
      exact congrArg (fun q : Fin 3=>
        let u:=texDirectSuffixStationaryInletTable home last q (x.tapeA x.headA) (x.tapeB x.headB)
        (⟨⟨8+u.state.val,by have h := u.state.isLt; omega⟩,
          u.writeA,u.writeB,u.moveA,u.moveB⟩ : Instruction 11 a b)) same
    change step T (run T (texOriginalDirectSuffixHomeEmbed c) t)=
      texOriginalDirectSuffixHomeEmbed (step (texDirectSuffixStationaryInletTable home last) x)
    rw [ih (by omega)]
    change step T z=_
    unfold step
    change (⟨_,_,_,_,_⟩ : Configuration 11 a b)=_
    have actualRow : T z.state (z.tapeA z.headA) (z.tapeB z.headB)=
        ⟨⟨8+r.state.val,by have h := r.state.isLt; omega⟩,r.writeA,r.writeB,r.moveA,r.moveB⟩ := row
    rw [actualRow]
    rfl

end TwoTapes.Physical.Preparation
