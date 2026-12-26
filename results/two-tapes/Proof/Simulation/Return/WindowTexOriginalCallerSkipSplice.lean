module
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Reuse the real old gate as one paid caller-departure instruction.
The original old and new control widths are unchanged. -/
def texOriginalCallerSkipSplice {n m a b : Nat} (old : Table n a b) (next : Table m a b)
    (handoff : Fin n) (launch : Fin m) : Table (n+m) a b :=
  fun q x y=>if q=phaseSpliceOldMode m handoff then
    ⟨phaseSpliceNewMode n launch,x,y,.stay,.left⟩
    else phaseSpliceTable old next handoff launch q x y

theorem texOriginalCallerSkipSpliceMeasured {n m a b : Nat} (old : Table n a b) (next : Table m a b)
    (c : Configuration n a b) (t₁ t₂ : Nat) (handoff : Fin n) (launch stop : Fin m)
    (A B C D : Int) (ownsA ownsB : Int→Prop)
    (first : ReadOnlyBankRun old c t₁ handoff A B ownsA ownsB)
    (second : ReadOnlyBankRun next ⟨launch,c.tapeA,c.tapeB,A,B-1⟩ t₂ stop C D ownsA ownsB) :
    ReadOnlyBankRun (texOriginalCallerSkipSplice old next handoff launch)
      (phaseSpliceOldCfg m c) (t₁+1+t₂) (phaseSpliceNewMode n stop) C D ownsA ownsB := by
  let T := texOriginalCallerSkipSplice old next handoff launch
  let R := run T (phaseSpliceOldCfg m c)
  let seed₂ : Configuration m a b := ⟨launch,c.tapeA,c.tapeB,A,B-1⟩
  have oldRow (q : Fin n) (x : Fin a) (y : Fin b) (other : q≠handoff) :
      let row := old q x y
      T (phaseSpliceOldMode m q) x y =
        ⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have lo : (phaseSpliceOldMode m q).val<n := q.isLt
    have index : (⟨(phaseSpliceOldMode m q).val,lo⟩ : Fin n)=q := Fin.ext rfl
    have off : phaseSpliceOldMode m q ≠ phaseSpliceOldMode m handoff := by
      intro eq
      apply other
      exact Fin.ext (congrArg (fun z : Fin (n+m)=>z.val) eq)
    unfold T texOriginalCallerSkipSplice
    rw [ite_eq_right off]
    unfold phaseSpliceTable
    rw [dite_eq_left lo]
    dsimp only
    rw [index,ite_eq_right other]
  have newRow (q : Fin m) (x : Fin a) (y : Fin b) :
      let row := next q x y
      T (phaseSpliceNewMode n q) x y =
        ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have outside : ¬(phaseSpliceNewMode n q).val<n := by
      change ¬(n+q.val<n)
      omega
    have index (bound : (phaseSpliceNewMode n q).val-n<m) :
        (⟨(phaseSpliceNewMode n q).val-n,bound⟩ : Fin m)=q := by
      apply Fin.ext
      change n+q.val-n=q.val
      omega
    have off : phaseSpliceNewMode n q ≠ phaseSpliceOldMode m handoff := by
      intro eq
      have v := congrArg (fun z : Fin (n+m)=>z.val) eq
      change n+q.val=handoff.val at v
      have h:=handoff.isLt
      omega
    unfold T texOriginalCallerSkipSplice
    rw [ite_eq_right off]
    unfold phaseSpliceTable
    rw [dite_eq_right outside]
    dsimp only
    rw [index]
  have oldStep (x : Configuration n a b) (other : x.state≠handoff) :
      step T (phaseSpliceOldCfg m x)=phaseSpliceOldCfg m (step old x) := by
    have row := oldRow x.state (x.tapeA x.headA) (x.tapeB x.headB) other
    dsimp only at row
    unfold step phaseSpliceOldCfg
    dsimp only
    rw [row]
  have newStep (x : Configuration m a b) :
      step T (phaseSpliceNewCfg n x)=phaseSpliceNewCfg n (step next x) := by
    have row := newRow x.state (x.tapeA x.headA) (x.tapeB x.headB)
    dsimp only at row
    unfold step phaseSpliceNewCfg
    dsimp only
    rw [row]
  have before (t : Nat) (ht : t≤t₁) : R t=phaseSpliceOldCfg m (run old c t) := by
    induction t with
    | zero=>rfl
    | succ t ih=>
      have pre : t<t₁ := (Nat.lt_succ_self t).trans_le ht
      change step T (R t)=phaseSpliceOldCfg m (step old (run old c t))
      rw [ih pre.le]
      exact oldStep _ (first.1 t pre)
  have atSkip : R (t₁+1)=phaseSpliceNewCfg n seed₂ := by
    change step T (R t₁)=_
    rw [before t₁ le_rfl,first.2.1]
    have echo {w : Nat} (f : Int→Fin w) (z : Int) : overwrite f z (f z)=f := by
      funext i
      by_cases eq : i=z <;> simp [overwrite,eq]
    unfold step phaseSpliceOldCfg phaseSpliceNewCfg T texOriginalCallerSkipSplice seed₂
    dsimp only
    rw [ite_eq_left rfl,echo,echo]
    simp only [Motion.delta,Int.add_zero]
    rw [Int.sub_eq_add_neg]
  have after (i : Nat) : R (t₁+1+i)=phaseSpliceNewCfg n (run next seed₂ i) := by
    induction i with
    | zero=>exact atSkip
    | succ i ih=>
      change step T (R (t₁+1+i))=phaseSpliceNewCfg n (step next (run next seed₂ i))
      rw [ih]
      exact newStep _
  refine ⟨?_,?_,?_⟩
  · intro t small eq
    by_cases early : t≤t₁
    · have pe := congrArg (fun q : Configuration (n+m) a b => q.state.val) (before t early)
      have v := congrArg (fun u : Fin (n+m) => u.val) eq
      change (R t).state.val=n+stop.val at v
      change (R t).state.val=(run old c t).state.val at pe
      have sz := (run old c t).state.isLt
      omega
    · let i:=t-(t₁+1)
      have time : t₁+1+i=t := by dsimp [i]; omega
      have e := after i
      rw [time] at e
      change (R t).state=phaseSpliceNewMode n stop at eq
      rw [e] at eq
      have v := congrArg (fun u : Fin (n+m) => u.val) eq
      change n+(run next seed₂ i).state.val=n+stop.val at v
      exact second.1 i (by dsimp [i]; omega) (Fin.ext (Nat.add_left_cancel v))
  · exact (after t₂).trans (congrArg (phaseSpliceNewCfg n) second.2.1)
  · intro t bound
    by_cases early : t≤t₁
    · have e:=before t early
      exact ⟨(congrArg (fun q : Configuration (n+m) a b => q.headA) e).symm ▸ (first.2.2 t early).1,
        (congrArg (fun q : Configuration (n+m) a b => q.headB) e).symm ▸ (first.2.2 t early).2⟩
    · let i:=t-(t₁+1)
      have time : t₁+1+i=t := by dsimp [i]; omega
      have e:=after i
      rw [time] at e
      exact ⟨(congrArg (fun q : Configuration (n+m) a b => q.headA) e).symm ▸ (second.2.2 i (by dsimp [i]; omega)).1,
        (congrArg (fun q : Configuration (n+m) a b => q.headB) e).symm ▸ (second.2.2 i (by dsimp [i]; omega)).2⟩

end TwoTapes.Physical.Preparation
