module
public import WindowUnaryLiteralSecondRulerFromCorrectedExit

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One fixed predicate of finite controller modes, independent
of the input ruler exponent. -/
def literalSecondCopyGate (q : Fin 138) : Prop :=
  q=116 ∨ q=literalSecondNewMode 9

instance (q : Fin 138) : Decidable (literalSecondCopyGate q) :=
  inferInstanceAs (Decidable (q=116 ∨ q=literalSecondNewMode 9))

/-- Before the actual second-ruler result, the branch that was
not selected cannot trigger the copy. The original prefix stays
below 116; the positive bank stays in the disjoint ≥117 range. -/
theorem literalSecondRulerOtherGateExcluded
    {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (ha : 0<a) (hb : 0<b) (S : LiteralShortCopyFields (p := p) U)
    (old : Table 116 a (UnitRulerB b)) (c : Configuration 116 a (UnitRulerB b))
    (tagsA tagsCount tagsB : Int → Fin 4) (first e : Nat)
    (earlier : ∀ t<first, (run old c t).state≠114 ∧ (run old c t).state≠115)
    (ready : (run old c first).state=(if e=0 then 115 else 114)) :
    let wide := consumedInnerPositive b hb
    let second := literalSecondShortMachine ha hb S
    let oldWide := literalSecondRulerLift ha wide old
    let input := literalSecondRulerDecorate ha wide tagsA tagsCount tagsB c
    let T := literalSecondRulerDispatch wide oldWide second
    let R := run T (literalSecondOldCfg input)
    let stop := first+1+(if e=0 then 0 else unaryCountCompleteAt e)
    (∀ t<stop, (R t).state≠(if e=0 then literalSecondNewMode 9 else 116)) := by
  intro wide second oldWide input T R stop
  have widen (t : Nat) : run oldWide input t=
      literalSecondRulerDecorate ha wide tagsA tagsCount tagsB (run old c t) :=
    literalSecondRulerLiftRun ha wide old tagsA tagsCount tagsB c t
  have past (t : Nat) (small : t<first) : (run oldWide input t).state≠114 ∧
      (run oldWide input t).state≠115 := by
    rw [widen]
    exact earlier t small
  have replay := literalSecondDispatchPrefix wide oldWide second input first past
  have bound (t : Nat) (small : t≤first) : (R t).state.val<116 := by
    have row : R t=literalSecondOldCfg (run oldWide input t) := replay t small
    rw [row]
    exact (run oldWide input t).state.isLt
  intro t small
  by_cases zero : e=0
  · have tOld : t≤first := by
      have finish : stop=first+1 := by simp [stop,zero]
      omega
    rw [ite_eq_left zero]
    intro h
    have values := congrArg (fun q : Fin 138 => q.val) h
    have h' : (R t).state.val=126 := values
    have below := bound t tOld
    omega
  · rw [ite_eq_right zero]
    intro eq
    by_cases tOld : t≤first
    · have values : (R t).state.val=116 := congrArg (fun q : Fin 138 => q.val) eq
      have below := bound t tOld
      omega
    · have positive : (run oldWide input first).state=114 := by
        rw [widen]
        exact ready.trans (ite_eq_right zero)
      have trace := literalSecondDispatchPositive wide oldWide second input first past positive
      have clock : first+1+(t-(first+1))=t := by omega
      let x := run oldWide input first
      let seed : Configuration 21 (ConsumedPackedA a) (ConsumedPackedB (UnitRulerB b)) :=
        ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
      have row : R (first+1+(t-(first+1)))=literalSecondNewCfg (run second seed (t-(first+1))) :=
        trace (t-(first+1))
      rw [← clock,row] at eq
      have values := congrArg (fun q : Fin 138 => q.val) eq
      change 117+_ = 116 at values
      omega

end TwoTapes.Physical.Preparation
