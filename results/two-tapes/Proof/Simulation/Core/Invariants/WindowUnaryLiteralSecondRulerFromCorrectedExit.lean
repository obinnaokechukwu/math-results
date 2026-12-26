module
public import WindowUnaryLiteralSecondRulerDecoration
public import WindowUnaryLiteralSecondRulerDispatch
public import WindowUnaryLiteralSecondRulerLocalSchedule

public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The positive and zero branches of the second ruler run on the
same widened table from the same input. The old raw scale words
are genuinely observed at the first corrected terminal, not
supplied as separate data. The produced ruler is still at the
parent low anchor. -/
theorem literalSecondRulerFromCorrectedExit
    {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (ha : 0<a) (hb : 0<b) (S : LiteralShortCopyFields (p := p) U)
    (old : Table 116 a (UnitRulerB b)) (c : Configuration 116 a (UnitRulerB b))
    (tagsA tagsCount tagsB : Int → Fin 4) (first e : Nat)
    (earlier : ∀ t<first, (run old c t).state≠114 ∧ (run old c t).state≠115)
    (ready : (run old c first).state=(if e=0 then 115 else 114))
    (extent : literalShortExtent S (run old c first).headB
      (fun z => unitRulerOld hb ((run old c first).tapeB z)) e)
    (ownsA ownsB scratchA scratchB : Int → Prop)
    (frameA : ∀ i<2^e, ownsA (unaryCountAddress (run old c first).headA i) ∧
      scratchA (unaryCountAddress (run old c first).headA i))
    (frameB : ∀ i<2^e, ownsB (unaryCountAddress (run old c first).headB i) ∧
      scratchB (unaryCountAddress (run old c first).headB i))
    (writeHeader : ∀ i<e, scratchB (unaryCountAddress (run old c first).headB i)) :
    let wide := consumedInnerPositive b hb
    let second := literalSecondShortMachine ha hb S
    let oldWide := literalSecondRulerLift ha wide old
    let input := literalSecondRulerDecorate ha wide tagsA tagsCount tagsB c
    let T := literalSecondRulerDispatch wide oldWide second
    let R := run T (literalSecondOldCfg input)
    let before := run old c first
    let gate : Fin 138 := if e=0 then 116 else literalSecondNewMode 9
    let ticks := if e=0 then 0 else unaryCountCompleteAt e
    let stop := first+1+ticks
    let x := R stop
    (∀ t<stop, (R t).state≠gate) ∧ x.state=gate ∧
    x.headA=before.headA ∧ x.headB=before.headB ∧
    (∀ i : Int, unitRulerOld ha (x.tapeA i)=before.tapeA i) ∧
    (∀ i : Int, consumedPackedKeepB wide (x.tapeB i)=before.tapeB i) ∧
    (∀ i<2^e, let w := x.tapeB (unaryCountAddress before.headB i)
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧
      rulerHighBit (unitRulerBits w)=decide (i+1=2^e)) ∧ ticks≤12*2^e := by
  intro wide second oldWide input T R before gate ticks stop x
  let D := literalSecondRulerDecorate (s := 116) ha wide tagsA tagsCount tagsB
  let prior := D before
  have widen (t : Nat) : run oldWide input t=D (run old c t) :=
    literalSecondRulerLiftRun ha wide old tagsA tagsCount tagsB c t
  have past (t : Nat) (small : t<first) : (run oldWide input t).state≠114 ∧
      (run oldWide input t).state≠115 := by
    rw [widen]
    exact earlier t small
  have raw : run oldWide input first=prior := widen first
  have actualReady : (run oldWide input first).state=(if e=0 then 115 else 114) := by
    rw [raw]; exact ready
  have heldA (i : Int) : unitRulerOld ha (prior.tapeA i)=before.tapeA i :=
    (unitRulerPackFields ha _ _).1
  have heldB (i : Int) : consumedPackedKeepB wide (prior.tapeB i)=before.tapeB i := by
    unfold prior D literalSecondRulerDecorate consumedPackedKeepB consumedPackedInner
    rw [(unitRulerPackFields (consumedInnerPositive (UnitRulerB b) wide) _ _).1]
    exact (unitRulerPackFields wide _ _).1
  have replayPrefix := literalSecondDispatchPrefix wide oldWide second input first past
  have noOld (t : Nat) (proper : t≤first) (bounds : 116≤gate.val) : (R t).state≠gate := by
    intro h
    have modes := congrArg (fun z : Fin 138 => z.val) h
    have pre : R t=literalSecondOldCfg (run oldWide input t) := replayPrefix t proper
    rw [pre] at modes
    have lt := (run oldWide input t).state.isLt
    change (run oldWide input t).state.val=gate.val at modes
    omega
  by_cases zero : e=0
  · have readyZero : (run oldWide input first).state=115 := by
      rw [actualReady,ite_eq_left zero]
    have endpoint := literalSecondDispatchZero wide oldWide second input first past readyZero
    have clock : ticks=0 := ite_eq_left zero
    have g : gate=116 := ite_eq_left zero
    have final : x=⟨116,prior.tapeA,overwrite prior.tapeB prior.headB
      (consumedPackedSeedB wide (prior.tapeB prior.headB)),prior.headA,prior.headB⟩ := by
      change R (first+1+ticks)=_
      rw [clock,Nat.add_zero]
      simpa only [raw] using endpoint
    have sameCell : overwrite prior.tapeB prior.headB
        (consumedPackedSeedB wide (prior.tapeB prior.headB)) prior.headB=
          consumedPackedSeedB wide (prior.tapeB prior.headB) := by
      simp [overwrite]
    have atCell : ∀ i : Int, consumedPackedKeepB wide (overwrite prior.tapeB prior.headB
        (consumedPackedSeedB wide (prior.tapeB prior.headB)) i)=before.tapeB i := by
      intro i
      by_cases same : i=prior.headB
      · subst i
        rw [sameCell]
        exact (congrArg (unitRulerOld wide)
          (consumedPackedSeedBInner wide (prior.tapeB prior.headB))).trans (heldB prior.headB)
      · rw [show overwrite prior.tapeB prior.headB (consumedPackedSeedB wide (prior.tapeB prior.headB)) i=
            prior.tapeB i from by simp [overwrite,same]]
        exact heldB i
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t ht
      have race : stop=first+1 := by simp [stop,clock]
      exact noOld t (by omega) (by rw [g]; decide)
    · rw [final,g]
    · rw [final]; rfl
    · rw [final]; rfl
    · intro i; rw [final]; exact heldA i
    · intro i; rw [final]; exact atCell i
    · intro i hi
      have one : 2^e=1 := by rw [zero]; rfl
      have only : i=0 := by omega
      subst i
      have offset : unaryCountAddress before.headB 0=prior.headB := by simp [unaryCountAddress,prior,D,literalSecondRulerDecorate]
      rw [final,offset]
      change rulerLowBit (unitRulerBits (overwrite prior.tapeB prior.headB
        (consumedPackedSeedB wide (prior.tapeB prior.headB)) prior.headB))=decide (0=0) ∧
          rulerHighBit (unitRulerBits (overwrite prior.tapeB prior.headB
            (consumedPackedSeedB wide (prior.tapeB prior.headB)) prior.headB))=
              decide (0+1=2^e)
      have bits : unitRulerBits (consumedPackedSeedB wide (prior.tapeB prior.headB))=
          rulerTwoBits true true :=
        (unitRulerPackFields (consumedInnerPositive (UnitRulerB b) wide) _ _).2
      rw [sameCell,bits,one]
      exact rulerTwoBitsRead true true
    · rw [clock]
      exact Nat.zero_le _
  · have pos : 0<e := Nat.pos_of_ne_zero zero
    have readyPositive : (run oldWide input first).state=114 := by
      rw [actualReady,ite_eq_right zero]
    have trace := literalSecondDispatchPositive wide oldWide second input first past readyPositive
    let seed : Configuration 21 (ConsumedPackedA a) (ConsumedPackedB (UnitRulerB b)) :=
      ⟨0,prior.tapeA,prior.tapeB,prior.headA,prior.headB⟩
    let V := literalSecondShortView ha hb S
    let W := literalSecondShortCodec ha hb S
    have proj (i : Int) : unitRulerOld hb (consumedPackedKeepB wide (seed.tapeB i))=
        unitRulerOld hb (before.tapeB i) := congrArg (unitRulerOld hb) (heldB i)
    have head : unaryCountHeader W seed.tapeB seed.headB e :=
      literalSecondShortHeader ha hb S seed.tapeB (fun z => unitRulerOld hb (before.tapeB z))
        seed.headB e proj extent
    obtain ⟨firstR,bounds,mode,atA,atB,_,_,ruler,budget⟩ :=
      literalSecondRulerLocalSchedule ha hb S e seed pos rfl head ownsA ownsB scratchA scratchB
        frameA frameB writeHeader
    have g : gate=literalSecondNewMode 9 := ite_eq_right zero
    have clock : ticks=unaryCountCompleteAt e := ite_eq_right zero
    have atRun (t : Nat) : R (first+1+t)=literalSecondNewCfg (run second seed t) := by
      have eq := trace t
      simpa only [raw] using eq
    have final : x=literalSecondNewCfg (run second seed ticks) := atRun ticks
    have full := bounds (unaryCountCompleteAt e) (Nat.le_refl _)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t ht
      by_cases oldTime : t≤first
      · exact noOld t oldTime (by rw [g]; decide)
      · have fit : first+1+(t-(first+1))=t := by omega
        have elapsed : stop=first+1+unaryCountCompleteAt e := by simp only [stop,clock]
        rw [elapsed] at ht
        have small : t-(first+1)<unaryCountCompleteAt e := by omega
        intro same
        rw [← fit,atRun,g] at same
        have eq := congrArg (fun w : Fin 138 => w.val) same
        change 117+(run second seed (t-(first+1))).state.val=117+9 at eq
        exact firstR _ small (Fin.ext (Nat.add_left_cancel eq))
    · rw [final,g,clock]
      exact congrArg literalSecondNewMode mode
    · rw [final,clock]
      exact atA
    · rw [final,clock]
      exact atB
    · intro i
      rw [final,clock]
      exact (full.2.2.1 i).trans (heldA i)
    · intro i
      rw [final,clock]
      exact (full.2.2.2 i).trans (heldB i)
    · intro i hi
      rw [final,clock]
      exact ruler i hi
    · rw [clock]
      exact budget

end TwoTapes.Physical.Preparation
