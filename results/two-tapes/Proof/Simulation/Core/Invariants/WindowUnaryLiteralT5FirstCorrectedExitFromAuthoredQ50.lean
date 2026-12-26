module
public import WindowUnaryLiteralSameAlphabetCorrectedExitFirst
public import WindowUnaryLiteralT5AuthoredQ50ThroughTrims

public section
namespace TwoTapes.Physical.Preparation

/-- Locate the actual first corrected 114/115 boundary of the same
T5 run after the original trims, for the next original dispatcher.
This conditional theorem starts from an actually authored q50. -/
theorem literalT5FirstCorrectedExitFromAuthoredQ50 {a b pa pb k : Nat}
    {U : UnaryCountCodec a b pa pb} (S : LiteralShortCopyFields (p := k) U)
    (hold : ∀ (w : Fin b) (v : Bool), S.live (U.putCount w v)=S.live w ∧
      S.first (U.putCount w v)=S.first w ∧ S.last (U.putCount w v)=S.last w)
    (old : Table 29 a b) (c : Configuration 102 a b) (q50 s : Nat) (positive : 0<s)
    (ownsA ownsB scratchB : Int → Prop) :
    let bank := literalScaleCycleTable S
    let T := unaryBReturnShortTable old
      (literalShortCopyInstall (literalShortCopyTable S) (literalShortCycleSuffix bank))
    let x := run T c q50
    x.state=50 →
    unaryCountHeader U x.tapeB x.headB s →
    literalShortExtent S x.headB x.tapeB s →
    unaryLiveCount (unaryHalfOldLive U x.tapeB x.headB) s=s →
    ownsA x.headA →
    (∀ i<s, ownsB (unaryCountAddress x.headB i)) →
    (∀ i<s, scratchB (unaryCountAddress x.headB i)) →
    let h := unaryHalvingDepth s
    let m := s-h/5
    let e := texShortExponent s
    let R := run (literalFinalQ100Table T (literalExtraTrimTable S)) (literalFinalPrefixCfg c)
    ∃ first≤q50+literalScaleClock s h+2*s+1+extraTrimClock m,
      let z := R first
      (∀ t<first, (R t).state≠114 ∧ (R t).state≠115) ∧
      z.state=(if e=0 then 115 else 114) ∧ z.headA=x.headA ∧ z.headB=x.headB ∧ z.tapeA=x.tapeA ∧
      literalShortExtent S z.headB z.tapeB e ∧ unaryCountHeader U z.tapeB z.headB s ∧
      unaryLiveCount (unaryHalfOldLive U z.tapeB z.headB) s=0 := by
  intro _bank T x at50 header extent initial anchor read write h m e R
  obtain ⟨q100,bound,_,mode,headA,headB,tapeA,short,keptHeader,zero,_⟩ :=
    literalT5FromAuthoredQ50ThroughTrims S hold old c q50 s positive ownsA ownsB scratchB
      at50 header extent initial anchor read write
  let finish := q100+1+extraTrimClock m
  have seen : (R finish).state=literalFinalSuffixMode (if m≤2 then 13 else 12) := mode
  have observed : (R finish).state=114 ∨ (R finish).state=115 := by
    by_cases little : m≤2
    · right; rw [seen,ite_eq_left little]; rfl
    · left; rw [seen,ite_eq_right little]; rfl
  obtain ⟨first,furthest,prior,eq⟩ :=
    literalSameAlphabetCorrectedExitFirst S T (literalFinalPrefixCfg c) finish observed
  have aligned : R first=R finish := eq
  refine ⟨first,?_,prior,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [finish] at furthest
    change q100≤q50+literalScaleClock s h+2*s at bound
    omega
  · have formula : e=m-2 := tex_short_exponent_eq_remaining_minus_two s positive
    rw [aligned,seen]
    by_cases little : m≤2
    · have zeroE : e=0 := by omega
      rw [ite_eq_left little,ite_eq_left zeroE]
      rfl
    · have posE : e≠0 := by omega
      rw [ite_eq_right little,ite_eq_right posE]
      rfl
  · rw [aligned]; exact headA
  · rw [aligned]; exact headB
  · rw [aligned]; exact tapeA
  · rw [aligned,show (R finish).headB=x.headB from headB]; exact short
  · rw [aligned,show (R finish).headB=x.headB from headB]; exact keptHeader
  · rw [aligned,show (R finish).headB=x.headB from headB]; exact zero

end TwoTapes.Physical.Preparation
