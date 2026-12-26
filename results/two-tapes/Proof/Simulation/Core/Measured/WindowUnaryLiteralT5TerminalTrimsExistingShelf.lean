module
public import WindowUnaryLiteralFinalQ100Chronology
public import WindowUnaryLiteralTwoSaturatedTrims

public section
namespace TwoTapes.Physical.Preparation

/-- The real stationary q100 edge and two saturated trims on the
existing T5 alphabet. The output is still T5, not child return. -/
theorem literalT5TerminalTrimsOnExistingShelf {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p:=k) U) (old : Table 102 a b) (c : Configuration 102 a b)
    (first m : Nat) (positive : 0<m)
    (earlier : ∀ t<first, (run old c t).state≠100)
    (hit : (run old c first).state=100)
    (extent : let x := run old c first; literalShortExtent S x.headB x.tapeB m)
    (ownsA ownsB writeShort : Int → Prop)
    (anchor : ownsA (run old c first).headA)
    (read : ∀ i<m, ownsB (unaryCountAddress (run old c first).headB i))
    (write : ∀ i<m, writeShort (unaryCountAddress (run old c first).headB i)) :
    let x := run old c first
    let T := literalFinalQ100Table old (literalExtraTrimTable S)
    let R := run T (literalFinalPrefixCfg c)
    let y := R (first+1+extraTrimClock m)
    (∀ t≤first, R t=literalFinalPrefixCfg (run old c t)) ∧
    y.state=literalFinalSuffixMode (if m≤2 then 13 else 12) ∧
    y.headA=x.headA ∧ y.headB=x.headB ∧ y.tapeA=x.tapeA ∧
    literalShortExtent S x.headB y.tapeB (m-2) ∧
    (∀ z, U.keepB (y.tapeB z)=U.keepB (x.tapeB z) ∧
      U.consumed (y.tapeB z)=U.consumed (x.tapeB z) ∧ S.keep (y.tapeB z)=S.keep (x.tapeB z)) ∧
    (m≤2 → S.live (y.tapeB x.headB)=false ∧
      S.first (y.tapeB x.headB)=false ∧ S.last (y.tapeB x.headB)=false) := by
  intro x _T _R y
  let seed : Configuration 5 a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  let out := run (literalExtraTrimTable S) (literalExtraTrimLift 0 seed) (extraTrimClock m)
  have range : LiteralExtraTrimResult S m seed out :=
    literalTwoExtraTrims S m seed positive rfl extent ownsA ownsB writeShort anchor read write
  obtain ⟨prefixTrace,after⟩ := literalFinalQ100Chronology old (literalExtraTrimTable S) c first earlier hit
  have finish : y=literalFinalSuffixCfg out := after (extraTrimClock m)
  refine ⟨prefixTrace,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [finish]
    exact congrArg literalFinalSuffixMode range.mode
  · rw [finish]; exact range.atA
  · rw [finish]; exact range.atB
  · rw [finish]; exact range.tapeA
  · rw [finish]; exact range.extent
  · rw [finish]; exact range.preserved
  · rw [finish]; exact range.zeroCleared

end TwoTapes.Physical.Preparation
