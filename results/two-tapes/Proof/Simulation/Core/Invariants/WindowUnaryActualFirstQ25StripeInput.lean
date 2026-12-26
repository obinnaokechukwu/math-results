module
public import WindowUnaryActualFrameLowHighFromLiteralCount
public import WindowTexQ25ReverseLowChart

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem unaryActualFirstQ25StripeInput {a b pa pb p : Nat}
    {U : UnaryCountCodec a b pa pb} (V : UnaryCountRulerView U)
    (C : UnaryFramePaintCodec a b p) (same : C.lowB=V.lowB)
    (ab ba : Table 6 a b) (banks : unaryCountLocalBankLaw V ab ba)
    (s : Nat) (c : Configuration 21 a b) (positive : 0<s) (entry : c.state=0)
    (head : unaryCountHeader U c.tapeB c.headB s)
    (ownsA ownsB scratchA scratchB countLease : Int → Prop)
    (frameA : ∀ i : Nat, i<2^s → ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i))
    (frameB : ∀ i : Nat, i<2^s → ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i))
    (headerCount : ∀ i : Nat, i<s → countLease (unaryCountAddress c.headB i))
    (countLow : ∀ y v, V.lowB (U.putCount y v)=V.lowB y)
    (countHigh : ∀ y v, V.highB (U.putCount y v)=V.highB y) :
    let L := 2^s
    let clock := unaryCountCompleteAt s
    let O := unaryCountTable U ab ba
    let P := unaryPainterContTable O V.highB false
    let R := run (unaryFramePaintTable P C) (unaryFramePaintOldCfg (unaryPainterOldCfg c))
    let q9 := run O c clock
    let q25 := R (clock+L+L)
    (∀ t<clock+L+L, (R t).state≠25) ∧ q25.state=25 ∧
    q25.headA=c.headA+Int.ofNat (L-1) ∧ q25.headB=c.headB ∧
    (∀ i : Nat, i<L → C.lowA (q25.tapeA (q25.headA-Int.ofNat i))=decide (i+1=L)) ∧
    (∀ j<L, let z := c.headA+Int.ofNat j
      q25.tapeA z=C.stampA (q9.tapeA z) (decide (j=0)) (decide (j+1=L))) := by
  intro L clock O P R q9 q25
  obtain ⟨_,_,_,before25,at25,headA25,headB25,_,painted⟩ :=
    unaryActualFrameLowHighFromLiteralCount V C same ab ba banks s c positive entry head
      ownsA ownsB scratchA scratchB countLease frameA frameB headerCount countLow countHigh
  have chart (j : Nat) (hj : j<L) :
      C.lowA (q25.tapeA (c.headA+Int.ofNat j))=decide (j=0) := by
    have write : q25.tapeA (c.headA+Int.ofNat j)=
        C.stampA (q9.tapeA (c.headA+Int.ofNat j)) (decide (j=0)) (decide (j+1=L)) := painted j hj
    rw [write,C.wroteLow]
  exact ⟨before25,at25,headA25,headB25,
    q25ReverseLowChart C.lowA q25.tapeA c.headA q25.headA L (Nat.two_pow_pos s) headA25 chart,painted⟩

end TwoTapes.Physical.Preparation
