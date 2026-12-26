module
public import WindowTexOriginalFixedCarrierQ28MeasuredStripe
public import WindowUnaryActualFirstQ25StripeInput
public import WindowTexPreparedInnerStripeCountHold
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texOriginalFixedCarrierQ28Bank {a b pa pb aRaw bRaw : Nat}
    {U : UnaryCountCodec a b pa pb} (V : UnaryCountRulerView U)
    (C : UnaryFramePaintCodec a b aRaw) (D : UnaryFramePaintCodec b a bRaw)
    (ab ba : Table 6 a b) : Table 29 a b :=
  let old := unaryFramePaintTable (unaryPainterContTable (unaryCountTable U ab ba) V.highB false) C
  unaryBReturnTable (unaryBFieldPaintTable old D) D.lowA

def texOriginalFixedCarrierQ28Cfg {a b : Nat} (c : Configuration 21 a b) : Configuration 29 a b :=
  unaryBReturnOldCfg (unaryBFieldOldCfg (unaryFramePaintOldCfg (unaryPainterOldCfg c)))

/-- Literal measured original count, first A-frame high, B stripe and B home
using existing field lenses on one fixed alphabet. No ConsumedPacked or
header constructor is applied again at runtime or induction depth. -/
theorem texOriginalFixedCarrierActuallyReachesFirstQ28 {a b pa pb aRaw bRaw : Nat}
    {U : UnaryCountCodec a b pa pb} (V : UnaryCountRulerView U)
    (C : UnaryFramePaintCodec a b aRaw) (D : UnaryFramePaintCodec b a bRaw)
    (aPaintMatches : C.lowB=V.lowB) (bPaintMatches : D.lowB=C.lowA)
    (countFields : ∀ x y,D.keepA x=D.keepA y →
      U.keepB x=U.keepB y ∧ U.consumed x=U.consumed y)
    (ab ba : Table 6 a b) (banks : unaryCountLocalBankLaw V ab ba)
    (s : Nat) (c : Configuration 21 a b) (positive : 0<s) (entry : c.state=0)
    (head : unaryCountHeader U c.tapeB c.headB s)
    (ownsA ownsB scratchA scratchB countLease stripeLease : Int → Prop)
    (frameA : ∀ i<2^s,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i))
    (frameB : ∀ i<2^s,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i))
    (headerCount : ∀ i<s,countLease (unaryCountAddress c.headB i))
    (countLow : ∀ y v,V.lowB (U.putCount y v)=V.lowB y)
    (countHigh : ∀ y v,V.highB (U.putCount y v)=V.highB y)
    (writeStripe : ∀ i<2^s,stripeLease (unaryCountAddress c.headB i)) :
    let Bank := texOriginalFixedCarrierQ28Bank V C D ab ba
    let R := run Bank (texOriginalFixedCarrierQ28Cfg c)
    let L := 2^s
    let d := unaryCountCompleteAt s+L+L+L+L
    let x := R d
    (∀ t<d,(R t).state≠28) ∧ x.state=28 ∧ x.headA=c.headA ∧ x.headB=c.headB ∧
    unaryCountHeader U x.tapeB c.headB s ∧ unaryCountProgress U x.tapeB c.headB s s ∧
    (∀ i<L,let z := unaryCountAddress c.headB i
      stripeLease z ∧ D.lowA (x.tapeB z)=decide (i=0) ∧ D.highA (x.tapeB z)=decide (i+1=L)) := by
  intro Bank R L d x
  let first := unaryCountCompleteAt s+L+L
  let count := unaryCountTable U ab ba
  let old := unaryFramePaintTable (unaryPainterContTable count V.highB false) C
  let oldSeed := unaryFramePaintOldCfg (unaryPainterOldCfg c)
  obtain ⟨early25,hit25,atA,atB,stripeSource,_⟩ :=
    unaryActualFirstQ25StripeInput V C aPaintMatches ab ba banks s c positive entry head
      ownsA ownsB scratchA scratchB countLease frameA frameB headerCount countLow countHigh
  have source (i : Nat) (hi : i<L) :
      D.lowB ((run old oldSeed first).tapeA
        ((run old oldSeed first).headA-Int.ofNat i))=decide (i+1=L) := by
    rw [bPaintMatches]
    exact stripeSource i hi
  obtain ⟨_,early28,hit28,ha,hb,_,heldB,stamped,_⟩ :=
    texOriginalFixedCarrierQ28FromActualQ25 old D oldSeed first L c.headA c.headB
      (Nat.two_pow_pos s) early25 hit25 atA atB source ownsA ownsB stripeLease
      (fun i hi => (frameA i hi).1) (fun i hi => (frameB i hi).1) writeStripe
  obtain ⟨_,_,_,_,_,_,_,B25,_⟩ :=
    unaryActualFrameLowHighFromLiteralCount V C aPaintMatches ab ba banks s c positive entry head
      ownsA ownsB scratchA scratchB countLease frameA frameB headerCount countLow countHigh
  obtain ⟨_,_,_,_,_,_,head9,prog9,_,_,_⟩ :=
    actualUnaryCountLiteralSchedule V ab ba banks s c positive entry head
      ownsA ownsB scratchA scratchB countLease frameA frameB headerCount countLow countHigh
  let v := run old oldSeed first
  have tapeEq : v.tapeB=(run count c (unaryCountCompleteAt s)).tapeB := B25
  have header25 : unaryCountHeader U v.tapeB c.headB s := by rw [tapeEq]; exact head9
  have progress25 : unaryCountProgress U v.tapeB c.headB s s := by rw [tapeEq]; exact prog9
  have heldHeader : unaryCountHeader U x.tapeB c.headB s ∧ unaryCountProgress U x.tapeB c.headB s s := by
    apply texPreparedCountHeaderProgressHeldByWord U v.tapeB x.tapeB c.headB s s _ header25 progress25
    intro i hi
    let z := unaryCountAddress c.headB i
    exact countFields _ _ (heldB z)
  refine ⟨early28,hit28,ha,hb,heldHeader.1,heldHeader.2,?_⟩
  intro i hi
  obtain ⟨lease,wrote⟩ := stamped i hi
  have wroteX : x.tapeB (unaryCountAddress c.headB i)=
      D.stampA (v.tapeB (unaryCountAddress c.headB i)) (decide (i=0)) (decide (i+1=L)) := wrote
  refine ⟨lease,?_,?_⟩
  · rw [wroteX,D.wroteLow]
  · rw [wroteX,D.wroteHigh]

end TwoTapes.Physical.Preparation
