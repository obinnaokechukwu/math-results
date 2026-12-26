module
public import WindowTexOriginalFixedCarrierLocalQ28
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine independently measured original A long frame
survives the subsequent physical B stripe and actual return
to home q28. The A low/high are the literal painter fields,
not a supplied chart at the corrected cut. -/
theorem texOriginalFixedCarrierActualQ28LongAChart {a b pa pb aRaw bRaw : Nat}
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
    (∀ i<L,let z:=unaryCountAddress c.headA i
      C.lowA (x.tapeA z)=decide (i=0) ∧ C.highA (x.tapeA z)=decide (i+1=L)) ∧
    unaryCountHeader U x.tapeB c.headB s ∧ unaryCountProgress U x.tapeB c.headB s s := by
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
  obtain ⟨_,_,_,_,_,heldA,_,_,_⟩ :=
    texOriginalFixedCarrierQ28FromActualQ25 old D oldSeed first L c.headA c.headB
      (Nat.two_pow_pos s) early25 hit25 atA atB source ownsA ownsB stripeLease
      (fun i hi => (frameA i hi).1) (fun i hi => (frameB i hi).1) writeStripe
  obtain ⟨_,_,_,_,_,_,_,_,paint⟩ :=
    unaryActualFrameLowHighFromLiteralCount V C aPaintMatches ab ba banks s c positive entry head
      ownsA ownsB scratchA scratchB countLease frameA frameB headerCount countLow countHigh
  obtain ⟨early,done,homeA,homeB,header,progress,_⟩ :=
    texOriginalFixedCarrierActuallyReachesFirstQ28 V C D aPaintMatches bPaintMatches countFields ab ba banks
      s c positive entry head ownsA ownsB scratchA scratchB countLease stripeLease
      frameA frameB headerCount countLow countHigh writeStripe
  refine ⟨early,done,homeA,homeB,?_,header,progress⟩
  intro i hi z
  have heldX : x.tapeA=(run old oldSeed first).tapeA := heldA
  rw [heldX]
  have ink := paint i hi
  change (run old oldSeed first).tapeA z=
    C.stampA ((run count c (unaryCountCompleteAt s)).tapeA z) (decide (i=0)) (decide (i+1=L)) at ink
  rw [ink]
  exact ⟨C.wroteLow _ _ _,C.wroteHigh _ _ _⟩

end TwoTapes.Physical.Preparation
