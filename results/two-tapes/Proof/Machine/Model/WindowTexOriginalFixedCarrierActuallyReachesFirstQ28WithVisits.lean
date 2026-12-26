module
public import WindowUnaryBFieldFromReverseTraceCut
public import WindowUnaryBReturnFromMeasuredStripe
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalFixedCarrierLocalQ28
public import WindowUnaryActualFrameLowHighFromLiteralCountWithVisits
public import WindowUnaryActualFirstQ25StripeInput
public import WindowTexPreparedInnerStripeCountHold

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal q25→q27→q28 steps with a once-chosen B painter lens on the
already reserved B carrier. The optional extra fields are accounted for in
D.keepA and are not allocated again when the runtime enters a child. -/
theorem texOriginalFixedCarrierQ28FromActualQ25WithVisits {a b raw : Nat}
    (old : Table 26 a b) (D : UnaryFramePaintCodec b a raw)
    (seed : Configuration 26 a b)
    (cut L : Nat) (A B : Int) (positive : 0<L)
    (early : ∀ t<cut,(run old seed t).state≠25)
    (q25 : (run old seed cut).state=25)
    (atA : (run old seed cut).headA=unaryCountAddress A (L-1))
    (atB : (run old seed cut).headB=B)
    (low : ∀ i<L,D.lowB ((run old seed cut).tapeA
      ((run old seed cut).headA-Int.ofNat i))=decide (i+1=L))
    (ownsA ownsB writeStripe : Int → Prop)
    (readA : ∀ i<L,ownsA (unaryCountAddress A i))
    (readB : ∀ i<L,ownsB (unaryCountAddress B i))
    (grant : ∀ i<L,writeStripe (unaryCountAddress B i)) :
    let Base := unaryBFieldPaintTable old D
    let T := unaryBReturnTable Base D.lowA
    let R := run T (unaryBReturnOldCfg (unaryBFieldOldCfg seed))
    let x := R (cut+L+L)
    let v := run old seed cut
    (∀ t≤cut,R t=unaryBReturnOldCfg (unaryBFieldOldCfg (run old seed t))) ∧
    (∀ t<cut+L+L,(R t).state≠28) ∧
    x.state=28 ∧ x.headA=A ∧ x.headB=B ∧ x.tapeA=v.tapeA ∧
    (∀ z,D.keepA (x.tapeB z)=D.keepA (v.tapeB z)) ∧
    (∀ i<L,let z := unaryCountAddress B i
      writeStripe z ∧ x.tapeB z=D.stampA (v.tapeB z) (decide (i=0)) (decide (i+1=L))) ∧
    (∀ z,(∀ i<L,z≠unaryCountAddress B i) → x.tapeB z=v.tapeB z) ∧
    (∀ t≤L+L,ownsA (R (cut+t)).headA ∧ ownsB (R (cut+t)).headB) := by
  intro Base T R x v
  let seed28 := unaryBFieldOldCfg seed
  let mark := run Base seed28 (cut+L)
  obtain ⟨older,earlyStripe,frame,arrived,aAt,bAt,stamp,outside⟩ :=
    unaryBFieldFromReverseTraceCut old D seed cut L A B positive early q25 atA atB low
      ownsA ownsB writeStripe readA readB grant
  have before (t : Nat) (ht : t<cut+L) : (run Base seed28 t).state≠27 := by
    by_cases oldTime : t≤cut
    · have tracked : run Base seed28 t=unaryBFieldOldCfg (run old seed t) := older t oldTime
      rw [tracked]
      intro impossible
      have value := congrArg (fun mode : Fin 28 => mode.val) impossible
      change (run old seed t).state.val=27 at value
      have range := (run old seed t).state.isLt
      omega
    · let i := t-cut
      have whereAt : t=cut+i := by dsimp [i]; omega
      have inRange : i<L := by dsimp [i]; omega
      rw [whereAt]
      exact earlyStripe i inRange
  have authoredLow (i : Nat) (bound : i<L) :
      D.lowA (mark.tapeB (unaryCountAddress B i))=decide (i=0) := by
    have wrote : mark.tapeB (unaryCountAddress B i)=
        D.stampA (v.tapeB (unaryCountAddress B i)) (decide (i=0)) (decide (i+1=L)) := stamp i bound
    rw [wrote,D.wroteLow]
  obtain ⟨beforeReturn,near,returnEnd⟩ :=
    unaryBReturnFromMeasuredStripe Base D.lowA seed28 (cut+L) L A B positive before
      arrived aAt bAt authoredLow ownsA ownsB (readA 0 positive) readB
  have endPose : x=(⟨28,mark.tapeA,mark.tapeB,A,B⟩ : Configuration 29 a b) := returnEnd
  have stateBefore (t : Nat) (ht : t<cut+L+L) : (R t).state≠28 := by
    by_cases earlyRet : t≤cut+L
    · have here : R t=unaryBReturnOldCfg (run Base seed28 t) := beforeReturn t earlyRet
      rw [here]
      intro impossible
      have value := congrArg (fun mode : Fin 29 => mode.val) impossible
      change (run Base seed28 t).state.val=28 at value
      have valid := (run Base seed28 t).state.isLt
      omega
    · let i := t-(cut+L)
      have window : i<L := by dsimp [i]; omega
      have eq : t=(cut+L)+i := by dsimp [i]; omega
      have here : R (cut+L+i)=
          ⟨(if i=L then 28 else 27),mark.tapeA,mark.tapeB,A,unaryCountAddress B (L-1-i)⟩ :=
        (near i (Nat.le_of_lt window)).1
      rw [eq,here,ite_eq_right (Nat.ne_of_lt window)]
      change (27 : Fin 29)≠28
      decide
  refine ⟨?_,stateBefore,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have first : R t=unaryBReturnOldCfg (run Base seed28 t) :=
      beforeReturn t (ht.trans (Nat.le_add_right _ _))
    exact first.trans (congrArg unaryBReturnOldCfg (older t ht))
  · exact congrArg (fun s : Configuration 29 a b => s.state) endPose
  · exact congrArg (fun s : Configuration 29 a b => s.headA) endPose
  · exact congrArg (fun s : Configuration 29 a b => s.headB) endPose
  · rw [endPose]
    exact (frame L (Nat.le_refl _)).2.2.1
  · intro z
    rw [endPose]
    exact (frame L (Nat.le_refl _)).2.2.2 z
  · intro i hi
    refine ⟨grant i hi,?_⟩
    rw [endPose]
    exact stamp i hi
  · intro z unowned
    rw [endPose]
    exact outside z unowned

  · intro t ht
    by_cases stripe : t≤L
    · have eq : R (cut+t)=unaryBReturnOldCfg (run Base seed28 (cut+t)) :=
        beforeReturn _ (by omega)
      rw [eq]
      exact ⟨(frame t stripe).1,(frame t stripe).2.1⟩
    · have date : cut+t=cut+L+(t-L) := by omega
      rw [date]
      exact (near (t-L) (by omega)).2

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- Literal measured original count, first A-frame high, B stripe and B home
using existing field lenses on one fixed alphabet. No ConsumedPacked or
header constructor is applied again at runtime or induction depth. -/
theorem texOriginalFixedCarrierActuallyReachesFirstQ28WithVisits {a b pa pb aRaw bRaw : Nat}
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
      stripeLease z ∧ D.lowA (x.tapeB z)=decide (i=0) ∧ D.highA (x.tapeB z)=decide (i+1=L)) ∧
    (∀ t≤d,ownsA (R t).headA ∧ ownsB (R t).headB) := by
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
  obtain ⟨preTrace,early28,hit28,ha,hb,_,heldB,stamped,_,stripeVisits⟩ :=
    texOriginalFixedCarrierQ28FromActualQ25WithVisits old D oldSeed first L c.headA c.headB
      (Nat.two_pow_pos s) early25 hit25 atA atB source ownsA ownsB stripeLease
      (fun i hi => (frameA i hi).1) (fun i hi => (frameB i hi).1) writeStripe
  obtain ⟨_,_,_,_,_,_,_,B25,_,paintVisits⟩ :=
    unaryActualFrameLowHighFromLiteralCountWithVisits V C aPaintMatches ab ba banks s c positive entry head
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
  refine ⟨early28,hit28,ha,hb,heldHeader.1,heldHeader.2,?_,?_⟩
  · intro i hi
    obtain ⟨lease,wrote⟩ := stamped i hi
    have wroteX : x.tapeB (unaryCountAddress c.headB i)=
      D.stampA (v.tapeB (unaryCountAddress c.headB i)) (decide (i=0)) (decide (i+1=L)) := wrote
    refine ⟨lease,?_,?_⟩
    · rw [wroteX,D.wroteLow]
    · rw [wroteX,D.wroteHigh]

  · intro t ht
    by_cases early : t≤first
    · have eq : R t=unaryBReturnOldCfg (unaryBFieldOldCfg (run old oldSeed t)) :=
        preTrace t early
      rw [eq]
      exact paintVisits t early
    · have date : t=first+(t-first) := by omega
      have within : t-first≤L+L := by change t≤first+L+L at ht; omega
      rw [date]
      exact stripeVisits (t-first) within

end TwoTapes.Physical.Preparation
