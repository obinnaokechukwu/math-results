module

public import WindowTexPositiveChildRecordSpanAndHeaderExit
public import WindowGeneralOrientedCopyRun

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Each physical stationary column stores one symbol and one actual
virtual-head mark for each fixed logical tape. Alignment/stop flags are
not the actual mark and must not be substituted for it. -/
structure TexStationaryRecordView (pb k gamma : Nat) where
  symbol : Fin pb → Fin k → Fin gamma
  marked : Fin pb → Fin k → Bool

/-- Literal stationary I1 contract at an actual parent configuration.
The chart reads the original packed B tape through U.keepB, not target
words supplied for the child. Someone must still establish this contract
from epoch loading or a real caller entry; the preparation theorem by
itself does not establish it. -/
structure TexStationaryParentI1 {q a a0 b pa pb k gamma : Nat}
    (U : UnaryCountCodec a0 b pa pb) (V : TexStationaryRecordView pb k gamma)
    (c : Configuration q a b) (Ap Bp : Int) (s L : Nat)
    (symbol : Fin k → Int → Fin gamma) (entryHead : Fin k → Int)
    (ownsB : Int → Prop) : Prop where
  poseA : c.headA=Ap
  poseB : c.headB=Bp
  header : unaryCountHeader U c.tapeB Bp s
  own : ∀ i<4*L+1, ownsB (unaryCountAddress (unaryCountAddress Bp s) i)
  columns : ∀ i<4*L+1, ∀ j : Fin k,
    let x := U.keepB (c.tapeB (unaryCountAddress (unaryCountAddress Bp s) i))
    V.symbol x j=symbol j (entryHead j+Int.ofNat i-Int.ofNat (2*L)) ∧
    V.marked x j=decide (i=2*L)

/-- First direct child's physical B→A staging sweep in the case of actual
centered parent marks, before any virtual round. Payload is the literal
prepared parent's B subspan under the measured projection, not a list
of intended child words. Guides and positioning are genuine prerequisite
proofs, not installed by this theorem. -/
theorem texStageFirstDirectRecordFromParentI1
    {q a a0 b pa pb h k gamma : Nat}
    (U : UnaryCountCodec a0 b pa pb) (V : TexStationaryRecordView pb k gamma)
    (parent : Configuration q a b) (Ap Bp : Int) (s L m : Nat) (fits : m≤L)
    (symbol : Fin k → Int → Fin gamma) (entryHead : Fin k → Int)
    (ownsA ownsB writableA : Int → Prop)
    (parentI1 : TexStationaryParentI1 U V parent Ap Bp s L symbol entryHead ownsB)
    (D : CopyCodec a b pb h) (readBody : ∀ y, D.payloadB y=U.keepB y)
    (c : Configuration 3 a b) (entry : c.state=0) (slot : Int)
    (atA : c.headA=slot)
    (atSource : c.headB=unaryCountAddress (unaryCountAddress Bp s) (2*L-2*m))
    (sourcePreserved : ∀ i<4*m+1,
      U.keepB (c.tapeB (unaryCountAddress (unaryCountAddress Bp s) (2*L-2*m+i)))=
      U.keepB (parent.tapeB (unaryCountAddress (unaryCountAddress Bp s) (2*L-2*m+i))))
    (guides : OrientedCopyEndpoints D .forward .forward (4*m+1) c)
    (readA : ∀ i<4*m+1, ownsA (unaryCountAddress slot i))
    (writeA : ∀ i<4*m+1, writableA (unaryCountAddress slot i)) :
    let n := 4*m+1
    let P := unaryCountAddress Bp s
    let R := run (orientedCopyTable D .forward .forward) c
    (∀ t≤n, let y := R t
      y.headA=unaryCountAddress slot (min t (n-1)) ∧
      y.headB=unaryCountAddress P (2*L-2*m+min t (n-1)) ∧
      y.tapeB=c.tapeB ∧ ownsA y.headA ∧ ownsB y.headB ∧
      (∀ z, D.protectedA (y.tapeA z)=D.protectedA (c.tapeA z)) ∧
      (∀ z, (∀ i<t, z≠unaryCountAddress slot i) → y.tapeA z=c.tapeA z) ∧
      (∀ z, y.tapeA z≠c.tapeA z → writableA z)) ∧
    (∀ t<n, (R t).state=0) ∧ (R n).state=1 ∧
    (∀ i<n, let packed := D.payloadA ((R n).tapeA (unaryCountAddress slot i))
      packed=U.keepB (parent.tapeB (unaryCountAddress P (2*L-2*m+i))) ∧
      ∀ j : Fin k,
        V.symbol packed j=symbol j (entryHead j+Int.ofNat i-Int.ofNat (2*m)) ∧
        V.marked packed j=decide (i=2*m)) := by
  intro n P R
  have source (i : Nat) : CopyDirection.forward.column c.headB i=
      unaryCountAddress P (2*L-2*m+i) := by
    change c.headB+Int.ofNat i=_
    rw [atSource]
    change P+((2*L-2*m : Nat):Int)+(i : Int)=P+((2*L-2*m+i : Nat):Int)
    rw [Int.natCast_add,Int.add_assoc]
  have target (i : Nat) : CopyDirection.forward.column c.headA i=unaryCountAddress slot i := by
    change unaryCountAddress c.headA i=_
    rw [atA]
  have grantA (i : Nat) (hi : i<n) : ownsA (CopyDirection.forward.column c.headA i) := by
    rw [target]
    exact readA i hi
  have grantB (i : Nat) (hi : i<n) : ownsB (CopyDirection.forward.column c.headB i) := by
    rw [source]
    exact parentI1.own _ (texFirstDirectRecordColumn L m i fits hi).1
  have grantWrite (i : Nat) (hi : i<n) : writableA (CopyDirection.forward.column c.headA i) := by
    rw [target]
    exact writeA i hi
  obtain ⟨frames,earlier,done⟩ :=
    runOrientedCopy D .forward .forward n c (by omega) entry guides ownsA ownsB writableA grantA grantB grantWrite
  refine ⟨?_,earlier,done,?_⟩
  · intro t ht
    obtain ⟨frame,aOwn,bOwn,touch⟩ := frames t ht
    refine ⟨frame.headA.trans (target _),frame.headB.trans (source _),frame.holdB,aOwn,bOwn,
      frame.heldA,?_,touch⟩
    intro z disjoint
    apply frame.exterior z
    intro i hi
    rw [target]
    exact disjoint i hi
  · intro i hi
    have frame := (frames n (Nat.le_refl _)).1
    have stamp := frame.written i hi
    rw [target,source,readBody,sourcePreserved i hi] at stamp
    refine ⟨stamp,?_⟩
    intro j
    rw [stamp]
    obtain ⟨inParent,markAt⟩ := texFirstDirectRecordColumn L m i fits hi
    have observed := parentI1.columns _ inParent j
    change (V.symbol (U.keepB (parent.tapeB (unaryCountAddress P (2*L-2*m+i)))) j=
      symbol j (entryHead j+Int.ofNat (2*L-2*m+i)-Int.ofNat (2*L))) ∧
      (V.marked (U.keepB (parent.tapeB (unaryCountAddress P (2*L-2*m+i)))) j=
      decide (2*L-2*m+i=2*L)) at observed
    have recenter : entryHead j+Int.ofNat (2*L-2*m+i)-Int.ofNat (2*L)=
        entryHead j+Int.ofNat i-Int.ofNat (2*m) := by
      have subOK : 2*m≤2*L := by omega
      have castSum : Int.ofNat (2*L-2*m+i)=Int.ofNat (2*L-2*m)+Int.ofNat i :=
        Int.natCast_add _ _
      have castSub : Int.ofNat (2*L-2*m)=Int.ofNat (2*L)-Int.ofNat (2*m) :=
        Int.natCast_sub subOK
      rw [castSum,castSub]
      omega
    rw [recenter] at observed
    have flags : decide (2*L-2*m+i=2*L)=decide (i=2*m) := by
      by_cases marked : i=2*m
      · exact (decide_eq_true (markAt.mpr marked)).trans (decide_eq_true marked).symm
      · have absent : 2*L-2*m+i≠2*L := fun h => marked (markAt.mp h)
        exact (decide_eq_false absent).trans (decide_eq_false marked).symm
    exact ⟨observed.1,observed.2.trans flags⟩

end TwoTapes.Physical.Preparation
