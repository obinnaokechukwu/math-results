module
public import WindowUnaryLiteralSaturatedTrim
public import WindowTexShortScaleArithmetic

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem extraTrimAddrZero (b : Int) : unaryCountAddress b 0=b := by
  simp [unaryCountAddress]

private theorem extraTrimRunAdd {a b q : Nat} (T : Table q a b)
    (c : Configuration q a b) (i j : Nat) :
    run T c (i+j)=run T (run T c i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change step T (run T c (i+j))=step T (run T (run T c i) j)
    rw [ih]

private theorem literalTrimEndpoint {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := p) U) (m : Nat) (c : Configuration 5 a b)
    (room : 2≤m) (entry : c.state=0) (extent : literalShortExtent S c.headB c.tapeB m)
    (ownsA ownsB writeShort : Int → Prop) (anchor : ownsA c.headA)
    (read : ∀ i<m, ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<m, writeShort (unaryCountAddress c.headB i)) :
    let x := run (literalMeasuredShortTrimTable S) c (2*m)
    x.state=3 ∧ x.headA=c.headA ∧ x.headB=c.headB ∧ x.tapeA=c.tapeA ∧
    literalShortExtent S c.headB x.tapeB (m-1) ∧
    ∀ i : Int, U.keepB (x.tapeB i)=U.keepB (c.tapeB i) ∧
      U.consumed (x.tapeB i)=U.consumed (c.tapeB i) ∧ S.keep (x.tapeB i)=S.keep (c.tapeB i) := by
  intro x
  obtain ⟨_,_,done,ext,hold⟩ :=
    literalMeasuredShortTrim S m c room entry extent ownsA ownsB writeShort anchor read write
  rw [show x=_ from done]
  exact ⟨rfl,rfl,rfl,rfl,ext,hold⟩

/-- Exact result of the whole physical two-phase selector, before either
ruler bank. Leases apply to the earlier literal input extent, and the
protected projections do not change across either pass. -/
structure LiteralExtraTrimResult {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := p) U) (m : Nat) (c : Configuration 5 a b)
    (z : Configuration 14 a b) : Prop where
  mode : z.state = (if m≤2 then 13 else 12)
  atA : z.headA=c.headA
  atB : z.headB=c.headB
  tapeA : z.tapeA=c.tapeA
  extent : literalShortExtent S c.headB z.tapeB (m-2)
  preserved : ∀ i : Int, U.keepB (z.tapeB i)=U.keepB (c.tapeB i) ∧
    U.consumed (z.tapeB i)=U.consumed (c.tapeB i) ∧ S.keep (z.tapeB i)=S.keep (c.tapeB i)
  zeroCleared : m≤2 → S.live (z.tapeB c.headB)=false ∧
    S.first (z.tapeB c.headB)=false ∧ S.last (z.tapeB c.headB)=false

theorem literalTwoExtraTrims
    {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := p) U) (m : Nat) (c : Configuration 5 a b)
    (positive : 0<m) (entry : c.state=0)
    (extent : literalShortExtent S c.headB c.tapeB m)
    (ownsA ownsB writeShort : Int → Prop)
    (anchor : ownsA c.headA)
    (read : ∀ i : Nat, i<m → ownsB (unaryCountAddress c.headB i))
    (write : ∀ i : Nat, i<m → writeShort (unaryCountAddress c.headB i)) :
    LiteralExtraTrimResult S m c
      (run (literalExtraTrimTable S) (literalExtraTrimLift 0 c) (extraTrimClock m)) := by
  let T := literalExtraTrimTable S
  by_cases one : m=1
  · subst m
    have ownedB : ownsB c.headB := by
      simpa only [extraTrimAddrZero] using read 0 (by decide)
    have canWrite : writeShort c.headB := by
      simpa only [extraTrimAddrZero] using write 0 (by decide)
    obtain ⟨mode,atA,atB,tapeA,_,_,_,short,first,last,keep,_⟩ :=
      literalExtraSingletonToZero S 0 c entry extent ownsA ownsB writeShort anchor ownedB canWrite
    have cost : extraTrimClock 1=1 := rfl
    rw [cost]
    change LiteralExtraTrimResult S 1 c (step T (literalExtraTrimLift 0 c))
    exact ⟨mode,atA,atB,tapeA,by intro i hi; omega,keep,fun _ => ⟨short,first,last⟩⟩
  · have room : 2≤m := by omega
    let x := run (literalMeasuredShortTrimTable S) c (2*m)
    obtain ⟨xmode,ax,bx,ta,xext,kept⟩ :=
      literalTrimEndpoint S m c room entry extent ownsA ownsB writeShort anchor read write
    let c₂ : Configuration 5 a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
    have compose : run T (literalExtraTrimLift 0 c) (2*m)=literalExtraTrimLift 1 c₂ := by
      have replay := literalExtraPositiveReplays S 0 m c room entry extent ownsA ownsB writeShort
        anchor read write (2*m) (Nat.le_refl _)
      rw [replay]
      change literalExtraTrimLift 0 x=literalExtraTrimLift 1 c₂
      unfold literalExtraTrimLift
      rw [xmode]
      rfl
    have leaseA : ownsA c₂.headA := by change ownsA x.headA; rwa [ax]
    have leaseB (i : Nat) (hi : i<m-1) : ownsB (unaryCountAddress c₂.headB i) := by
      change ownsB (unaryCountAddress x.headB i)
      rw [bx]
      exact read i (by omega)
    have leaseWrite (i : Nat) (hi : i<m-1) : writeShort (unaryCountAddress c₂.headB i) := by
      change writeShort (unaryCountAddress x.headB i)
      rw [bx]
      exact write i (by omega)
    have ext₂ : literalShortExtent S c₂.headB c₂.tapeB (m-1) := by
      change literalShortExtent S x.headB x.tapeB (m-1)
      rwa [bx]
    by_cases two : m=2
    · have clock : extraTrimClock m=2*m+1 := by simp [extraTrimClock,two]
      rw [clock,extraTrimRunAdd,compose]
      change LiteralExtraTrimResult S m c (step T (literalExtraTrimLift 1 c₂))
      have ownedB : ownsB c₂.headB := by
        simpa only [extraTrimAddrZero] using leaseB 0 (by omega)
      have canWrite : writeShort c₂.headB := by
        simpa only [extraTrimAddrZero] using leaseWrite 0 (by omega)
      have singleton : literalShortExtent S c₂.headB c₂.tapeB 1 := by
        simpa [two] using ext₂
      obtain ⟨mode,atA,atB,tapeA,_,_,_,short,first,last,keep,_⟩ :=
        literalExtraSingletonToZero S 1 c₂ rfl singleton ownsA ownsB writeShort leaseA ownedB canWrite
      refine ⟨by simpa [two] using mode, atA.trans ax, atB.trans bx, tapeA.trans ta,
        by intro i hi; omega, ?_,?_⟩
      · intro i
        have h := keep i
        have k := kept i
        exact ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.trans k.2.2⟩
      · intro _
        simpa only [show c₂.headB=c.headB from bx] using And.intro short (And.intro first last)
    · have room₂ : 2≤m-1 := by omega
      have clock : extraTrimClock m=2*m+2*(m-1) := by
        simp [extraTrimClock,show ¬m≤1 by omega,two]
      rw [clock,extraTrimRunAdd,compose]
      rw [literalExtraPositiveReplays S 1 (m-1) c₂ room₂ rfl ext₂ ownsA ownsB writeShort
        leaseA leaseB leaseWrite (2*(m-1)) (Nat.le_refl _)]
      let y := run (literalMeasuredShortTrimTable S) c₂ (2*(m-1))
      obtain ⟨mode,ay,by',ty,yext,kept₂⟩ :=
        literalTrimEndpoint S (m-1) c₂ room₂ rfl ext₂ ownsA ownsB writeShort leaseA leaseB leaseWrite
      change LiteralExtraTrimResult S m c (literalExtraTrimLift 1 y)
      refine ⟨?_,ay.trans ax,by'.trans bx,ty.trans ta,?_,?_,fun impossible => by omega⟩
      · change literalExtraTrimMode 1 y.state=(if m≤2 then 13 else 12)
        rw [mode]
        rw [ite_eq_right (show ¬m≤2 by omega)]
        rfl
      · change literalShortExtent S c.headB y.tapeB (m-2)
        have he : m-1-1=m-2 := by omega
        rw [he] at yext
        rw [← bx]
        exact yext
      · intro i
        have h := kept₂ i
        have k := kept i
        exact ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.trans k.2.2⟩

end TwoTapes.Physical.Preparation
