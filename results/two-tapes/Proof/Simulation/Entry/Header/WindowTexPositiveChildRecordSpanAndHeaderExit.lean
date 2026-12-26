module

public import WindowTexChosenWholeChildHeaderField
public import WindowUnaryBHeaderExit

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- First direct child: all virtual heads enter at their parent's
entry marks, before any parent round. Its 4m+1 columns are the
literal centered subspan of the parent 4L+1 columns. -/
theorem texFirstDirectRecordColumn (L m i : Nat) (fits : m≤L) (inside : i<4*m+1) :
    2*L-2*m+i<4*L+1 ∧ ((2*L-2*m+i=2*L) ↔ i=2*m) := by
  omega

def texChildRecordWriteField (Bp : Int) (s L e m blocks : Nat) (z : Int) : Prop :=
  ∃ i : Nat, i<4*m+1 ∧ z=unaryCountAddress Bp (shortPlacementChildOffset s L m blocks+e+i)

/-- Selected first positive child record area, physically after all e
header tokens. This is positional authority only, not an assertion
that any parent symbols or child marks have been installed. -/
theorem texChosenPositiveChildRecordSpan (Bp : Int) (s blocks : Nat)
    (positive : 0<s) (enough : 2≤blocks) (_nonunit : 0<texShortExponent s) :
    let L := 2^s
    let e := texShortExponent s
    let m := 2^e
    let k := shortPlacementChildOffset s L m blocks
    let Bc := unaryCountAddress Bp k
    let R0 := unaryCountAddress Bc e
    let read := epochBChosenRead Bp blocks L
    let write := texChildRecordWriteField Bp s L e m blocks
    (∀ i≤e, read (unaryCountAddress Bc i)) ∧
    (∀ i<4*m+1, read (unaryCountAddress R0 i) ∧ write (unaryCountAddress R0 i)) ∧
    (∀ z, write z → R0≤z ∧ ¬texChosenChildHeaderWrite Bp s L m e blocks z ∧
      ¬texChosenParentReturnWrite Bp s L m blocks z) := by
  intro L e m k Bc R0 read write
  have sizeBound (r : Nat) : r≤2^r := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [Nat.pow_succ]
      have positive := Nat.two_pow_pos r
      omega
  have eSmall : e≤m := sizeBound e
  have mPos : 0<m := Nat.two_pow_pos _
  have uPos : 0<texShortScale s := by unfold texShortScale; omega
  have eRoom : e+1≤s := by change texShortExponent s+1≤s; unfold texShortExponent; omega
  have recursive : 2*m≤L := by
    calc
      2*m=2^(e+1) := by change 2*2^e=2^(e+1); rw [Nat.pow_succ,Nat.mul_comm]
      _≤L := Nat.pow_le_pow_right (by decide : 0<2) eRoom
  have nested : k+epochBChosenSpan blocks m≤epochBChosenSpan blocks L :=
    epochBChosenNestedArenaFits s L m blocks (sizeBound s) mPos recursive
  have reserve : 6*m≤epochBChosenSpan blocks m := by
    unfold epochBChosenSpan
    exact Nat.mul_le_mul_right m (by omega)
  have addAddr (z : Int) (u v : Nat) :
      unaryCountAddress (unaryCountAddress z u) v=unaryCountAddress z (u+v) := by
    change z+(u : Int)+(v : Int)=z+((u+v : Nat) : Int)
    rw [Int.natCast_add,Int.add_assoc]
  have recordAddress (i : Nat) : unaryCountAddress R0 i=unaryCountAddress Bp (k+e+i) :=
    (addAddr Bc e i).trans ((addAddr Bp k (e+i)).trans
      (congrArg (unaryCountAddress Bp) (Nat.add_assoc k e i).symm))
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have address : unaryCountAddress Bc i=unaryCountAddress Bp (k+i) := addAddr _ _ _
    rw [address]
    exact ⟨k+i,by omega,rfl⟩
  · intro i hi
    rw [recordAddress]
    exact ⟨⟨k+e+i,by omega,rfl⟩,⟨i,hi,rfl⟩⟩
  · intro z auth
    obtain ⟨i,_,eq⟩ := auth
    have location : z=unaryCountAddress R0 i := eq.trans (recordAddress i).symm
    have lower : R0≤z := by
      rw [location]
      change R0≤R0+Int.ofNat i
      have p : 0≤Int.ofNat i := Int.natCast_nonneg _
      omega
    refine ⟨lower,?_,?_⟩
    · intro bad
      obtain ⟨j,hj,other⟩ := bad
      have same : unaryCountAddress Bp (k+e+i)=unaryCountAddress Bp (k+j) := eq.symm.trans other
      change Bp+Int.ofNat (k+e+i)=Bp+Int.ofNat (k+j) at same
      have natEq := Int.ofNat_inj.mp (Int.add_left_cancel same)
      omega
    · intro bad
      change z=Bc-1 at bad
      change Bc+Int.ofNat e≤z at lower
      have p : 0≤Int.ofNat e := Int.natCast_nonneg _
      omega

/-- Read a genuine decoder-valid positive header in exactly e ticks.
The child reaches the record address, not child I1 or execution; not a
single record symbol is fabricated, written, or inspected after landing. -/
theorem texExitInstalledPositiveHeaderToRecord {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (c : Configuration 2 a b) (s blocks : Nat) (Ap Bp : Int)
    (positive : 0<s) (enough : 2≤blocks) (nonunit : 0<texShortExponent s) (entry : c.state=0)
    (aHome : c.headA=Ap)
    (bHome : c.headB=unaryCountAddress Bp
      (shortPlacementChildOffset s (2^s) (2^texShortExponent s) blocks))
    (header : unaryCountHeader U c.tapeB c.headB (texShortExponent s))
    (ownsA : Int → Prop) (readA : ownsA Ap) :
    let L := 2^s
    let e := texShortExponent s
    let m := 2^e
    let Bc := unaryCountAddress Bp (shortPlacementChildOffset s L m blocks)
    let record := unaryCountAddress Bc e
    let R := run (unaryBHeaderExitTable (fun w => U.last (U.keepB w))) c
    (∀ t≤e,
      let x := R t
      x.headA=Ap ∧ x.headB=unaryCountAddress Bc t ∧
      x.tapeA=c.tapeA ∧ x.tapeB=c.tapeB ∧ ownsA x.headA ∧ epochBChosenRead Bp blocks L x.headB) ∧
    (∀ t<e, (R t).state=0) ∧ (R e).state=1 ∧ (R e).headB=record := by
  intro L e m Bc record R
  obtain ⟨readHeader,_,_⟩ := texChosenPositiveChildRecordSpan Bp s blocks positive enough nonunit
  have aa : ownsA c.headA := by rw [aHome]; exact readA
  have bb (i : Nat) (hi : i≤e) : epochBChosenRead Bp blocks L (c.headB+Int.ofNat i) := by
    rw [bHome]
    exact readHeader i hi
  have chart (i : Nat) (hi : i<e) :
      U.last (U.keepB (c.tapeB (c.headB+Int.ofNat i)))=decide (i+1=e) := (header i hi).2.2
  obtain ⟨frames,early,hit⟩ := unaryBHeaderExitMeasured (fun w => U.last (U.keepB w))
    c e nonunit entry chart ownsA (epochBChosenRead Bp blocks L) aa bb
  refine ⟨?_,early,hit,?_⟩
  · intro t ht
    obtain ⟨_,atA,atB,ta,tb,oa,ob⟩ := frames t ht
    refine ⟨atA.trans aHome,?_,ta,tb,oa,ob⟩
    rw [atB,bHome]; rfl
  · have equal := (frames e (Nat.le_refl _)).2.2.1
    rw [equal,bHome]; rfl

end TwoTapes.Physical.Preparation
