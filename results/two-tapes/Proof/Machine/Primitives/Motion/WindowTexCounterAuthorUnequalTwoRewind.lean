module
public import WindowUnaryShortTwoRewind

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Unequal measured rewind lengths: same previously checked read-only
four-state table. The author leaves A on u-high and B on s-high; no equality
of widths is needed to return both to the respective genuine low guides. -/
theorem texCounterAuthorUnequalTwoRewind {a b : Nat} (stopA : Fin a → Bool) (stopB : Fin b → Bool)
    (c : Configuration 2 a b) (A B : Int) (mA mB : Nat) (posA : 0<mA) (posB : 0<mB) (entry : c.state=0)
    (atA : c.headA=A+Int.ofNat (mA-1)) (atB : c.headB=B+Int.ofNat (mB-1))
    (lowA : ∀ i : Nat, i<mA → stopA (c.tapeA (A+Int.ofNat i))=decide (i=0))
    (lowB : ∀ i : Nat, i<mB → stopB (c.tapeB (B+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int → Prop)
    (grantA : ∀ i : Nat, i<mA → ownsA (A+Int.ofNat i))
    (grantB : ∀ i : Nat, i<mB → ownsB (B+Int.ofNat i)) :
    let R := run (unaryShortTwoRewindTable stopA stopB) (phaseSpliceOldCfg 2 c)
    (∀ t : Nat, t≤mA →
      let x := R t
      x.headA=A+Int.ofNat (mA-1-min t (mA-1)) ∧ x.headB=c.headB ∧
      x.tapeA=c.tapeA ∧ x.tapeB=c.tapeB ∧ ownsA x.headA ∧ ownsB x.headB) ∧
    (∀ t : Nat, 0<t → t≤mB →
      let x := R (mA+t)
      x.headA=A ∧ x.headB=B+Int.ofNat (mB-1-min t (mB-1)) ∧
      x.tapeA=c.tapeA ∧ x.tapeB=c.tapeB ∧ ownsA x.headA ∧ ownsB x.headB) ∧
    (∀ t<mA+mB, (R t).state≠3) ∧
    (R (mA+mB)).state=3 ∧ (R (mA+mB)).headA=A ∧ (R (mA+mB)).headB=B := by
  intro R
  let left := taggedSeekTable .a .reverse stopA stopB
  let right := taggedSeekTable .b .reverse stopA stopB
  let ra := run left c
  let cut := ra mA
  let view := phaseSpliceView (0 : Fin 2) cut
  let rb := run right view
  have high : mA-1<mA := by omega
  have highB : mB-1<mB := by omega
  have reverseA (i : Nat) (hi : i<mA) :
      SeekSide.a.aColumn .reverse c.headA i=A+Int.ofNat (mA-1-i) := by
    change CopyDirection.reverse.column c.headA i=_
    rw [atA]
    exact unaryShortRewindAddress A mA i hi
  have lastI (i : Nat) (hi : i<mA) : (mA-1-i=0) ↔ (i+1=mA) := by omega
  have tagA (i : Nat) (hi : i<mA) :
      seekSees .a stopA stopB
        (c.tapeA (SeekSide.a.aColumn .reverse c.headA i))
        (c.tapeB (SeekSide.a.bColumn .reverse c.headB i))=decide (i+1=mA) := by
    change stopA (c.tapeA (SeekSide.a.aColumn .reverse c.headA i))=_
    rw [reverseA i hi,lowA (mA-1-i) (by omega)]
    simp only [lastI i hi]
  have allowA (i : Nat) (hi : i<mA) : ownsA (SeekSide.a.aColumn .reverse c.headA i) := by
    rw [reverseA i hi]
    exact grantA _ (by omega)
  have allowB (i : Nat) (_hi : i<mA) : ownsB (SeekSide.a.bColumn .reverse c.headB i) := by
    change ownsB c.headB
    rw [atB]
    exact grantB _ highB
  obtain ⟨traceA,earlier,doneA⟩ := runTaggedSeek .a .reverse stopA stopB c mA posA entry tagA ownsA ownsB allowA allowB
  have atEndA := traceA mA (Nat.le_refl _)
  have endA : view.headA=A := by
    have old : cut.headA=SeekSide.a.aColumn .reverse c.headA (min mA (mA-1)) := atEndA.2.1
    rw [Nat.min_eq_right (Nat.sub_le _ _),reverseA _ high,Nat.sub_self,show Int.ofNat 0=0 from rfl,Int.add_zero] at old
    exact old
  have endB : view.headB=c.headB := atEndA.2.2.1
  have keepA : view.tapeA=c.tapeA := atEndA.2.2.2.1
  have keepB : view.tapeB=c.tapeB := atEndA.2.2.2.2.1
  have reverseB (i : Nat) (hi : i<mB) :
      SeekSide.b.bColumn .reverse view.headB i=B+Int.ofNat (mB-1-i) := by
    change CopyDirection.reverse.column view.headB i=_
    rw [endB,atB]
    exact unaryShortRewindAddress B mB i hi
  have tagB (i : Nat) (hi : i<mB) :
      seekSees .b stopA stopB
        (view.tapeA (SeekSide.b.aColumn .reverse view.headA i))
        (view.tapeB (SeekSide.b.bColumn .reverse view.headB i))=decide (i+1=mB) := by
    change stopB (view.tapeB (SeekSide.b.bColumn .reverse view.headB i))=_
    rw [keepB,reverseB i hi,lowB (mB-1-i) (by omega)]
    have lastB : mB-1-i=0 ↔ i+1=mB := by omega
    simp only [lastB]
  have allowPA (i : Nat) (_hi : i<mB) : ownsA (SeekSide.b.aColumn .reverse view.headA i) := by
    change ownsA view.headA
    rw [endA,← show A+Int.ofNat 0=A by rw [show Int.ofNat 0=0 from rfl,Int.add_zero]]
    exact grantA 0 posA
  have allowRB (i : Nat) (hi : i<mB) : ownsB (SeekSide.b.bColumn .reverse view.headB i) := by
    rw [reverseB i hi]
    exact grantB _ (by omega)
  obtain ⟨traceB,earlyB,doneB⟩ := runTaggedSeek .b .reverse stopA stopB view mB posB rfl tagB ownsA ownsB allowPA allowRB
  have notDone (t : Nat) (ht : t<mA) : (ra t).state≠1 := by
    intro bad
    have zero : (ra t).state=0 := earlier t ht
    exact (show (0 : Fin 2)≠1 from by decide) (zero.symm.trans bad)
  have splice := runPhaseSpliceAtFirst left right (1 : Fin 2) 0 c mA doneA notDone
  have joined (t : Nat) (pos : 0<t) : R (mA+t)=phaseSpliceNewCfg 2 (rb t) := by
    have eq := splice.2 (t-1)
    rw [show t-1+1=t by omega] at eq
    exact eq
  have observedA (t : Nat) (ht : t≤mA) :
      let x := R t
      x.headA=A+Int.ofNat (mA-1-min t (mA-1)) ∧ x.headB=c.headB ∧
      x.tapeA=c.tapeA ∧ x.tapeB=c.tapeB ∧ ownsA x.headA ∧ ownsB x.headB := by
    have prior : R t=phaseSpliceOldCfg 2 (ra t) := splice.1 t ht
    dsimp only
    rw [prior]
    obtain ⟨_,xA,xB,rawA,rawB,ownedA,ownedB⟩ := traceA t ht
    have place : (ra t).headA=A+Int.ofNat (mA-1-min t (mA-1)) := by
      rw [xA]
      exact reverseA _ (lt_of_le_of_lt (Nat.min_le_right _ _) high)
    exact ⟨place,xB,rawA,rawB,ownedA,ownedB⟩
  have observedB (t : Nat) (pos : 0<t) (ht : t≤mB) :
      let x := R (mA+t)
      x.headA=A ∧ x.headB=B+Int.ofNat (mB-1-min t (mB-1)) ∧
      x.tapeA=c.tapeA ∧ x.tapeB=c.tapeB ∧ ownsA x.headA ∧ ownsB x.headB := by
    dsimp only
    rw [joined t pos]
    obtain ⟨_,xA,xB,rawA,rawB,ownedA,ownedB⟩ := traceB t ht
    have place : (rb t).headB=B+Int.ofNat (mB-1-min t (mB-1)) := by
      rw [xB]
      exact reverseB _ (lt_of_le_of_lt (Nat.min_le_right _ _) highB)
    exact ⟨xA.trans endA,place,rawA.trans keepA,rawB.trans keepB,ownedA,ownedB⟩
  refine ⟨observedA,observedB,?_,?_,?_,?_⟩
  · intro t ht invalid
    by_cases before : t≤mA
    · have keep := congrArg (fun z : Configuration 4 a b => z.state.val) (splice.1 t before)
      have val := congrArg Fin.val invalid
      change (R t).state.val=(ra t).state.val at keep
      change (R t).state.val=3 at val
      have cap := (ra t).state.isLt
      omega
    · let j := t-mA
      have time : mA+j=t := by dsimp [j]; omega
      have positive : 0<j := by dsimp [j]; omega
      have inside : j<mB := by dsimp [j]; omega
      rw [← time,joined j positive] at invalid
      have val := congrArg Fin.val invalid
      change 2+(rb j).state.val=3 at val
      have mode : (rb j).state=0 := earlyB j inside
      rw [mode] at val
      exact (by decide : 2+(0 : Fin 2).val≠3) val
  · rw [joined mB posB]
    exact congrArg (phaseSpliceNewMode 2) doneB
  · exact (observedB mB posB (Nat.le_refl _)).1
  · have last := (observedB mB posB (Nat.le_refl _)).2.1
    rw [Nat.min_eq_right (Nat.sub_le _ _),Nat.sub_self,show Int.ofNat 0=0 from rfl,Int.add_zero] at last
    exact last

end TwoTapes.Physical.Preparation
