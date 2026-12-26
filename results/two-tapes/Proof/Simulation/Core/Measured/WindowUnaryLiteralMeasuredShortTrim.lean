module
public import WindowUnaryLiteralShortShelfViewsForCopy

public section
namespace TwoTapes.Physical.Preparation

@[expose] def literalShortExtent {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := k) U) (B : Int) (tape : Int → Fin b) (m : Nat) : Prop :=
  ∀ i<m, let z := unaryCountAddress B i
    S.live (tape z)=true ∧ S.first (tape z)=decide (i=0) ∧ S.last (tape z)=decide (i+1=m)

/-- Independently implemented measured trim. The two producing rows
are the original documented erase-old and stamp-next rows; the search
and return are measured by the actual current endpoints. No original
TrimCore equivalence is asserted. -/
@[expose] def literalMeasuredShortTrimTable {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := k) U) : Table 5 a b :=
  fun q x y =>
    if q=0 then
      if S.last y then ⟨1,x,S.put y false false false,.stay,.left⟩
      else ⟨0,x,y,.stay,.right⟩
    else if q=1 then ⟨2,x,S.put y true (S.first y) true,.stay,.stay⟩
    else if q=2 then
      if S.first y then ⟨3,x,y,.stay,.stay⟩
      else ⟨2,x,y,.stay,.left⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Full same-run writer and independently fresh short endpoints:
lease is monotone on the actual printed interval, never requires an
exterior cell or a preauthored shorter marker. -/
theorem literalMeasuredShortTrim {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := k) U) (m : Nat) (c : Configuration 5 a b)
    (room : 2≤m) (entry : c.state=0)
    (extent : literalShortExtent S c.headB c.tapeB m)
    (ownsA ownsB writeShort : Int → Prop) (anchor : ownsA c.headA)
    (read : ∀ i<m, ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<m, writeShort (unaryCountAddress c.headB i)) :
    let T := literalMeasuredShortTrimTable S
    let R := run T c
    let B := c.headB
    let oldHigh := unaryCountAddress B (m-1)
    let newHigh := unaryCountAddress B (m-2)
    let erased := overwrite c.tapeB oldHigh (S.put (c.tapeB oldHigh) false false false)
    let painted := overwrite erased newHigh (S.put (c.tapeB newHigh) true (decide (m=2)) true)
    (∀ t<2*m, (R t).state.val<3) ∧
    (∀ t≤2*m, (R t).headA=c.headA ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ z, (R t).tapeB z≠c.tapeB z → writeShort z)) ∧
    R (2*m)=⟨3,c.tapeA,painted,c.headA,B⟩ ∧
    literalShortExtent S B painted (m-1) ∧
    (∀ z, U.keepB (painted z)=U.keepB (c.tapeB z) ∧
      U.consumed (painted z)=U.consumed (c.tapeB z) ∧ S.keep (painted z)=S.keep (c.tapeB z)) := by
  intro T R B oldHigh newHigh erased painted
  let A := c.headA
  let addr (i : Nat) := unaryCountAddress B i
  let w := m-1
  have a0 : addr 0=B := by simp [addr,unaryCountAddress]
  have right (i : Nat) : addr (i+1)=addr i+1 := by
    simp [addr,unaryCountAddress,Int.add_assoc]
  have left (i : Nat) (pos : 0<i) : addr (i-1)=addr i+(-1) := by
    have h : i-1+1=i := by omega
    have x := right (i-1)
    rw [h] at x
    omega
  have inj {i j : Nat} (h : addr i=addr j) : i=j := by
    simp [addr,unaryCountAddress] at h
    exact h
  have hold {n : Nat} (t : Int → Fin n) (z : Int) : overwrite t z (t z)=t := by
    funext i
    by_cases e : i=z <;> simp [overwrite,e]
  have forward (t : Nat) (bound : t<m) : R t=⟨0,c.tapeA,c.tapeB,A,addr t⟩ := by
    induction t with
    | zero =>
      change c=⟨0,c.tapeA,c.tapeB,A,addr 0⟩
      rw [a0]
      exact congrArg (fun q : Fin 5 =>
        (⟨q,c.tapeA,c.tapeB,A,B⟩ : Configuration 5 a b)) entry
    | succ t ih =>
      have last : S.last (c.tapeB (addr t))=false := by
        exact (extent t (by omega)).2.2.trans (by simp [show t+1≠m by omega])
      have act : T 0 (c.tapeA A) (c.tapeB (addr t))=
          ⟨0,c.tapeA A,c.tapeB (addr t),.stay,.right⟩ := by
        simp [T,literalMeasuredShortTrimTable,last]
      change step T (R t)=_
      rw [ih (by omega)]
      unfold step
      dsimp only
      rw [act,hold,hold,right]
      simp only [Motion.delta,Int.add_zero]
  have distinct : newHigh≠oldHigh := by
    intro eq
    have e := inj (show addr (m-2)=addr (m-1) from eq)
    omega
  have oldErase : erased oldHigh=S.put (c.tapeB oldHigh) false false false := by
    simp [erased,overwrite]
  have eraseOff (z : Int) (off : z≠oldHigh) : erased z=c.tapeB z := by
    simp [erased,overwrite,off]
  have newPaint : painted newHigh=S.put (c.tapeB newHigh) true (decide (m=2)) true := by
    simp [painted,overwrite]
  have paintOff (z : Int) (off : z≠newHigh) : painted z=erased z := by
    simp [painted,overwrite,off]
  have beforeOld : R (m-1)=⟨0,c.tapeA,c.tapeB,A,oldHigh⟩ := forward (m-1) (by omega)
  have afterOld : R m=⟨1,c.tapeA,erased,A,newHigh⟩ := by
    have clock : m-1+1=m := by omega
    have last : S.last (c.tapeB oldHigh)=true := by
      exact (extent (m-1) (by omega)).2.2.trans (by simp [clock])
    have act : T 0 (c.tapeA A) (c.tapeB oldHigh)=
        ⟨1,c.tapeA A,S.put (c.tapeB oldHigh) false false false,.stay,.left⟩ := by
      simp [T,literalMeasuredShortTrimTable,last]
    rw [← clock]
    change step T (R (m-1))=_
    rw [beforeOld]
    unfold step
    dsimp only
    rw [act,hold]
    have move : newHigh = oldHigh+(-1) := by
      have h := left (m-1) (by omega)
      have sub : m-1-1=m-2 := by omega
      rw [sub] at h
      exact h
    simp only [Motion.delta,Int.add_zero,← move]
    rfl
  have afterNew : R (m+1)=⟨2,c.tapeA,painted,A,newHigh⟩ := by
    have first : S.first (erased newHigh)=decide (m=2) := by
      rw [eraseOff newHigh distinct]
      exact (extent (m-2) (by omega)).2.1.trans
        (by have eq : (m-2=0) ↔ (m=2) := by omega
            simp [eq])
    have rawFirst : S.first (c.tapeB newHigh)=decide (m=2) := by
      simpa only [eraseOff newHigh distinct] using first
    have act : T 1 (c.tapeA A) (erased newHigh)=
        ⟨2,c.tapeA A,S.put (c.tapeB newHigh) true (decide (m=2)) true,.stay,.stay⟩ := by
      simp [T,literalMeasuredShortTrimTable,rawFirst,eraseOff newHigh distinct]
    change step T (R m)=_
    rw [afterOld]
    unfold step
    dsimp only
    rw [act,hold]
    simp only [Motion.delta,Int.add_zero]
    rfl
  have smaller : literalShortExtent S B painted w := by
    intro i hi
    let z := addr i
    have prior := extent i (by dsimp [w] at hi; omega)
    change S.live (painted z)=true ∧ S.first (painted z)=decide (i=0) ∧
      S.last (painted z)=decide (i+1=w)
    by_cases h : i=m-2
    · subst i
      have here : z=newHigh := rfl
      rw [here,newPaint,S.wroteLive,S.wroteFirst,S.wroteLast]
      have e : (m=2) ↔ (m-2=0) := by omega
      have last : m-2+1=w := by dsimp [w]; omega
      simp [e,last]
    · have offNew : z≠newHigh := fun q => h (inj q)
      have offOld : z≠oldHigh := by
        intro q
        have e := inj (show addr i=addr (m-1) from q)
        dsimp [w] at hi
        omega
      have lt : i+1≠m := by dsimp [w] at hi; omega
      have ne : i+1≠w := by dsimp [w]; omega
      rw [paintOff z offNew,eraseOff z offOld]
      exact ⟨prior.1,prior.2.1,prior.2.2.trans (by simp [lt,ne])⟩
  let back (t : Nat) : Configuration 5 a b :=
    ⟨if t=w then 3 else 2,c.tapeA,painted,A,addr (w-1-t)⟩
  have backward (t : Nat) (bound : t≤w) : R (m+1+t)=back t := by
    induction t with
    | zero =>
      have nonzero : 0≠w := by dsimp [w]; omega
      have addrEq : w-1-0=m-2 := by dsimp [w]; omega
      simpa only [Nat.add_zero,back,ite_eq_right nonzero,addrEq] using afterNew
    | succ t ih =>
      have small : t<w := by omega
      have curr : w-1-t<w := by omega
      have now : back t=⟨2,c.tapeA,painted,A,addr (w-1-t)⟩ := by
        simp [back,Nat.ne_of_lt small]
      change step T (R (m+1+t))=back (t+1)
      rw [ih (by omega),now]
      by_cases final : t+1=w
      · have zero : w-1-t=0 := by omega
        have next : w-1-(t+1)=0 := by omega
        have first : S.first (painted (addr (w-1-t)))=true :=
          (smaller (w-1-t) curr).2.1.trans (by simp [zero])
        have act : T 2 (c.tapeA A) (painted (addr (w-1-t)))=
            ⟨3,c.tapeA A,painted (addr (w-1-t)),.stay,.stay⟩ := by
          simp [T,literalMeasuredShortTrimTable,first]
        unfold step back
        dsimp only
        rw [act,hold,hold,ite_eq_left final,zero,next]
        simp only [Motion.delta,Int.add_zero]
      · have pos : 0<w-1-t := by omega
        have next : w-1-(t+1)=w-1-t-1 := by omega
        have first : S.first (painted (addr (w-1-t)))=false :=
          (smaller (w-1-t) curr).2.1.trans (by simp [Nat.ne_of_gt pos])
        have act : T 2 (c.tapeA A) (painted (addr (w-1-t)))=
            ⟨2,c.tapeA A,painted (addr (w-1-t)),.stay,.left⟩ := by
          simp [T,literalMeasuredShortTrimTable,first]
        unfold step back
        dsimp only
        rw [act,hold,hold,ite_eq_right final,next,left _ pos]
        simp only [Motion.delta,Int.add_zero]
  have finishClock : 2*m=m+1+w := by dsimp [w]; omega
  have done : R (2*m)=⟨3,c.tapeA,painted,A,B⟩ := by
    have offset : w-1-w=0 := by omega
    rw [finishClock,backward w (Nat.le_refl _)]
    simp [back,offset,a0]
  have offBoth (z : Int) (h : z≠newHigh) (q : z≠oldHigh) : painted z=c.tapeB z :=
    (paintOff z h).trans (eraseOff z q)
  refine ⟨?_,?_,done,smaller,?_⟩
  · intro t ht
    by_cases p : t<m
    · rw [forward t p]
      exact (by decide : 0<3)
    · by_cases q : t=m
      · rw [q,afterOld]
        exact (by decide : 1<3)
      · have eq : m+1+(t-(m+1))=t := by omega
        have b : t-(m+1)<w := by omega
        rw [← eq,backward _ (Nat.le_of_lt b)]
        simp [back,Nat.ne_of_lt b]
  · intro t ht
    by_cases p : t<m
    · rw [forward t p]
      exact ⟨rfl,anchor,read t p,fun _ bad => (bad rfl).elim⟩
    · by_cases q : t=m
      · rw [q,afterOld]
        refine ⟨rfl,anchor,read (m-2) (by omega),?_⟩
        intro z bad
        by_cases eq : z=oldHigh
        · rw [eq]
          exact write (m-1) (by omega)
        · exact (bad (eraseOff z eq)).elim
      · have eq : m+1+(t-(m+1))=t := by omega
        have b : t-(m+1)≤w := by omega
        rw [← eq,backward _ b]
        have offset : w-1-(t-(m+1))<m := by dsimp [w]; omega
        refine ⟨rfl,anchor,read _ offset,?_⟩
        intro z bad
        by_cases h : z=newHigh
        · rw [h]
          exact write (m-2) (by omega)
        · by_cases q : z=oldHigh
          · rw [q]
            exact write (m-1) (by omega)
          · exact (bad (offBoth z h q)).elim
  · intro z
    by_cases h : z=newHigh
    · rw [h,newPaint]
      exact ⟨S.holdsHeader _ _ _ _,S.holdsCount _ _ _ _,S.holdsKeep _ _ _ _⟩
    · by_cases q : z=oldHigh
      · rw [paintOff z h,q,oldErase]
        exact ⟨S.holdsHeader _ _ _ _,S.holdsCount _ _ _ _,S.holdsKeep _ _ _ _⟩
      · rw [offBoth z h q]
        exact ⟨rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
