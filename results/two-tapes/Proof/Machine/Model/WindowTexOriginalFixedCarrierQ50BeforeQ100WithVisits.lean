module
public import WindowTexOriginalFixedCarrierMountedQ50
public import WindowTexOriginalFixedCarrierActuallyReachesFirstQ28WithVisits
public import WindowTexPreparedChildLocalShortAuthorPrefixVisits
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem fixedCarrierShortRunAdd {q a b : Nat} (T : Table q a b)
    (seed : Configuration q a b) (start d : Nat) :
    run T seed (start+d)=run T (run T seed start) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change step T (run T seed (start+d))=step T (run T (run T seed start) d)
    rw [ih]

/-- Actual old child entry through original q0→q28, the real stationary q29
row, and the literal 2s short-shelf author. The original rows and complete
carrier are fixed before the current exponent and branch. Delegate tail
cannot contribute any credit prior to this reached q50. -/
theorem texOriginalFixedCarrierQ50BeforeQ100WithVisits {n a b pa pb aRaw bRaw : Nat}
    {U : UnaryCountCodec a b pa pb} (V : UnaryCountRulerView U)
    (C : UnaryFramePaintCodec a b aRaw) (D : UnaryFramePaintCodec b a bRaw)
    (F : LiteralShortCopyFields (p:=4) U)
    (aPaintMatches : C.lowB=V.lowB) (bPaintMatches : D.lowB=C.lowA)
    (countFields : ∀ x y,D.keepA x=D.keepA y →
      U.keepB x=U.keepB y ∧ U.consumed x=U.consumed y)
    (ab ba : Table 6 a b) (banks : unaryCountLocalBankLaw V ab ba)
    (old : Table n a b) (childEntry : Fin n) (tail : Table 73 a b)
    (seed : Configuration (n+102) a b) (start s : Nat) (positive : 0<s)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease : Int → Prop)
    (countLow : ∀ y v,V.lowB (U.putCount y v)=V.lowB y)
    (countHigh : ∀ y v,V.highB (U.putCount y v)=V.highB y) :
    let Bank := texOriginalFixedCarrierQ28Bank V C D ab ba
    let Suffix := literalShortCopyInstall (literalShortCopyTable F) tail
    let Child := unaryBReturnShortTable Bank Suffix
    let T := phaseSpliceTable old Child childEntry (0 : Fin 102)
    let R := run T seed
    let atEntry := R start
    let c := phaseSpliceView (0 : Fin 21) atEntry
    let L := 2^s
    let cut := unaryCountCompleteAt s+L+L+L+L
    let q28 := run Bank (texOriginalFixedCarrierQ28Cfg c) cut
    let y := R (start+(cut+1+2*s))
    atEntry.state=phaseSpliceOldMode 102 childEntry →
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    R (start+cut)=phaseSpliceNewCfg n (unaryBReturnShortOldCfg q28) ∧
    R (start+(cut+1))=phaseSpliceNewCfg n
       (unaryBReturnShortNewCfg ⟨0,q28.tapeA,q28.tapeB,q28.headA,q28.headB⟩) ∧
    y.state=phaseSpliceNewMode n (unaryBReturnShortNewMode (21 : Fin 73)) ∧
    y.headA=atEntry.headA ∧ y.headB=atEntry.headB ∧ y.tapeA=q28.tapeA ∧
    (∀ i<s,let z := unaryCountAddress atEntry.headB i
      shelfLease z ∧ F.live (y.tapeB z)=true ∧ F.first (y.tapeB z)=decide (i=0) ∧
      F.last (y.tapeB z)=decide (i+1=s)) ∧
    (∀ z,U.keepB (y.tapeB z)=U.keepB (q28.tapeB z) ∧
      U.consumed (y.tapeB z)=U.consumed (q28.tapeB z) ∧ F.keep (y.tapeB z)=F.keep (q28.tapeB z)) ∧
    unaryCountHeader U y.tapeB atEntry.headB s ∧ unaryCountProgress U y.tapeB atEntry.headB s s ∧
    (∀ t≤cut+1+2*s,
      (run Child (unaryBReturnShortOldCfg (texOriginalFixedCarrierQ28Cfg c)) t).state≠100) ∧
    (∀ t≤cut+1+2*s,let z:=run Child (unaryBReturnShortOldCfg (texOriginalFixedCarrierQ28Cfg c)) t
      ownsA z.headA ∧ ownsB z.headB) := by
  intro Bank Suffix Child T R atEntry c L cut q28 y atGate head frameA frameB headerCount stripeGrant shelfGrant
  let start29 := texOriginalFixedCarrierQ28Cfg c
  let start102 := unaryBReturnShortOldCfg start29
  let orig := phaseSpliceView childEntry atEntry
  have initial : phaseSpliceOldCfg 102 orig=atEntry := by
    change (⟨phaseSpliceOldMode 102 childEntry,atEntry.tapeA,atEntry.tapeB,
      atEntry.headA,atEntry.headB⟩ : Configuration (n+102) a b)=atEntry
    rw [← atGate]
  have view : phaseSpliceView (0 : Fin 102) orig=start102 := rfl
  obtain ⟨_,splice⟩ := runPhaseSpliceAtFirst old Child childEntry (0 : Fin 102) orig 0 rfl
    (fun i impossible => (Nat.not_lt_zero i impossible).elim)
  have mounted (t : Nat) (ht : 0<t) :
      R (start+t)=phaseSpliceNewCfg n (run Child start102 t) := by
    change run T seed (start+t)=_
    rw [fixedCarrierShortRunAdd]
    change run T atEntry t=_
    rw [← initial]
    cases t with
    | zero => omega
    | succ j =>
      have oldZero : run old orig 0=orig := rfl
      have h := splice j
      rw [Nat.zero_add,oldZero,view] at h
      exact h
  obtain ⟨early,ready,ha,hb,head28,progress28,_,q28Visits⟩ :=
    texOriginalFixedCarrierActuallyReachesFirstQ28WithVisits V C D aPaintMatches bPaintMatches countFields
      ab ba banks s c positive rfl head ownsA ownsB scratchA scratchB countLease stripeLease
      frameA frameB headerCount countLow countHigh stripeGrant
  have cutPos : 0<cut := by
    have h : 0<L := Nat.two_pow_pos s
    change 0<unaryCountCompleteAt s+L+L+L+L
    omega
  have first28 : run Child start102 cut=unaryBReturnShortOldCfg q28 :=
    unaryBReturnShortOriginal Bank Suffix start29 cut early cut (Nat.le_refl _)
  let c29 : Configuration 21 a b := ⟨0,q28.tapeA,q28.tapeB,q28.headA,q28.headB⟩
  have first29 : run Child start102 (cut+1)=unaryBReturnShortNewCfg (literalShortCopyEmbed c29) := by
    change step Child (run Child start102 cut)=_
    rw [first28]
    exact unaryBReturnShortPaidEntry Bank Suffix q28 ready
  have trueHeader : unaryCountHeader U q28.tapeB q28.headB s := by rw [hb]; exact head28
  have trueProgress : unaryCountProgress U q28.tapeB q28.headB s s := by rw [hb]; exact progress28
  have realGrant (i : Nat) (hi : i<s) : shelfLease (unaryCountAddress q28.headB i) := by
    rw [hb]
    exact shelfGrant i hi
  obtain ⟨shelfEarly,at50,atA,atB,keepA,shelf,keepFields,headerEnd,progressEnd,_⟩ :=
    texPreparedChildLocalShortAuthorAtQ50 F q28 tail s positive trueHeader trueProgress shelfLease realGrant
  let q50 := run Suffix (literalShortCopyEmbed c29) (2*s)
  have ending : y=phaseSpliceNewCfg n (unaryBReturnShortNewCfg q50) := by
    have lm := mounted (cut+1+2*s) (by omega)
    rw [fixedCarrierShortRunAdd Child start102 (cut+1) (2*s),first29,
      unaryBReturnShortDelegate Bank Suffix] at lm
    exact lm
  have hbEntry : q28.headB = atEntry.headB := hb
  refine ⟨(mounted cut cutPos).trans (congrArg (phaseSpliceNewCfg n) first28),
    (mounted (cut+1) (by omega)).trans (congrArg (phaseSpliceNewCfg n) first29),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ending]
    change phaseSpliceNewMode n (unaryBReturnShortNewMode q50.state)=_
    rw [at50]
  · rw [ending]
    exact atA.trans ha
  · rw [ending]
    exact atB.trans hb
  · rw [ending]
    exact keepA
  · intro i hi
    rw [ending]
    rw [← hbEntry]
    exact shelf i hi
  · rw [ending]
    exact keepFields
  · rw [ending,← hbEntry]
    exact headerEnd
  · rw [ending,← hbEntry]
    exact progressEnd
  · intro t bound bad
    change (run Child start102 t).state=100 at bad
    by_cases startup : t≤cut
    · have actual := unaryBReturnShortOriginal Bank Suffix start29 cut early t startup
      rw [actual] at bad
      have scalar := congrArg Fin.val bad
      change (run Bank start29 t).state.val=100 at scalar
      have small := (run Bank start29 t).state.isLt
      omega
    · let j := t-(cut+1)
      have timing : t=cut+1+j := by dsimp [j]; omega
      have cap : j≤2*s := by dsimp [j]; omega
      rw [timing,fixedCarrierShortRunAdd Child start102 (cut+1) j,first29,
        unaryBReturnShortDelegate Bank Suffix] at bad
      have scalar := congrArg Fin.val bad
      change 29+(run Suffix (literalShortCopyEmbed c29) j).state.val=100 at scalar
      by_cases strict : j<2*s
      · have h : (run Suffix (literalShortCopyEmbed c29) j).state.val<4 := shelfEarly j strict
        omega
      · have endTime : j=2*s := by omega
        rw [endTime] at scalar
        change 29+q50.state.val=100 at scalar
        rw [at50] at scalar
        omega

  · intro t ht
    change ownsA (run Child start102 t).headA ∧ ownsB (run Child start102 t).headB
    by_cases startup : t≤cut
    · have actual := unaryBReturnShortOriginal Bank Suffix start29 cut early t startup
      rw [actual]
      exact q28Visits t startup
    · let j:=t-(cut+1)
      have timing : t=cut+1+j := by dsimp [j]; omega
      have cap : j≤2*s := by dsimp [j]; omega
      have parked : ownsA q28.headA := by
        rw [ha]
        have own := (frameA 0 (Nat.two_pow_pos s)).1
        simpa [unaryCountAddress] using own
      have lease : ∀ i<s,ownsB (unaryCountAddress q28.headB i) := by
        intro i hi
        rw [hb]
        exact (frameB i (Nat.lt_of_lt_of_le hi Nat.lt_two_pow_self.le)).1
      have visits := texPreparedChildLocalShortAuthorPrefixVisits F q28 tail s positive trueHeader ownsA ownsB parked lease
      rw [timing,fixedCarrierShortRunAdd Child start102 (cut+1) j,first29,unaryBReturnShortDelegate Bank Suffix]
      exact visits j cap

end TwoTapes.Physical.Preparation
