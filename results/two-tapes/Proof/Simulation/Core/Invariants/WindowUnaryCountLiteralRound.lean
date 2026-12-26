module
public import WindowUnaryCountLiteralMarkAndReturn
public import WindowUnaryConsumedScheduleClock
public import WindowUnaryConsumedBank

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem literalRoundAdd {a b : Nat} (T : Table 21 a b) (c : Configuration 21 a b)
    (m k : Nat) : run T c (m+k)=run T (run T c m) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step T (run T c (m+k))=step T (run T (run T c m) k)
    rw [ih]

/-- One complete original scheduler round. The verified actual local word
bank executes at the true token-search cut, and its final physical row
changes the next picker, not a separate synthetic handoff. -/
theorem unaryCountLiteralRound {a b pa pb : Nat} {U : UnaryCountCodec a b pa pb}
    (V : UnaryCountRulerView U) (ab ba : Table 6 a b) (banks : unaryCountLocalBankLaw V ab ba)
    (s j : Nat) (c : Configuration 21 a b) (before : j<s)
    (ready : unaryCountReady V c.headA c.headB s j c)
    (ownsA ownsB scratchA scratchB : Int → Prop)
    (frameA : ∀ i : Nat, i<2*2^j → ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i))
    (frameB : ∀ i : Nat, i<2*2^j → ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i))
    (countLow : ∀ y v, V.lowB (U.putCount y v)=V.lowB y)
    (countHigh : ∀ y v, V.highB (U.putCount y v)=V.highB y) :
    let R := run (unaryCountTable U ab ba) c
    let maxSpan := max s (2*2^j)
    (∀ t≤unaryCountRoundTicks j, (R t).state≠9 ∧
      (∃ i<maxSpan, (R t).headA=unaryCountAddress c.headA i) ∧
      (∃ i<maxSpan, (R t).headB=unaryCountAddress c.headB i) ∧
      (∀ z, U.keepA ((R t).tapeA z)=U.keepA (c.tapeA z)) ∧
      (∀ z, U.keepB ((R t).tapeB z)=U.keepB (c.tapeB z))) ∧
    unaryCountReady V c.headA c.headB s (j+1) (R (unaryCountRoundTicks j)) := by
  intro R maxSpan
  let T := unaryCountTable U ab ba
  let onA := unaryCountLiveSide s j
  let n := 2^j
  let cut := 2*j+2
  let z := unaryCountAddress c.headB j
  let marked := overwrite c.tapeB z (U.putCount (c.tapeB z) true)
  obtain ⟨entry,_,_,header,progress,ruler⟩ := ready
  obtain ⟨outward,inward,hit,keep,reads,headMark,usedMark⟩ :=
    unaryCountLiteralMarkAndReturn U ab ba onA s j c before entry header progress
  let seed : Configuration 6 a b := ⟨0,c.tapeA,marked,c.headA,c.headB⟩
  have entering : R cut=unaryCountBankPose onA seed := by
    refine hit.trans ?_
    cases onA <;> simp [unaryCountBankPose,unaryCountBankMode,unaryCountBank,seed,marked,z]
  have ruler' : unaryCountRulerPresent V onA n seed.headA seed.headB seed.tapeA seed.tapeB := by
    cases hs : onA
    · change unaryCountRulerPresent V false n c.headA c.headB c.tapeA marked
      have old : unaryCountRulerPresent V false n c.headA c.headB c.tapeA c.tapeB := by
        have rd : unaryCountRulerPresent V onA n c.headA c.headB c.tapeA c.tapeB := ruler
        rw [hs] at rd
        exact rd
      intro i hi
      have h := old i hi
      change V.lowB (marked (unaryCountAddress c.headB i))=decide (i=0) ∧
        V.highB (marked (unaryCountAddress c.headB i))=decide (i+1=n)
      rw [reads V.lowB countLow,reads V.highB countHigh]
      exact h
    · change unaryCountRulerPresent V true n c.headA c.headB c.tapeA marked
      have old : unaryCountRulerPresent V true n c.headA c.headB c.tapeA c.tapeB := by
        simpa only [←hs] using ruler
      exact old
  have leA (i : Nat) (hi : i<(if onA then n else 2*n)) :
      ownsA (unaryCountAddress seed.headA i) := (frameA i (by split at hi <;> omega)).1
  have leB (i : Nat) (hi : i<(if onA then 2*n else n)) :
      ownsB (unaryCountAddress seed.headB i) := (frameB i (by split at hi <;> omega)).1
  have grants (i : Nat) (hi : i<2*n) :
      if onA then scratchB (unaryCountAddress seed.headB i) else scratchA (unaryCountAddress seed.headA i) := by
    cases h : onA
    · exact (frameA i hi).2
    · exact (frameB i hi).2
  let bank := run (if onA then ab else ba) seed
  let bTicks := unaryCountDoubleTicks n
  obtain ⟨early,trace,done,dA,dB,nextRuler⟩ :=
    banks onA n seed (Nat.two_pow_pos j) rfl ruler' ownsA ownsB scratchA scratchB leA leB grants
  have bankRun (t : Nat) (ht : t≤bTicks) : R (cut+t)=unaryCountBankPose onA (bank t) := by
    rw [show R (cut+t)=run T (R cut) t from literalRoundAdd T c cut t,entering]
    exact unaryCountBankReplay U ab ba onA seed bTicks early t ht
  have width (i : Nat) (hi : i<(if onA then n else 2*n)) : i<maxSpan := by
    have h : 2*n≤maxSpan := Nat.le_max_right _ _
    split at hi <;> omega
  have width' (i : Nat) (hi : i<(if onA then 2*n else n)) : i<maxSpan := by
    have h : 2*n≤maxSpan := Nat.le_max_right _ _
    split at hi <;> omega
  have hA0 : unaryCountAddress c.headA 0=c.headA := by simp [unaryCountAddress]
  have span (i : Nat) (hi : i<s) : i<maxSpan := Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)
  have pickNo (d : Bool) : unaryCountPick d≠9 := by cases d <;> decide
  have returnNo (d : Bool) : unaryCountReturn d≠9 := by cases d <;> decide
  have bankNo (d : Bool) (q : Fin 6) : unaryCountBankMode d q≠9 := by
    revert q
    cases d <;> decide
  refine ⟨?_,?_⟩
  · intro t ht
    by_cases first : t≤j
    · have actual : R t=⟨unaryCountPick onA,c.tapeA,c.tapeB,c.headA,
          unaryCountAddress c.headB t⟩ := outward t first
      rw [actual]
      exact ⟨pickNo onA,⟨0,span 0 (by omega),hA0.symm⟩,⟨t,span t (by omega),rfl⟩,
        fun _ => rfl,fun _ => rfl⟩
    · by_cases onWay : t<cut
      · let k := t-(j+1)
        have fit : k≤j := by
          have hcut : t<2*j+2 := onWay
          dsimp only [k]
          omega
        have clock : t=j+1+k := by dsimp [k]; omega
        have actual : R (j+1+k)=⟨unaryCountReturn onA,c.tapeA,marked,c.headA,
            unaryCountAddress c.headB (j-k)⟩ := inward k fit
        rw [clock,actual]
        exact ⟨returnNo onA,⟨0,span 0 (by omega),hA0.symm⟩,⟨j-k,span (j-k) (by omega),rfl⟩,
          fun _ => rfl,keep⟩
      · let k := t-cut
        have fit : k≤bTicks := by
          change t≤cut+bTicks at ht
          have hcut : cut≤t := Nat.le_of_not_gt onWay
          dsimp only [k]
          omega
        have clock : t=cut+k := by dsimp [k]; omega
        rw [clock,bankRun k fit]
        obtain ⟨⟨i,hi,atA⟩,⟨u,hu,atB⟩,ka,kb,_,_,_⟩ := trace k fit
        exact ⟨bankNo onA (bank k).state,⟨i,width i hi,atA⟩,⟨u,width' u hu,atB⟩,ka,
          fun z => (kb z).trans (keep z)⟩
  · change unaryCountReady V c.headA c.headB s (j+1) (R (cut+bTicks))
    rw [bankRun _ (Nat.le_refl _)]
    obtain ⟨_,_,_,keepDone,sameUsed,_,_⟩ := trace bTicks (Nat.le_refl _)
    refine ⟨?_,dA,dB,?_,?_,?_⟩
    · change unaryCountBankMode onA (bank bTicks).state=_
      have last : (bank bTicks).state=5 := done
      rw [last,unaryCountLiveSideNext]
      simp [unaryCountBankMode,onA]
    · intro i hi
      change U.token (U.keepB ((bank bTicks).tapeB (unaryCountAddress c.headB i)))=true ∧
        U.first (U.keepB ((bank bTicks).tapeB (unaryCountAddress c.headB i)))=decide (i=0) ∧
        U.last (U.keepB ((bank bTicks).tapeB (unaryCountAddress c.headB i)))=decide (i+1=s)
      rw [keepDone]
      exact headMark i hi
    · intro i hi
      change U.consumed ((bank bTicks).tapeB (unaryCountAddress c.headB i))=_
      rw [sameUsed]
      exact usedMark i hi
    · rw [unaryCountLiveSideNext,Nat.pow_succ,Nat.mul_comm (2^j) 2]
      exact nextRuler

end TwoTapes.Physical.Preparation
