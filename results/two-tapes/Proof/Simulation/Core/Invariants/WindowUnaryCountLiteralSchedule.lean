module

public import WindowUnaryConsumedScheduleCore
import WindowUnaryCountLiteralBoot
import WindowUnaryCountLiteralFinish
import WindowUnaryCountLiteralRound
import WindowUnaryConsumedScheduleClock

public section

namespace TwoTapes.Physical.Preparation

private theorem unaryLiteralScheduleAdd {a b : Nat} (T : Table 21 a b)
    (c : Configuration 21 a b) (m k : Nat) :
    run T c (m+k)=run T (run T c m) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step T (run T c (m+k))=step T (run T (run T c m) k)
    rw [ih]

/-- Exact fixed-table s-clock specification for the nonunit branch.
Only the local bank law is abstract here. It is a separate proof
about actual six-state row banks, not about this composed run.
These premises provide access to s real header cells and 2^s
authorized ruler cells. No unchanged epoch data or s−u computation
is assumed to have been prepared by this controller. -/
theorem actualUnaryCountLiteralSchedule {a b pa pb : Nat}
    {U : UnaryCountCodec a b pa pb} (V : UnaryCountRulerView U)
    (ab ba : Table 6 a b) (banks : unaryCountLocalBankLaw V ab ba)
    (s : Nat) (c : Configuration 21 a b) (positive : 0<s) (entry : c.state=0)
    (head : unaryCountHeader U c.tapeB c.headB s)
    (ownsA ownsB scratchA scratchB countLease : Int → Prop)
    (frameA : ∀ i : Nat, i<2^s → ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i))
    (frameB : ∀ i : Nat, i<2^s → ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i))
    (_headerCount : ∀ i : Nat, i<s → countLease (unaryCountAddress c.headB i))
    (countRulerLow : ∀ y v, V.lowB (U.putCount y v)=V.lowB y)
    (countRulerHigh : ∀ y v, V.highB (U.putCount y v)=V.highB y) :
    let r := run (unaryCountTable U ab ba) c
    let n := unaryCountCompleteAt s
    let x := r n
    (∀ j : Nat, j≤s → unaryCountReady V c.headA c.headB s j (r (unaryCountEpochAt s j))) ∧
    (∀ t : Nat, t<n → (r t).state≠9) ∧
    (∀ t : Nat, t≤n →
      (∃ i : Nat, i<2^s ∧ (r t).headA=unaryCountAddress c.headA i) ∧
      (∃ i : Nat, i<2^s ∧ (r t).headB=unaryCountAddress c.headB i) ∧
      (∀ z : Int, U.keepA ((r t).tapeA z)=U.keepA (c.tapeA z)) ∧
      (∀ z : Int, U.keepB ((r t).tapeB z)=U.keepB (c.tapeB z))) ∧
    x.state=9 ∧ x.headA=c.headA ∧ x.headB=c.headB ∧
    unaryCountHeader U x.tapeB c.headB s ∧ unaryCountProgress U x.tapeB c.headB s s ∧
    unaryCountRulerPresent V false (2^s) c.headA c.headB x.tapeA x.tapeB ∧
    n=s*s+5*s+(5*(2^s-1)+s) ∧ n≤12*2^s := by
  intro r n x
  let T := unaryCountTable U ab ba
  let A := c.headA
  let B := c.headB
  let stop := unaryCountEpochAt s s
  let side := unaryCountSeedOnA s
  let y := r (2*s)
  have size := unaryCountSizeBound s
  have zeroAddr (z : Int) : unaryCountAddress z 0=z := by simp [unaryCountAddress]
  obtain ⟨bootTrace,yMode,yA,yB,yHeader,yCount,seeded⟩ :=
    unaryCountLiteralBoot U ab ba s c positive entry head
  have firstReady : unaryCountReady V A B s 0 y := by
    unfold unaryCountReady
    rw [unaryCountLiveSideStart]
    refine ⟨yMode,yA,yB,yHeader,yCount,?_⟩
    have one : (2 : Nat)^0=1 := rfl
    rw [one]
    cases sel : side with
    | false =>
      have tracked : unaryCountSeedOnA s=false := sel
      rw [tracked]
      change ∀ i : Nat, i<1 → V.lowB (y.tapeB (unaryCountAddress B i))=decide (i=0) ∧
        V.highB (y.tapeB (unaryCountAddress B i))=decide (i+1=1)
      intro i hi
      have iz : i=0 := by omega
      subst i
      rw [zeroAddr]
      have ink : y.tapeB B=U.singleB ((r s).tapeB B) := by simpa [tracked] using seeded
      rw [ink]
      exact V.seedB ((r s).tapeB B)
    | true =>
      have tracked : unaryCountSeedOnA s=true := sel
      rw [tracked]
      change ∀ i : Nat, i<1 → V.lowA (y.tapeA (unaryCountAddress A i))=decide (i=0) ∧
        V.highA (y.tapeA (unaryCountAddress A i))=decide (i+1=1)
      intro i hi
      have iz : i=0 := by omega
      subst i
      rw [zeroAddr]
      have ink : y.tapeA A=U.singleA (c.tapeA A) := by simpa [tracked] using seeded
      rw [ink]
      exact V.seedA (c.tapeA A)
  let Safe := fun (v : Configuration 21 a b) =>
    (∃ i : Nat, i<2^s ∧ v.headA=unaryCountAddress A i) ∧
    (∃ i : Nat, i<2^s ∧ v.headB=unaryCountAddress B i) ∧
    (∀ z : Int, U.keepA (v.tapeA z)=U.keepA (c.tapeA z)) ∧
    (∀ z : Int, U.keepB (v.tapeB z)=U.keepB (c.tapeB z))
  have paintSafe : ∀ t : Nat, t≤2*s → Safe (r t) ∧ (r t).state≠9 := by
    intro t ht
    obtain ⟨neq,aAt,⟨k,kSmall,bAt⟩,aKept,bKept⟩ := bootTrace t ht
    exact ⟨⟨⟨0,Nat.two_pow_pos _,aAt.trans (zeroAddr _).symm⟩,
      ⟨k,by omega,bAt⟩,aKept,bKept⟩,neq⟩
  have chrono (j : Nat) (jj : j≤s) :
      unaryCountReady V A B s j (r (unaryCountEpochAt s j)) ∧
      (∀ t : Nat, t≤unaryCountEpochAt s j → Safe (r t) ∧ (r t).state≠9) := by
    induction j with
    | zero =>
      exact ⟨firstReady,paintSafe⟩
    | succ j ih =>
      have before : j<s := by omega
      obtain ⟨prior,earlier⟩ := ih (by omega)
      let tick := unaryCountEpochAt s j
      let w := r tick
      have atA : w.headA=A := prior.2.1
      have atB : w.headB=B := prior.2.2.1
      have localReady : unaryCountReady V w.headA w.headB s j w := by
        rw [atA,atB]
        exact prior
      have nextWidth := unaryCountNextWidth before
      have grantA (i : Nat) (hi : i<2*2^j) :
          ownsA (unaryCountAddress w.headA i) ∧ scratchA (unaryCountAddress w.headA i) := by
        rw [atA]
        exact frameA i (by omega)
      have grantB (i : Nat) (hi : i<2*2^j) :
          ownsB (unaryCountAddress w.headB i) ∧ scratchB (unaryCountAddress w.headB i) := by
        rw [atB]
        exact frameB i (by omega)
      obtain ⟨trace,next⟩ := unaryCountLiteralRound V ab ba banks s j w before localReady
        ownsA ownsB scratchA scratchB grantA grantB countRulerLow countRulerHigh
      have cut (k : Nat) : r (tick+k)=run T w k := unaryLiteralScheduleAdd T c tick k
      refine ⟨?_,?_⟩
      · change unaryCountReady V A B s (j+1) (r (tick+unaryCountRoundTicks j))
        rw [cut,← atA,← atB]
        exact next
      · intro t ht
        by_cases reached : t≤tick
        · exact earlier t reached
        · let k := t-tick
          have time : t=tick+k := by dsimp only [k]; omega
          have fit : k≤unaryCountRoundTicks j := by
            change t≤tick+unaryCountRoundTicks j at ht
            dsimp only [k]
            omega
          obtain ⟨noNine,a,b,ka,kb⟩ := trace k fit
          obtain ⟨u,hu,ua⟩ := a
          obtain ⟨v,hv,vb⟩ := b
          have envelope : max s (2*2^j)≤2^s := max_le size nextWidth
          have carry := (earlier tick (Nat.le_refl _)).1
          have eq : r t=run T w k := (congrArg r time).trans (cut k)
          rw [eq]
          refine ⟨⟨⟨u,lt_of_lt_of_le hu envelope,?_⟩,⟨v,lt_of_lt_of_le hv envelope,?_⟩,
            fun z => (ka z).trans (carry.2.2.1 z),
            fun z => (kb z).trans (carry.2.2.2 z)⟩,noNine⟩
          · rw [← atA]
            exact ua
          · rw [← atB]
            exact vb
  have allReady (j : Nat) (hi : j≤s) := (chrono j hi).1
  obtain ⟨readyLast,lastSafe⟩ := chrono s (Nat.le_refl _)
  let last := r stop
  obtain ⟨lastMode,lastA,lastB,lastHead,lastCount,lastRuler⟩ := readyLast
  have headLast : unaryCountHeader U last.tapeB last.headB s := by
    rw [show last.headB=B from lastB]
    exact lastHead
  have countLast : unaryCountProgress U last.tapeB last.headB s s := by
    rw [show last.headB=B from lastB]
    exact lastCount
  obtain ⟨finishSafe,finishModes,finish⟩ := unaryCountLiteralFinish U ab ba
    (unaryCountLiveSide s s) s last positive lastMode headLast countLast
  have finishCut (i : Nat) : r (stop+i)=run T last i := unaryLiteralScheduleAdd T c stop i
  have ends : x=⟨9,last.tapeA,last.tapeB,A,B⟩ := by
    change r (stop+2*s)=_
    rw [finishCut]
    exact finish.trans (by rw [show last.headA=A from lastA,show last.headB=B from lastB])
  have pre (t : Nat) (ht : t<n) : (r t).state≠9 := by
    by_cases inRounds : t≤stop
    · exact (lastSafe t inRounds).2
    · let i := t-stop
      have time : t=stop+i := by dsimp only [i]; omega
      have fits : i<2*s := by change t<stop+2*s at ht; dsimp only [i]; omega
      have eq : r t=run T last i := (congrArg r time).trans (finishCut i)
      rw [eq]
      rcases finishModes i fits with pick | rewind
      · rw [pick,unaryCountLiveSideFinal]
        decide
      · rw [rewind]
        decide
  have safe (t : Nat) (ht : t≤n) : Safe (r t) := by
    by_cases inRounds : t≤stop
    · exact (lastSafe t inRounds).1
    · let i := t-stop
      have time : t=stop+i := by dsimp only [i]; omega
      have fits : i≤2*s := by change t≤stop+2*s at ht; dsimp only [i]; omega
      obtain ⟨headAAt,⟨k,ki,headBAt⟩,tapeA,tapeB⟩ := finishSafe i fits
      have eq : r t=run T last i := (congrArg r time).trans (finishCut i)
      rw [eq]
      have carry := (lastSafe stop (Nat.le_refl _)).1
      have atA : (run T last i).headA=A := headAAt.trans lastA
      have atB : (run T last i).headB=unaryCountAddress B k :=
        headBAt.trans (congrArg (fun anchor => unaryCountAddress anchor k) lastB)
      exact ⟨⟨0,Nat.two_pow_pos _,atA.trans (zeroAddr _).symm⟩,
        ⟨k,by omega,atB⟩,
        fun z => (congrArg (fun w : Int → Fin a => U.keepA (w z)) tapeA).trans (carry.2.2.1 z),
        fun z => (congrArg (fun w : Int → Fin b => U.keepB (w z)) tapeB).trans (carry.2.2.2 z)⟩
  have rulerFinal : unaryCountRulerPresent V false (2^s) A B last.tapeA last.tapeB := by
    have ruler : unaryCountRulerPresent V (unaryCountLiveSide s s) (2^s) A B last.tapeA last.tapeB := lastRuler
    rwa [unaryCountLiveSideFinal] at ruler
  refine ⟨allReady,pre,safe,?_⟩
  rw [ends]
  exact ⟨rfl,rfl,rfl,lastHead,lastCount,rulerFinal,(unaryCountCompleteClock s).1,(unaryCountCompleteClock s).2⟩

end TwoTapes.Physical.Preparation
