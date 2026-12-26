module
public import WindowUnaryCountLiteralClear

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem literalBootHold {n : Nat} (t : Int → Fin n) (z : Int) :
    overwrite t z (t z)=t := by
  funext i
  by_cases h : i=z <;> simp [overwrite,h]

/-- Real dirty header gives the picker, original anchors, zero consumed
progress and the parity-selected one-cell ruler at exact tick 2s. -/
theorem unaryCountLiteralBoot {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (ab ba : Table 6 a b) (s : Nat) (c : Configuration 21 a b)
    (positive : 0<s) (entry : c.state=0)
    (header : unaryCountHeader U c.tapeB c.headB s) :
    let R := run (unaryCountTable U ab ba) c
    let x := R (2*s)
    (∀ t≤2*s, (R t).state≠9 ∧ (R t).headA=c.headA ∧
      (∃ i<s, (R t).headB=unaryCountAddress c.headB i) ∧
      (∀ z, U.keepA ((R t).tapeA z)=U.keepA (c.tapeA z)) ∧
      (∀ z, U.keepB ((R t).tapeB z)=U.keepB (c.tapeB z))) ∧
    x.state=unaryCountPick (unaryCountSeedOnA s) ∧ x.headA=c.headA ∧ x.headB=c.headB ∧
    unaryCountHeader U x.tapeB c.headB s ∧ unaryCountProgress U x.tapeB c.headB s 0 ∧
    (if unaryCountSeedOnA s then x.tapeA c.headA=U.singleA (c.tapeA c.headA)
      else x.tapeB c.headB=U.singleB ((R s).tapeB c.headB)) := by
  intro R x
  let T := unaryCountTable U ab ba
  let B (i : Nat) := unaryCountAddress c.headB i
  let clear := R s
  let side := unaryCountSeedOnA s
  let rewind (i : Nat) : Configuration 21 a b :=
    ⟨unaryCountRewindMode s,clear.tapeA,clear.tapeB,c.headA,B i⟩
  have zeroB : B 0=c.headB := by simp [B,unaryCountAddress]
  have Bne {i : Nat} (positive : 0<i) : B i≠B 0 := by
    change c.headB+(i : Int)≠c.headB+0
    omega
  have backB (i : Nat) (hi : 0<i) : B (i-1)=B i+(-1) := by
    change c.headB+((i-1 : Nat) : Int)=c.headB+(i : Int)+(-1)
    rw [Int.natCast_sub (by omega : 1≤i)]
    omega
  have chart := unaryCountLiteralClear U ab ba s c positive entry header
  obtain ⟨mode,a0,b0,aTape,bKeep,used,_⟩ := chart s (Nat.le_refl _)
  have clearMode : clear.state=unaryCountRewindMode s := by
    simpa only [ite_true] using mode
  have clearA : clear.headA=c.headA := a0
  have clearB : clear.headB=B (s-1) := by
    simpa only [Nat.min_eq_right (Nat.sub_le _ _)] using b0
  have clearTapeA : clear.tapeA=c.tapeA := aTape
  have clearKeepB (z : Int) : U.keepB (clear.tapeB z)=U.keepB (c.tapeB z) := bKeep z
  have atEnd : clear=rewind (s-1) := by
    unfold rewind
    exact (congrArg₂ (fun aa bb =>
      (⟨clear.state,clear.tapeA,clear.tapeB,aa,bb⟩ : Configuration 21 a b)) clearA clearB).trans
      (congrArg (fun q =>
        (⟨q,clear.tapeA,clear.tapeB,c.headA,B (s-1)⟩ : Configuration 21 a b)) clearMode)
  have headerClear : unaryCountHeader U clear.tapeB c.headB s := by
    intro i hi
    dsimp only
    rw [bKeep]
    exact header i hi
  have travel (t : Nat) (ht : t<s) : R (s+t)=rewind (s-1-t) := by
    induction t with
    | zero => simpa only [Nat.add_zero,Nat.sub_zero] using atEnd
    | succ t ih =>
      let i := s-1-t
      have ip : 0<i := by dsimp [i]; omega
      have small : i<s := by dsimp [i]; omega
      have h := headerClear i small
      have row : T (rewind i).state ((rewind i).tapeA (rewind i).headA)
          ((rewind i).tapeB (rewind i).headB)=
          ⟨unaryCountRewindMode s,clear.tapeA c.headA,clear.tapeB (B i),.stay,.left⟩ := by
        change unaryCountTable U ab ba (unaryCountRewindMode s) (clear.tapeA c.headA) (clear.tapeB (B i))=_
        rw [unaryCountSeedRow U ab ba _ _ h.1 s,h.2.1,decide_eq_false (Nat.ne_of_gt ip)]
        rfl
      change step T (R (s+t))=_
      rw [ih (by omega)]
      unfold step
      dsimp only
      rw [row]
      change (⟨_,overwrite clear.tapeA c.headA (clear.tapeA c.headA),
        overwrite clear.tapeB (B i) (clear.tapeB (B i)),
        c.headA+0,B i+(-1)⟩ : Configuration 21 a b)=_
      rw [literalBootHold,literalBootHold,Int.add_zero,←backB i ip]
      rfl
  have firstToken := headerClear 0 positive
  let y := rewind 0
  let bankA := if side then overwrite clear.tapeA c.headA (U.singleA (clear.tapeA c.headA)) else clear.tapeA
  let bankB := if side then clear.tapeB else overwrite clear.tapeB c.headB (U.singleB (clear.tapeB c.headB))
  have seeded : x=⟨unaryCountPick side,bankA,bankB,c.headA,c.headB⟩ := by
    have row : T y.state (y.tapeA y.headA) (y.tapeB y.headB)=
        ⟨unaryCountPick side,(if side then U.singleA (clear.tapeA c.headA) else clear.tapeA c.headA),
          (if side then clear.tapeB (B 0) else U.singleB (clear.tapeB (B 0))),.stay,.stay⟩ := by
      change unaryCountTable U ab ba (unaryCountRewindMode s) (clear.tapeA c.headA) (clear.tapeB (B 0))=_
      have first : U.first (U.keepB (clear.tapeB (B 0)))=true :=
        firstToken.2.1.trans (decide_eq_true rfl)
      rw [unaryCountSeedRow U ab ba _ _ firstToken.1 s,first]
      rfl
    change R (2*s)=_
    rw [show 2*s=s+(s-1)+1 by omega]
    change step T (R (s+(s-1)))=_
    rw [travel (s-1) (by omega),Nat.sub_self]
    change step T y=_
    unfold step
    dsimp only
    rw [row]
    cases hs : side <;>
      simp [hs,bankA,bankB,y,rewind,zeroB,literalBootHold,Motion.delta]
  have keepA (z : Int) : U.keepA (bankA z)=U.keepA (c.tapeA z) := by
    have before : U.keepA (clear.tapeA z)=U.keepA (c.tapeA z) :=
      congrArg (fun w => U.keepA (w z)) clearTapeA
    cases hs : side
    · have skipped : bankA=clear.tapeA := by simp [bankA,hs]
      rw [skipped]
      exact before
    · have picked : bankA=overwrite clear.tapeA c.headA (U.singleA (clear.tapeA c.headA)) := by
        simp [bankA,hs]
      rw [picked]
      by_cases atHome : z=c.headA
      · subst z
        rw [show overwrite clear.tapeA c.headA (U.singleA (clear.tapeA c.headA)) c.headA=
          U.singleA (clear.tapeA c.headA) by simp [overwrite],U.seedKeepA]
        exact before
      · rw [show overwrite clear.tapeA c.headA (U.singleA (clear.tapeA c.headA)) z=clear.tapeA z
          by simp [overwrite,atHome]]
        exact before
  have keepB (z : Int) : U.keepB (bankB z)=U.keepB (c.tapeB z) := by
    cases hs : side
    · have picked : bankB=overwrite clear.tapeB c.headB (U.singleB (clear.tapeB c.headB)) := by
        simp [bankB,hs]
      rw [picked]
      by_cases atHome : z=c.headB
      · subst z
        rw [show overwrite clear.tapeB c.headB (U.singleB (clear.tapeB c.headB)) c.headB=
          U.singleB (clear.tapeB c.headB) by simp [overwrite],U.seedKeepB]
        exact clearKeepB c.headB
      · rw [show overwrite clear.tapeB c.headB (U.singleB (clear.tapeB c.headB)) z=clear.tapeB z
          by simp [overwrite,atHome]]
        exact clearKeepB z
    · have picked : bankB=clear.tapeB := by simp [bankB,hs]
      rw [picked]
      exact clearKeepB z
  have consumed (i : Nat) (hi : i<s) : U.consumed (bankB (B i))=false := by
    have old : U.consumed (clear.tapeB (B i))=false := by
      rw [show clear.tapeB (B i)=U.putCount (c.tapeB (B i)) false from used i hi,U.countRead]
    cases hs : side
    · by_cases iz : i=0
      · subst i
        simp [bankB,hs,zeroB,overwrite,U.seedCount,show U.consumed (clear.tapeB c.headB)=false by simpa [zeroB] using old]
      · have ne : B i≠c.headB := by rw [←zeroB]; exact Bne (Nat.pos_of_ne_zero iz)
        simp [bankB,hs,overwrite,ne,old]
    · simpa [bankB,hs] using old
  refine ⟨?_,?_⟩
  · intro t ht
    by_cases pre : t≤s
    · obtain ⟨mode',a,b,hA,kB,_,_⟩ := chart t pre
      refine ⟨?_,a,⟨min t (s-1),by omega,b⟩,?_,kB⟩
      · rw [mode']
        by_cases eq : t=s
        · rw [ite_eq_left eq]
          unfold unaryCountRewindMode
          split <;> decide
        · rw [ite_eq_right eq]
          unfold unaryCountClearMode
          split <;> decide
      · intro z
        rw [hA]
    · by_cases finish : t=2*s
      · rw [finish,show R (2*s)=_ from seeded]
        have no : unaryCountPick side≠9 := by cases side <;> decide
        exact ⟨no,rfl,⟨0,positive,zeroB.symm⟩,keepA,keepB⟩
      · let j := t-s
        have fits : j<s := by dsimp [j]; omega
        have time : t=s+j := by dsimp [j]; omega
        rw [time,travel j fits]
        have no : unaryCountRewindMode s≠9 := by unfold unaryCountRewindMode; split <;> decide
        exact ⟨no,rfl,⟨s-1-j,by omega,rfl⟩,fun z => congrArg (fun w => U.keepA (w z)) aTape,bKeep⟩
  · rw [seeded]
    refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
    · intro i hi
      simpa only [keepB] using header i hi
    · intro i hi
      change U.consumed (bankB (B i))=decide (i<0)
      rw [decide_eq_false (Nat.not_lt_zero _)]
      exact consumed i hi
    · change (if side then bankA c.headA=U.singleA (c.tapeA c.headA)
        else bankB c.headB=U.singleB (clear.tapeB c.headB))
      by_cases yes : side=true
      · rw [ite_eq_left yes]
        have ink : bankA c.headA=U.singleA (clear.tapeA c.headA) := by
          simp [bankA,yes,overwrite]
        rw [ink,clearTapeA]
      · rw [ite_eq_right yes]
        simp [bankB,yes,overwrite]

end TwoTapes.Physical.Preparation
