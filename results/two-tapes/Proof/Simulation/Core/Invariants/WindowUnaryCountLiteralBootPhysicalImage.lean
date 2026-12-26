module
public import WindowUnaryCountLiteralClear

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem literalBootHold {n : Nat} (t : Int → Fin n) (z : Int) :
    overwrite t z (t z)=t := by
  funext i
  by_cases h : i=z <;> simp [overwrite,h]

/-- Exact raw endpoint image and strict pre-picker control of the
actual literal Boot, exposing its measured clear/return proof. -/
theorem unaryCountLiteralBootPhysicalImage {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (ab ba : Table 6 a b) (s : Nat) (c : Configuration 21 a b)
    (positive : 0<s) (entry : c.state=0)
    (header : unaryCountHeader U c.tapeB c.headB s) :
    let R := run (unaryCountTable U ab ba) c
    let clear := R s
    let side := unaryCountSeedOnA s
    (∀ t<2*s, (R t).state.val<4) ∧
    R (2*s)=⟨unaryCountPick side,
      if side then overwrite clear.tapeA c.headA (U.singleA (clear.tapeA c.headA)) else clear.tapeA,
      if side then clear.tapeB else overwrite clear.tapeB c.headB (U.singleB (clear.tapeB c.headB)),
      c.headA,c.headB⟩ := by
  intro R clear side
  let x := R (2*s)
  let T := unaryCountTable U ab ba
  let B (i : Nat) := unaryCountAddress c.headB i
  let rewind (i : Nat) : Configuration 21 a b :=
    ⟨unaryCountRewindMode s,clear.tapeA,clear.tapeB,c.headA,B i⟩
  have zeroB : B 0=c.headB := by simp [B,unaryCountAddress]
  have backB (i : Nat) (hi : 0<i) : B (i-1)=B i+(-1) := by
    change c.headB+((i-1 : Nat) : Int)=c.headB+(i : Int)+(-1)
    rw [Int.natCast_sub (by omega : 1≤i)]
    omega
  have chart := unaryCountLiteralClear U ab ba s c positive entry header
  obtain ⟨mode,a0,b0,_,bKeep,_,_⟩ := chart s (Nat.le_refl _)
  have clearMode : clear.state=unaryCountRewindMode s := by
    simpa only [ite_true] using mode
  have clearA : clear.headA=c.headA := a0
  have clearB : clear.headB=B (s-1) := by
    simpa only [Nat.min_eq_right (Nat.sub_le _ _)] using b0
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
  refine ⟨?_,seeded⟩
  intro t ht
  by_cases pre : t≤s
  · have state : (R t).state=(if t=s then unaryCountRewindMode s else unaryCountClearMode t) :=
      (chart t pre).1
    rw [state]
    by_cases eq : t=s
    · rw [ite_eq_left eq]
      unfold unaryCountRewindMode
      split <;> decide
    · rw [ite_eq_right eq]
      unfold unaryCountClearMode
      split <;> decide
  · let j := t-s
    have fits : j<s := by dsimp [j]; omega
    have time : t=s+j := by dsimp [j]; omega
    rw [time,travel j fits]
    change (unaryCountRewindMode s).val<4
    unfold unaryCountRewindMode
    split <;> decide

end TwoTapes.Physical.Preparation
