module
public import WindowUnaryConsumedRows

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem unaryLiteralHold {n : Nat} (t : Int → Fin n) (z : Int) :
    overwrite t z (t z)=t := by
  funext i
  by_cases eq : i=z <;> simp [overwrite,eq]

private theorem unaryLiteralReadonlyStep {a b : Nat} (T : Table 21 a b)
    (c : Configuration 21 a b) (q : Fin 21) (m : Motion)
    (row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=
      ⟨q,c.tapeA c.headA,c.tapeB c.headB,.stay,m⟩) :
    step T c=⟨q,c.tapeA,c.tapeB,c.headA,c.headB+m.delta⟩ := by
  unfold step
  dsimp only
  rw [row]
  simp only [unaryLiteralHold,show Motion.stay.delta=0 from rfl,Int.add_zero]

/-- Real saturated-header finish in the actual original unary counted
table: the picker reaches the true last token, q8 rewinds to the true
first token, and first q9 occurs on the exact 2s tick. No ruler bit,
other tape, header, or outside cell is touched. -/
theorem unaryCountLiteralFinish {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (ab ba : Table 6 a b) (onA : Bool) (s : Nat) (c : Configuration 21 a b)
    (positive : 0<s) (entry : c.state=unaryCountPick onA)
    (header : unaryCountHeader U c.tapeB c.headB s)
    (progress : unaryCountProgress U c.tapeB c.headB s s) :
    let R := run (unaryCountTable U ab ba) c
    (∀ t≤2*s, (R t).headA=c.headA ∧
      (∃ i : Nat, i<s ∧ (R t).headB=unaryCountAddress c.headB i) ∧
      (R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB) ∧
    (∀ t<2*s, (R t).state=unaryCountPick onA ∨ (R t).state=8) ∧
    R (2*s)=⟨9,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
  intro R
  let T := unaryCountTable U ab ba
  let B (i : Nat) := unaryCountAddress c.headB i
  have zeroB : B 0=c.headB := by simp [B,unaryCountAddress]
  have nextB (i : Nat) : B (i+1)=B i+1 := by
    change c.headB+((i+1 : Nat) : Int)=c.headB+(i : Int)+1
    simp only [Int.natCast_add]
    omega
  have backB (i : Nat) (hi : 0<i) : B (i-1)=B i+(-1) := by
    have h := nextB (i-1)
    rw [show i-1+1=i by omega] at h
    omega
  let x (i : Nat) : Configuration 21 a b :=
    ⟨unaryCountPick onA,c.tapeA,c.tapeB,c.headA,B i⟩
  let y (i : Nat) : Configuration 21 a b :=
    ⟨8,c.tapeA,c.tapeB,c.headA,B i⟩
  have outward (i : Nat) (hi : i<s) : R i=x i := by
    induction i with
    | zero =>
      change c=⟨unaryCountPick onA,c.tapeA,c.tapeB,c.headA,B 0⟩
      rw [zeroB,← entry]
    | succ i ih =>
      have basic : i<s := by omega
      have hd := header i basic
      have yes : U.consumed (c.tapeB (B i))=true := by
        exact (progress i basic).trans (decide_eq_true basic)
      have notLast : U.last (U.keepB (c.tapeB (B i)))=false := by
        exact hd.2.2.trans (decide_eq_false (by omega))
      have row := unaryCountSkipRow U ab ba onA (c.tapeA c.headA) (c.tapeB (B i)) hd.1 yes notLast
      change step T (R i)=x (i+1)
      rw [ih basic,unaryLiteralReadonlyStep T (x i) _ .right row]
      exact congrArg
        (fun z => (⟨unaryCountPick onA,c.tapeA,c.tapeB,c.headA,z⟩ : Configuration 21 a b))
        (nextB i).symm
  have turn : R s=y (s-1) := by
    have inside : s-1<s := by omega
    have hd := header (s-1) inside
    have yes : U.consumed (c.tapeB (B (s-1)))=true := by
      exact (progress (s-1) inside).trans (decide_eq_true inside)
    have last : U.last (U.keepB (c.tapeB (B (s-1))))=true := by
      exact hd.2.2.trans (decide_eq_true (by omega))
    have row := unaryCountExhaustRow U ab ba onA (c.tapeA c.headA) (c.tapeB (B (s-1))) hd.1 yes last
    calc
      R s = R ((s-1)+1) := congrArg R (by omega)
      _ = step T (R (s-1)) := rfl
      _ = step T (x (s-1)) := by rw [outward _ inside]
      _ = y (s-1) := by
        rw [unaryLiteralReadonlyStep T (x (s-1)) _ .stay row]
        simp [x,y,show Motion.stay.delta=0 from rfl]
  have inward (j : Nat) (hj : j<s) : R (s+j)=y (s-1-j) := by
    induction j with
    | zero => simpa only [Nat.add_zero,Nat.sub_zero] using turn
    | succ j ih =>
      let i := s-1-j
      have ip : 0<i := by dsimp [i]; omega
      have inside : i<s := by dsimp [i]; omega
      have hd := header i inside
      have notFirst : U.first (U.keepB (c.tapeB (B i)))=false :=
        hd.2.1.trans (decide_eq_false (Nat.ne_of_gt ip))
      have row : T (y i).state ((y i).tapeA (y i).headA) ((y i).tapeB (y i).headB)=
          ⟨8,c.tapeA c.headA,c.tapeB (B i),.stay,.left⟩ := by
        change unaryCountTable U ab ba 8 (c.tapeA c.headA) (c.tapeB (B i))=_
        rw [unaryCountFinishRow U ab ba _ _ hd.1,notFirst]
        rfl
      change step T (R (s+j))=y (s-1-(j+1))
      rw [ih (by omega),unaryLiteralReadonlyStep T (y i) _ .left row]
      have position : B i+(-1)=B (s-1-(j+1)) := by
        rw [show s-1-(j+1)=i-1 by dsimp [i]; omega,backB i ip]
      exact congrArg (fun z => (⟨8,c.tapeA,c.tapeB,c.headA,z⟩ : Configuration 21 a b)) position
  have final : R (2*s)=⟨9,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
    have atPrev : R (s+(s-1))=y 0 := by
      simpa only [Nat.sub_self] using inward (s-1) (by omega)
    have hd := header 0 positive
    have first : U.first (U.keepB (c.tapeB (B 0)))=true :=
      hd.2.1.trans (decide_eq_true rfl)
    have row : T (y 0).state ((y 0).tapeA (y 0).headA) ((y 0).tapeB (y 0).headB)=
        ⟨9,c.tapeA c.headA,c.tapeB (B 0),.stay,.stay⟩ := by
      change unaryCountTable U ab ba 8 (c.tapeA c.headA) (c.tapeB (B 0))=_
      rw [unaryCountFinishRow U ab ba _ _ hd.1,first]
      rfl
    rw [show 2*s=s+(s-1)+1 by omega]
    change step T (R (s+(s-1)))=_
    rw [atPrev,unaryLiteralReadonlyStep T (y 0) _ .stay row]
    simp [y,zeroB,show Motion.stay.delta=0 from rfl]
  refine ⟨?_,?_,final⟩
  · intro t ht
    by_cases out : t<s
    · rw [outward t out]
      exact ⟨rfl,⟨t,out,rfl⟩,rfl,rfl⟩
    · by_cases endAt : t=2*s
      · rw [endAt,final]
        exact ⟨rfl,⟨0,positive,zeroB.symm⟩,rfl,rfl⟩
      · let j := t-s
        have jp : j<s := by dsimp [j]; omega
        have time : t=s+j := by dsimp [j]; omega
        rw [time,inward j jp]
        exact ⟨rfl,⟨s-1-j,by omega,rfl⟩,rfl,rfl⟩
  · intro t ht
    by_cases out : t<s
    · rw [outward t out]
      exact Or.inl rfl
    · let j := t-s
      have jp : j<s := by dsimp [j]; omega
      have time : t=s+j := by dsimp [j]; omega
      rw [time,inward j jp]
      exact Or.inr rfl

end TwoTapes.Physical.Preparation
