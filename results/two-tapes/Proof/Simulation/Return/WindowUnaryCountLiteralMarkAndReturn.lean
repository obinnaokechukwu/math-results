module
public import WindowUnaryConsumedRows

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem literalMarkHold {n : Nat} (t : Int → Fin n) (z : Int) :
    overwrite t z (t z)=t := by
  funext i
  by_cases h : i=z <;> simp [overwrite,h]

private theorem literalMarkReadonly {a b : Nat} (T : Table 21 a b)
    (c : Configuration 21 a b) (q : Fin 21) (m : Motion)
    (row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=
      ⟨q,c.tapeA c.headA,c.tapeB c.headB,.stay,m⟩) :
    step T c=⟨q,c.tapeA,c.tapeB,c.headA,c.headB+m.delta⟩ := by
  unfold step
  dsimp only
  rw [row]
  simp only [literalMarkHold,show Motion.stay.delta=0 from rfl,Int.add_zero]

/-- Actual next-token selection, marking and measured return into
the appropriate six-row ruler bank on the unchanged original table. -/
theorem unaryCountLiteralMarkAndReturn {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (ab ba : Table 6 a b) (onA : Bool) (s j : Nat) (c : Configuration 21 a b)
    (inside : j<s) (entry : c.state=unaryCountPick onA)
    (header : unaryCountHeader U c.tapeB c.headB s)
    (progress : unaryCountProgress U c.tapeB c.headB s j) :
    let T := unaryCountTable U ab ba
    let R := run T c
    let z := unaryCountAddress c.headB j
    let marked := overwrite c.tapeB z (U.putCount (c.tapeB z) true)
    (∀ t≤j, R t=⟨unaryCountPick onA,c.tapeA,c.tapeB,c.headA,unaryCountAddress c.headB t⟩) ∧
    (∀ t≤j, R (j+1+t)=⟨unaryCountReturn onA,c.tapeA,marked,c.headA,unaryCountAddress c.headB (j-t)⟩) ∧
    R (2*j+2)=⟨unaryCountBank onA,c.tapeA,marked,c.headA,c.headB⟩ ∧
    (∀ z, U.keepB (marked z)=U.keepB (c.tapeB z)) ∧
    (∀ (read : Fin b → Bool), (∀ y v, read (U.putCount y v)=read y) →
      ∀ z, read (marked z)=read (c.tapeB z)) ∧
    unaryCountHeader U marked c.headB s ∧ unaryCountProgress U marked c.headB s (j+1) := by
  intro T R z marked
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
  have neB {i k : Nat} (h : i≠k) : B i≠B k := by
    change c.headB+(i : Int)≠c.headB+(k : Int)
    omega
  let x (i : Nat) : Configuration 21 a b := ⟨unaryCountPick onA,c.tapeA,c.tapeB,c.headA,B i⟩
  let y (i : Nat) : Configuration 21 a b := ⟨unaryCountReturn onA,c.tapeA,marked,c.headA,B i⟩
  have outward (i : Nat) (hi : i≤j) : R i=x i := by
    induction i with
    | zero =>
      change c=⟨unaryCountPick onA,c.tapeA,c.tapeB,c.headA,B 0⟩
      rw [zeroB,← entry]
    | succ i ih =>
      have basic : i<s := by omega
      have hd := header i basic
      have yes : U.consumed (c.tapeB (B i))=true :=
        (progress i basic).trans (decide_eq_true (by omega))
      have notLast : U.last (U.keepB (c.tapeB (B i)))=false :=
        hd.2.2.trans (decide_eq_false (by omega))
      have row := unaryCountSkipRow U ab ba onA (c.tapeA c.headA) (c.tapeB (B i)) hd.1 yes notLast
      change step T (R i)=x (i+1)
      rw [ih (by omega),literalMarkReadonly T (x i) _ .right row]
      exact congrArg (fun z => (⟨unaryCountPick onA,c.tapeA,c.tapeB,c.headA,z⟩ :
        Configuration 21 a b)) (nextB i).symm
  have preserved (addr : Int) : U.keepB (marked addr)=U.keepB (c.tapeB addr) := by
    by_cases h : addr=z
    · subst addr
      simp [marked,overwrite,U.countKeep]
    · simp [marked,overwrite,h]
  have chart : unaryCountHeader U marked c.headB s := by
    intro i hi
    dsimp only
    rw [preserved]
    exact header i hi
  have markedNext : R (j+1)=y j := by
    have hd := header j inside
    have unused : U.consumed (c.tapeB (B j))=false :=
      (progress j inside).trans (decide_eq_false (Nat.lt_irrefl j))
    have row : T (x j).state ((x j).tapeA (x j).headA) ((x j).tapeB (x j).headB)=
        ⟨unaryCountReturn onA,c.tapeA c.headA,U.putCount (c.tapeB (B j)) true,.stay,.stay⟩ :=
      unaryCountMarkRow U ab ba onA (c.tapeA c.headA) (c.tapeB (B j)) hd.1 unused
    change step T (R j)=_
    rw [outward j (Nat.le_refl _)]
    unfold step
    dsimp only
    rw [row]
    change (⟨unaryCountReturn onA,overwrite c.tapeA c.headA (c.tapeA c.headA),
      marked,c.headA+0,B j+0⟩ : Configuration 21 a b)=_
    rw [literalMarkHold,Int.add_zero,Int.add_zero]
  have inward (i : Nat) (hi : i≤j) : R (j+1+i)=y (j-i) := by
    induction i with
    | zero => simpa only [Nat.add_zero,Nat.sub_zero] using markedNext
    | succ i ih =>
      let k := j-i
      have positive : 0<k := by dsimp [k]; omega
      have small : k<s := by dsimp [k]; omega
      have hd := chart k small
      have row : T (y k).state ((y k).tapeA (y k).headA) ((y k).tapeB (y k).headB)=
          ⟨unaryCountReturn onA,c.tapeA c.headA,marked (B k),.stay,.left⟩ := by
        change unaryCountTable U ab ba (unaryCountReturn onA) (c.tapeA c.headA) (marked (B k))=_
        rw [unaryCountReturnRow U ab ba _ _ _ hd.1,hd.2.1,
          decide_eq_false (Nat.ne_of_gt positive)]
        rfl
      change step T (R (j+1+i))=y (j-(i+1))
      rw [ih (by omega),literalMarkReadonly T (y k) _ .left row]
      have pos : B k+(-1)=B (j-(i+1)) := by
        rw [show j-(i+1)=k-1 by dsimp [k]; omega,backB k positive]
      exact congrArg (fun z => (⟨unaryCountReturn onA,c.tapeA,marked,c.headA,z⟩ :
        Configuration 21 a b)) pos
  have bankEntry : R (2*j+2)=⟨unaryCountBank onA,c.tapeA,marked,c.headA,c.headB⟩ := by
    have h := chart 0 (by omega)
    have row : T (y 0).state ((y 0).tapeA (y 0).headA) ((y 0).tapeB (y 0).headB)=
        ⟨unaryCountBank onA,c.tapeA c.headA,marked (B 0),.stay,.stay⟩ := by
      change unaryCountTable U ab ba (unaryCountReturn onA) (c.tapeA c.headA) (marked (B 0))=_
      rw [unaryCountReturnRow U ab ba _ _ _ h.1,h.2.1,decide_eq_true rfl]
      rfl
    rw [show 2*j+2=j+1+j+1 by omega]
    change step T (R (j+1+j))=_
    rw [inward j (Nat.le_refl _),Nat.sub_self,literalMarkReadonly T (y 0) _ .stay row]
    simp [y,zeroB,show Motion.stay.delta=0 from rfl]
  refine ⟨outward,inward,bankEntry,preserved,?_,chart,?_⟩
  · intro read stable addr
    by_cases h : addr=z
    · subst addr
      simp [marked,overwrite,stable]
    · simp [marked,overwrite,h]
  · intro i hi
    change U.consumed (marked (B i))=_
    by_cases same : i=j
    · subst i
      simp [marked,overwrite,z,B,U.countRead]
    · have outside : B i≠z := neB same
      have ltEq : (i<j) ↔ (i<j+1) := by omega
      have unmarked : marked (B i)=c.tapeB (B i) := by simp [marked,overwrite,outside]
      have prior : U.consumed (c.tapeB (B i))=decide (i<j) := progress i hi
      rw [unmarked,prior]
      by_cases lt : i<j
      · simp only [decide_eq_true lt,decide_eq_true (ltEq.mp lt)]
      · have notNext : ¬i<j+1 := fun h => lt (ltEq.mpr h)
        simp only [decide_eq_false lt,decide_eq_false notNext]

end TwoTapes.Physical.Preparation
