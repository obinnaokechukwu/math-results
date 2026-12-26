module

public import WindowUnaryLiteralMeasuredShortTrim

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Through a genuinely positive measured trim no old q0 scan
encounters an all-three-bits singleton. The complete forward pose
is proved from the original source endpoint tests; after the actual
erasure the fixed trim table never re-enters q0. -/
theorem literalTrimNoEarlySingleton {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := k) U) (m : Nat) (c : Configuration 5 a b)
    (room : 2≤m) (entry : c.state=0)
    (extent : literalShortExtent S c.headB c.tapeB m) :
    let T := literalMeasuredShortTrimTable S
    let R := run T c
    ∀ t : Nat, let x := R t; let b₀ := x.tapeB x.headB
      ¬(x.state=0 ∧ S.live b₀=true ∧ S.first b₀=true ∧ S.last b₀=true) := by
  intro T R t x b₀
  let A := c.headA
  let B := c.headB
  let addr (i : Nat) := unaryCountAddress B i
  have a0 : addr 0=B := by simp [addr,unaryCountAddress]
  have right (i : Nat) : addr (i+1)=addr i+1 := by
    simp [addr,unaryCountAddress,Int.add_assoc]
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
  have atM : (R m).state=1 := by
    have clock : m-1+1=m := by omega
    let z := addr (m-1)
    have last : S.last (c.tapeB z)=true :=
      (extent (m-1) (by omega)).2.2.trans (by simp [clock])
    rw [← clock]
    change (step T (R (m-1))).state=_
    rw [forward (m-1) (by omega)]
    change (T 0 (c.tapeA A) (c.tapeB z)).state=_
    have row : T 0 (c.tapeA A) (c.tapeB z)=
        ⟨1,c.tapeA A,S.put (c.tapeB z) false false false,.stay,.left⟩ := by
      simp [T,literalMeasuredShortTrimTable,last]
    rw [row]
  have stepNonzero (q : Configuration 5 a b) (h : q.state≠0) : (step T q).state≠0 := by
    change (T q.state (q.tapeA q.headA) (q.tapeB q.headB)).state≠0
    unfold T literalMeasuredShortTrimTable
    rw [ite_eq_right h]
    by_cases one : q.state=1
    · rw [ite_eq_left one]
      exact (by decide : (2 : Fin 5)≠0)
    · rw [ite_eq_right one]
      by_cases two : q.state=2
      · rw [ite_eq_left two]
        split
        · exact (by decide : (3 : Fin 5)≠0)
        · exact (by decide : (2 : Fin 5)≠0)
      · rw [ite_eq_right two]
        exact h
  have forever (n : Nat) : (R (m+n)).state≠0 := by
    induction n with
    | zero => rw [Nat.add_zero,atM]; decide
    | succ n ih =>
      change (step T (R (m+n))).state≠0
      exact stepNonzero _ ih
  rintro ⟨mode,_,first,last⟩
  by_cases early : t<m
  · have word : b₀=c.tapeB (addr t) := by
      change (R t).tapeB (R t).headB=_
      rw [forward t early]
    rw [word] at first last
    have bits := extent t early
    have f : t=0 := of_decide_eq_true (bits.2.1.symm.trans first)
    have l : t+1=m := of_decide_eq_true (bits.2.2.symm.trans last)
    omega
  · have clock : m+(t-m)=t := by omega
    have forbidden : (R (m+(t-m))).state=0 := by rw [clock]; exact mode
    exact forever (t-m) forbidden


private theorem literalExtraOffsetZero (b : Int) : unaryCountAddress b 0=b := by
  simp [unaryCountAddress]
private theorem literalExtraHoldPut {n : Nat} (t : Int → Fin n) (z : Int) :
    overwrite t z (t z)=t := by
  funext i
  by_cases eq : i=z <;> simp [overwrite,eq]

/-- Copies of the proven finite trim rows. Physical mode 12 is positive
completion; mode 13 is explicit zero (not a dirty singleton header). -/
def literalExtraTrimMode (phase : Fin 2) (q : Fin 5) : Fin 14 :=
  if q=3 then (if phase=0 then 6 else 12)
  else ⟨6*phase.val+q.val, by have hp := phase.isLt; have hq := q.isLt; omega⟩

def literalExtraTrimLift {a b : Nat} (phase : Fin 2) (c : Configuration 5 a b) : Configuration 14 a b :=
  ⟨literalExtraTrimMode phase c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

def literalExtraTrimTable {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := p) U) : Table 14 a b :=
  fun q x y =>
    if q.val<12 then
      let phase := Fin.ofNat 2 (q.val/6)
      let localMode := Fin.ofNat 5 (q.val%6)
      if localMode=0 ∧ S.live y=true ∧ S.first y=true ∧ S.last y=true then
        ⟨13,x,S.put y false false false,.stay,.stay⟩
      else
        let row := literalMeasuredShortTrimTable S localMode x y
        ⟨literalExtraTrimMode phase row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

private theorem literalExtraActiveMode {phase : Fin 2} {q : Fin 5} (hq : q.val<3) :
    (literalExtraTrimMode phase q).val<12 ∧
    Fin.ofNat 2 ((literalExtraTrimMode phase q).val/6)=phase ∧
    Fin.ofNat 5 ((literalExtraTrimMode phase q).val%6)=q := by
  have ne : q≠3 := fun h => by rw [h] at hq; change 3<3 at hq; omega
  have phaseLt := phase.isLt
  unfold literalExtraTrimMode
  rw [ite_eq_right ne]
  change 6*phase.val+q.val<12 ∧ _ ∧ _
  refine ⟨by omega, ?_, ?_⟩
  · apply Fin.ext
    change ((6*phase.val+q.val)/6)%2=phase.val
    omega
  · apply Fin.ext
    change ((6*phase.val+q.val)%6)%5=q.val
    omega

/-- When the measured old run finishes a positive trim, the singleton
intercept cannot occur on any live step of that same run: it would have
taken the absorbing old refusal row rather than its checked producing edge. -/
theorem literalExtraPositiveReplays {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := p) U) (phase : Fin 2) (m : Nat)
    (c : Configuration 5 a b)
    (room : 2≤m) (entry : c.state=0)
    (extent : literalShortExtent S c.headB c.tapeB m)
    (ownsA ownsB writeShort : Int → Prop)
    (anchor : ownsA c.headA)
    (read : ∀ i : Nat, i<m → ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<m, writeShort (unaryCountAddress c.headB i)) :
    ∀ t : Nat, t≤2*m →
      run (literalExtraTrimTable S) (literalExtraTrimLift phase c) t =
        literalExtraTrimLift phase (run (literalMeasuredShortTrimTable S) c t) := by
  let T := literalMeasuredShortTrimTable S
  let r := run T c
  obtain ⟨active,_,_,_,_⟩ := literalMeasuredShortTrim S m c room entry extent
    ownsA ownsB writeShort anchor read write
  have one (i : Nat) (hi : i<2*m) :
      step (literalExtraTrimTable S) (literalExtraTrimLift phase (r i)) =
        literalExtraTrimLift phase (step T (r i)) := by
    let x := r i
    let a0 := x.tapeA x.headA
    let b0 := x.tapeB x.headB
    have small : x.state.val<3 := active i hi
    obtain ⟨modeLt,phaseEq,localEq⟩ := literalExtraActiveMode (phase := phase) small
    have noSingleton : ¬ (x.state=0 ∧ S.live b0=true ∧ S.first b0=true ∧ S.last b0=true) :=
      literalTrimNoEarlySingleton S m c room entry extent i
    have actualRow :
        literalExtraTrimTable S (literalExtraTrimMode phase x.state) a0 b0 =
          ⟨literalExtraTrimMode phase (T x.state a0 b0).state,
            (T x.state a0 b0).writeA,(T x.state a0 b0).writeB,
            (T x.state a0 b0).moveA,(T x.state a0 b0).moveB⟩ := by
      unfold literalExtraTrimTable
      simp only [ite_eq_left modeLt,phaseEq,localEq,ite_eq_right noSingleton,T]
    unfold step literalExtraTrimLift
    dsimp only
    rw [actualRow]
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
      change step (literalExtraTrimTable S)
        (run (literalExtraTrimTable S) (literalExtraTrimLift phase c) t) = _
      rw [ih (by omega)]
      exact one t (by omega)

/-- One real owned, stationary, saturation step physically consumes the
last token. Its zero terminal mode is distinct from refusal and ordinary
positive completion. No other tape word or protected layer is changed. -/
theorem literalExtraSingletonToZero {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := p) U) (phase : Fin 2) (c : Configuration 5 a b)
    (entry : c.state=0) (extent : literalShortExtent S c.headB c.tapeB 1)
    (ownsA ownsB writeShort : Int → Prop)
    (anchorA : ownsA c.headA) (anchorB : ownsB c.headB) (lease : writeShort c.headB) :
    let z := step (literalExtraTrimTable S) (literalExtraTrimLift phase c)
    z.state=13 ∧ z.headA=c.headA ∧ z.headB=c.headB ∧ z.tapeA=c.tapeA ∧
    ownsA z.headA ∧ ownsB z.headB ∧ writeShort z.headB ∧
    S.live (z.tapeB c.headB)=false ∧ S.first (z.tapeB c.headB)=false ∧
    S.last (z.tapeB c.headB)=false ∧
    (∀ i : Int, U.keepB (z.tapeB i)=U.keepB (c.tapeB i) ∧
      U.consumed (z.tapeB i)=U.consumed (c.tapeB i) ∧ S.keep (z.tapeB i)=S.keep (c.tapeB i)) ∧
    (∀ i : Int, i≠c.headB → z.tapeB i=c.tapeB i) := by
  intro z
  let out := overwrite c.tapeB c.headB (S.put (c.tapeB c.headB) false false false)
  have obs := extent 0 (by decide)
  rw [literalExtraOffsetZero] at obs
  have bits : S.live (c.tapeB c.headB)=true ∧ S.first (c.tapeB c.headB)=true ∧
      S.last (c.tapeB c.headB)=true := by simpa using obs
  obtain ⟨shape,phaseEq,localEq⟩ := literalExtraActiveMode (phase := phase)
    (q := c.state) (by rw [entry]; decide)
  have hit :
      literalExtraTrimTable S (literalExtraTrimMode phase c.state) (c.tapeA c.headA) (c.tapeB c.headB) =
        ⟨13,c.tapeA c.headA,S.put (c.tapeB c.headB) false false false,.stay,.stay⟩ := by
    have ready : c.state=0 ∧ S.live (c.tapeB c.headB)=true ∧
        S.first (c.tapeB c.headB)=true ∧ S.last (c.tapeB c.headB)=true := ⟨entry,bits⟩
    unfold literalExtraTrimTable
    simp only [ite_eq_left shape,localEq,ite_eq_left ready]
  have image : z=⟨13,c.tapeA,out,c.headA,c.headB⟩ := by
    change step (literalExtraTrimTable S) (literalExtraTrimLift phase c)=_
    unfold step literalExtraTrimLift
    dsimp only
    rw [hit,literalExtraHoldPut]
    simp only [Motion.delta,Int.add_zero]
    rfl
  rw [image]
  have atB : out c.headB=S.put (c.tapeB c.headB) false false false := by simp [out,overwrite]
  have elsewhere (i : Int) (off : i≠c.headB) : out i=c.tapeB i := by simp [out,overwrite,off]
  refine ⟨rfl,rfl,rfl,rfl,anchorA,anchorB,lease,?_,?_,?_,?_,elsewhere⟩
  · change S.live (out c.headB)=false
    rw [atB,S.wroteLive]
  · change S.first (out c.headB)=false
    rw [atB,S.wroteFirst]
  · change S.last (out c.headB)=false
    rw [atB,S.wroteLast]
  · intro i
    change U.keepB (out i)=U.keepB (c.tapeB i) ∧
      U.consumed (out i)=U.consumed (c.tapeB i) ∧ S.keep (out i)=S.keep (c.tapeB i)
    by_cases h : i=c.headB
    · subst i
      rw [atB]
      exact ⟨S.holdsHeader _ _ _ _,S.holdsCount _ _ _ _,S.holdsKeep _ _ _ _⟩
    · rw [elsewhere i h]
      exact ⟨rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
