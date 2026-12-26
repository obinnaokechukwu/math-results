module

public import WindowUnaryCountLiteralSchedule
public import WindowUnaryPainterContLocal
public import WindowUnaryFramePaintActualReversePrefixPositions

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Fixed 26-state original controller from the genuine input header
through its first q21 and first q25, with no assumed initial ruler. -/
theorem unaryActualFrameLowHighFromLiteralCountWithVisits {a b pa pb p : Nat}
    {U : UnaryCountCodec a b pa pb} (V : UnaryCountRulerView U)
    (C : UnaryFramePaintCodec a b p) (same : C.lowB=V.lowB)
    (ab ba : Table 6 a b) (banks : unaryCountLocalBankLaw V ab ba)
    (s : Nat) (c : Configuration 21 a b) (positive : 0<s) (entry : c.state=0)
    (head : unaryCountHeader U c.tapeB c.headB s)
    (ownsA ownsB scratchA scratchB countLease : Int → Prop)
    (frameA : ∀ i : Nat, i<2^s → ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i))
    (frameB : ∀ i : Nat, i<2^s → ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i))
    (headerCount : ∀ i : Nat, i<s → countLease (unaryCountAddress c.headB i))
    (countLow : ∀ y v, V.lowB (U.putCount y v)=V.lowB y)
    (countHigh : ∀ y v, V.highB (U.putCount y v)=V.highB y) :
    let L := 2^s
    let clock := unaryCountCompleteAt s
    let O := unaryCountTable U ab ba
    let P := unaryPainterContTable O V.highB false
    let R := run (unaryFramePaintTable P C) (unaryFramePaintOldCfg (unaryPainterOldCfg c))
    let q9 := run O c clock
    let q21 := R (clock+L)
    let q25 := R (clock+L+L)
    (∀ t≤clock, R t=unaryFramePaintOldCfg (unaryPainterOldCfg (run O c t))) ∧
    (∀ t<clock+L, (R t).state≠21) ∧
    q21=⟨21,q9.tapeA,q9.tapeB,c.headA,c.headB+Int.ofNat (L-1)⟩ ∧
    (∀ t<clock+L+L, (R t).state≠25) ∧ q25.state=25 ∧
    q25.headA=c.headA+Int.ofNat (L-1) ∧ q25.headB=c.headB ∧
    q25.tapeB=q9.tapeB ∧
    (∀ j<L, let z := c.headA+Int.ofNat j
      q25.tapeA z=C.stampA (q9.tapeA z) (decide (j=0)) (decide (j+1=L))) ∧
    (∀ t≤clock+L+L,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro L clock O P R q9 q21 q25
  let T := unaryFramePaintTable P C
  let box (x : Configuration 21 a b) := unaryFramePaintOldCfg (unaryPainterOldCfg x)
  let init := box c
  let lifted := unaryPainterOldCfg q9
  have Lpos : 0<L := Nat.two_pow_pos s
  obtain ⟨_,before9,countSafe,state9,A9,B9,_,_,ruler,_,_⟩ :=
    actualUnaryCountLiteralSchedule V ab ba banks s c positive entry head ownsA ownsB scratchA scratchB
      countLease frameA frameB headerCount countLow countHigh
  have start9 : lifted.state=9 := by
    apply Fin.ext
    exact congrArg (fun q : Fin 21 => q.val) state9
  have countPrefix (t : Nat) (bound : t≤clock) : R t=box (run O c t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let x := run O c t
      have ne9 : x.state≠9 := before9 t (by omega)
      have base := ih (by omega)
      have numeric : (box x).state.val=x.state.val := rfl
      have upper := x.state.isLt
      have not21 : (box x).state≠21 := by
        intro he
        have q := congrArg (fun z : Fin 26 => z.val) he
        change (box x).state.val=21 at q
        omega
      have not24 : (box x).state≠24 := by
        intro he
        have q := congrArg (fun z : Fin 26 => z.val) he
        change (box x).state.val=24 at q
        omega
      have small : (box x).state.val<24 := by omega
      have small' : (unaryPainterOldMode x.state).val<21 := x.state.isLt
      have noHigh : unaryPainterOldMode x.state≠9 := by
        intro h
        exact ne9 (Fin.ext (congrArg (fun q : Fin 24 => q.val) h))
      have row : T (box x).state (x.tapeA x.headA) (x.tapeB x.headB)=
          let r := O x.state (x.tapeA x.headA) (x.tapeB x.headB)
          ⟨unaryFramePaintOldMode (unaryPainterOldMode r.state),r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
        have noPaint : ¬((box x).state=21 ∨ (box x).state=24) := fun h => h.elim not21 not24
        have cast24 : (⟨(box x).state.val,small⟩ : Fin 24)=unaryPainterOldMode x.state :=
          Fin.ext rfl
        have cast21 : (⟨(unaryPainterOldMode x.state).val,small'⟩ : Fin 21)=x.state :=
          Fin.ext rfl
        unfold T unaryFramePaintTable
        dsimp only
        rw [ite_eq_right noPaint,dite_eq_left small,cast24]
        unfold P unaryPainterContTable
        dsimp only
        rw [ite_eq_right noHigh,dite_eq_left small',cast21]
      change step T (R t)=box (step O x)
      rw [base]
      change step T (box x)=box (step O x)
      unfold step
      dsimp only
      erw [row]
      rfl
  have a9 : lifted.headA=c.headA := A9
  have b9 : lifted.headB=c.headB := B9
  have forwardChart (i : Nat) (hi : i<L) :
      V.highB (lifted.tapeB (unaryPainterOffset lifted.headB i))=decide (i+1=L) := by
    rw [b9]
    exact (ruler i hi).2
  have aOwn : ownsA lifted.headA := by
    rw [a9]
    have owned := (frameA 0 Lpos).1
    change ownsA (c.headA+0) at owned
    rw [Int.add_zero] at owned
    exact owned
  have bOwn (i : Nat) (hi : i<L) : ownsB (unaryPainterOffset lifted.headB i) := by
    rw [b9]
    exact (frameB i hi).1
  have high := unaryPainterHighPhase O V.highB false L lifted Lpos start9 forwardChart ownsA ownsB aOwn bOwn
  have shift {n b a : Nat} (table : Table n a b) (init : Configuration n a b) (m k : Nat) :
      run table init (m+k)=run table (run table init m) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change step table (run table init (m+k))=step table (run table (run table init m) k)
      rw [ih]
  have highPrefix (t : Nat) (bound : t≤L) :
      R (clock+t)=unaryFramePaintOldCfg (run P lifted t) := by
    induction t with
    | zero => exact countPrefix clock (Nat.le_refl _)
    | succ t ih =>
      let x := run P lifted t
      have early : t<L := by omega
      have phase : x.state=9 := by
        change (run (unaryPainterContTable O V.highB false) lifted t).state=9
        rw [(high t (Nat.le_of_lt early)).1,ite_eq_right (Nat.ne_of_lt early)]
      have prev := ih (Nat.le_of_lt early)
      have liftPhase : (unaryFramePaintOldCfg x).state=9 :=
        Fin.ext (congrArg (fun q : Fin 24 => q.val) phase)
      change step T (R (clock+t))=unaryFramePaintOldCfg (step P x)
      rw [prev]
      show step T (unaryFramePaintOldCfg x)=_
      have sameRow : T (unaryFramePaintOldCfg x).state (x.tapeA x.headA) (x.tapeB x.headB)=
          let r := P x.state (x.tapeA x.headA) (x.tapeB x.headB)
          ⟨unaryFramePaintOldMode r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
        rw [liftPhase,phase]
        rfl
      unfold step
      erw [sameRow]
      rfl
  have at21 : q21=⟨21,q9.tapeA,q9.tapeB,c.headA,c.headB+Int.ofNat (L-1)⟩ := by
    have hi := (high L (Nat.le_refl _)).1
    rw [ite_eq_left rfl,Nat.min_eq_right (by omega : L-1≤L)] at hi
    have up := (highPrefix L (Nat.le_refl _)).trans (congrArg unaryFramePaintOldCfg hi)
    change q21=⟨21,q9.tapeA,q9.tapeB,lifted.headA,lifted.headB+Int.ofNat (L-1)⟩ at up
    rw [a9,b9] at up
    exact up
  have backwards (j : Nat) (hj : j<L) :
      C.lowB (q21.tapeB (q21.headB-Int.ofNat j))=decide (j+1=L) := by
    rw [at21,same]
    change V.lowB (q9.tapeB (c.headB+Int.ofNat (L-1)-Int.ofNat j))=_
    have whereAt : c.headB+Int.ofNat (L-1)-Int.ofNat j=unaryCountAddress c.headB (L-1-j) := by
      change c.headB+((L-1 : Nat) : Int)-(j : Int)=c.headB+((L-1-j : Nat) : Int)
      rw [Int.natCast_sub (by omega : j≤L-1)]
      omega
    rw [whereAt,(ruler (L-1-j) (by omega)).1]
    by_cases h : j+1=L
    · have zero : L-1-j=0 := by omega
      simp [h,zero]
    · have nonzero : L-1-j≠0 := by omega
      simp [h,nonzero]
  have paid := unaryFramePaintActualReversePrefixPositions P C q21 L Lpos
    (congrArg Configuration.state at21) backwards
  have usePaint (t : Nat) : R (clock+L+t)=run T q21 t := shift T init (clock+L) t
  obtain ⟨paintBefore,paintState,paintA,paintB,paintHeld,painted,_,paintVisits⟩ := paid
  have none21 (t : Nat) (ht : t<clock+L) : (R t).state≠21 := by
    by_cases first : t≤clock
    · rw [countPrefix t first]
      intro h
      have q := congrArg (fun z : Fin 26 => z.val) h
      change (run O c t).state.val=21 at q
      have small := (run O c t).state.isLt
      omega
    · let k := t-clock
      have small : k<L := by dsimp [k]; omega
      have time : t=clock+k := by dsimp [k]; omega
      rw [time,highPrefix k (Nat.le_of_lt small)]
      have read := (high k (Nat.le_of_lt small)).1
      rw [read,ite_eq_right (Nat.ne_of_lt small)]
      change (9 : Fin 26)≠21
      decide
  refine ⟨countPrefix,none21,at21,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases first : t≤clock+L
    · by_cases pre : t≤clock
      · rw [countPrefix t pre]
        intro h
        have q := congrArg (fun z : Fin 26 => z.val) h
        change (run O c t).state.val=25 at q
        have small := (run O c t).state.isLt
        omega
      · let k := t-clock
        have small : k≤L := by dsimp [k]; omega
        have time : t=clock+k := by dsimp [k]; omega
        rw [time,highPrefix k small]
        intro h
        have q := congrArg (fun z : Fin 26 => z.val) h
        change (run P lifted k).state.val=25 at q
        have inside := (run P lifted k).state.isLt
        omega
    · let k := t-(clock+L)
      have small : k<L := by dsimp [k]; omega
      have time : t=clock+L+k := by dsimp [k]; omega
      rw [time,usePaint k]
      exact paintBefore k small
  · rw [show q25=run T q21 L from usePaint L]
    exact paintState
  · rw [show q25=run T q21 L from usePaint L,paintA,congrArg Configuration.headA at21]
  · have centerB : q21.headB=c.headB+Int.ofNat (L-1) := congrArg Configuration.headB at21
    rw [show q25=run T q21 L from usePaint L,paintB,centerB]
    exact Int.add_sub_cancel _ _
  · exact (congrArg Configuration.tapeB (usePaint L)).trans
      (paintHeld.trans (congrArg Configuration.tapeB at21))
  · intro j hj
    have h := painted j hj
    rw [show q25=run T q21 L from usePaint L]
    rw [congrArg Configuration.headA at21,congrArg Configuration.tapeA at21] at h
    exact h

  · intro t ht
    by_cases early : t≤clock
    · rw [countPrefix t early]
      obtain ⟨⟨i,hi,atA⟩,⟨j,hj,atB⟩,_,_⟩:=countSafe t early
      change ownsA (run O c t).headA ∧ ownsB (run O c t).headB
      have aEq : (run O c t).headA=unaryCountAddress c.headA i := atA
      have bEq : (run O c t).headB=unaryCountAddress c.headB j := atB
      rw [aEq,bEq]
      exact ⟨(frameA i hi).1,(frameB j hj).1⟩
    · by_cases middle : t≤clock+L
      · have date : t=clock+(t-clock) := by omega
        rw [date,highPrefix _ (by omega)]
        exact (high (t-clock) (by omega)).2
      · let j:=t-(clock+L)
        have jle : j≤L := by dsimp [j]; omega
        have date : t=clock+L+j := by dsimp [j]; omega
        rw [date,usePaint j]
        let k:=if j=L then L-1 else j
        have kl : k<L := by dsimp [k]; split <;> omega
        obtain ⟨ha,hb,_⟩:=paintVisits j jle
        have aEq : (run T q21 j).headA=q21.headA+Int.ofNat k := ha
        have bEq : (run T q21 j).headB=q21.headB-Int.ofNat k := hb
        rw [aEq,bEq,at21]
        change ownsA (c.headA+Int.ofNat k) ∧ ownsB (c.headB+Int.ofNat (L-1)-Int.ofNat k)
        have bAddr : c.headB+Int.ofNat (L-1)-Int.ofNat k=unaryCountAddress c.headB (L-1-k) := by
          change c.headB+((L-1 : Nat) : Int)-(k : Int)=c.headB+((L-1-k : Nat) : Int)
          rw [Int.natCast_sub (by omega : k≤L-1)]
          omega
        rw [bAddr]
        exact ⟨(frameA k kl).1,(frameB (L-1-k) (by omega)).1⟩

end TwoTapes.Physical.Preparation
