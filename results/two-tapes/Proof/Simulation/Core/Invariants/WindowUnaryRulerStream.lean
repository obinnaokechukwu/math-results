module

public import WindowUnaryRulerDoubleCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

def rulerStreamEntry (second : Bool) : Fin 6 := if second then 3 else 0
def rulerStreamExit (second : Bool) : Fin 6 := if second then 4 else 1

def rulerStreamLow (second : Bool) (i : Nat) : Bool := !second && decide (i=0)
def rulerStreamHigh (second : Bool) (h i : Nat) : Bool := second && decide (i+1=h)

structure RulerStreamFrame {a b p : Nat} (D : RulerDoubleCodec a b p)
    (second : Bool) (h t : Nat) (c x : Configuration 6 a b) : Prop where
  mode : x.state=(if t=h then rulerStreamExit second else rulerStreamEntry second)
  atA : x.headA=c.headA+Int.ofNat (min t (h-1))
  atB : x.headB=c.headB+Int.ofNat (min t (h-1))
  keepA : x.tapeA=c.tapeA
  written : ∀ i : Nat, i<t → x.tapeB (c.headB+Int.ofNat i)=
    D.putB (c.tapeB (c.headB+Int.ofNat i)) (rulerStreamLow second i) (rulerStreamHigh second h i)
  kept : ∀ z : Int, D.keptB (x.tapeB z)=D.keptB (c.tapeB z)
  exterior : ∀ z : Int, (∀ i : Nat, i<t → z≠c.headB+Int.ofNat i) → x.tapeB z=c.tapeB z

/-- A real forward stream, valid for the first or second pass.
Only the authored A ruler determines the stop. The destination B
does not need any trusted tags and old bits are actively erased. -/
theorem rulerDoubleStream {a b p : Nat} (D : RulerDoubleCodec a b p)
    (second : Bool) (h : Nat) (c : Configuration 6 a b)
    (positive : 0<h) (entry : c.state=rulerStreamEntry second)
    (source : rulerSourceCertified D h c) :
    ∀ t : Nat, t≤h →
      RulerStreamFrame D second h t c (run (rulerDoubleTable D) c t) := by
  intro t cap
  let T : Table 6 a b := rulerDoubleTable D
  let r := run T c
  have castNext (j : Nat) : Int.ofNat (j+1)=Int.ofNat j+1 := Int.natCast_add j 1
  have offInject (base : Int) (i j : Nat) (eq : base+Int.ofNat i=base+Int.ofNat j) : i=j :=
    Int.ofNat_inj.mp (Int.add_left_cancel eq)
  induction t with
  | zero =>
    have base : r 0=c := rfl
    change RulerStreamFrame D second h 0 c (r 0)
    rw [base]
    have notDone : (0 : Nat)≠h := Nat.ne_of_lt positive
    have mode : c.state=(if (0 : Nat)=h then rulerStreamExit second else rulerStreamEntry second) := by
      rw [ite_eq_right notDone]
      exact entry
    have pA : c.headA=c.headA+Int.ofNat (min 0 (h-1)) := by
      rw [Nat.zero_min,show Int.ofNat 0=0 from rfl,Int.add_zero]
    have pB : c.headB=c.headB+Int.ofNat (min 0 (h-1)) := by
      rw [Nat.zero_min,show Int.ofNat 0=0 from rfl,Int.add_zero]
    exact ⟨mode,pA,pB,rfl,fun i hi => (Nat.not_lt_zero i hi).elim,fun _ => rfl,fun _ _ => rfl⟩
  | succ j ih =>
    have inside : j<h := by omega
    have lo : j≤h-1 := by omega
    let x := r j
    have prior : RulerStreamFrame D second h j c x := ih (Nat.le_of_lt inside)
    let A := c.headA+Int.ofNat j
    let B := c.headB+Int.ofNat j
    have pA : x.headA=A := by
      have old := prior.atA
      rw [Nat.min_eq_left lo] at old
      exact old
    have pB : x.headB=B := by
      have old := prior.atB
      rw [Nat.min_eq_left lo] at old
      exact old
    have live : x.state=rulerStreamEntry second := by
      have old := prior.mode
      rw [ite_eq_right (Nat.ne_of_lt inside)] at old
      exact old
    let u := x.tapeA x.headA
    let v := x.tapeB x.headB
    have first : D.lowA u=decide (j=0) := by
      change D.lowA (x.tapeA x.headA)=_
      rw [pA,prior.keepA]
      exact source.1 j inside
    have lastBit : D.highA u=decide (j+1=h) := by
      change D.highA (x.tapeA x.headA)=_
      rw [pA,prior.keepA]
      exact source.2 j inside
    have clean : v=c.tapeB B := by
      change x.tapeB x.headB=_
      rw [pB]
      exact prior.exterior B (fun i hi different => by
        have same := offInject c.headB j i different
        omega)
    let ink := D.putB v (rulerStreamLow second j) (rulerStreamHigh second h j)
    let move := if j+1=h then Motion.stay else Motion.right
    have row : T x.state u v=
        ⟨(if j+1=h then rulerStreamExit second else rulerStreamEntry second),u,ink,move,move⟩ := by
      have inkOne (raw : Fin b) : D.putB raw (rulerStreamLow false j) (rulerStreamHigh false h j)=
          D.putB raw (decide (j=0)) false := by simp [rulerStreamLow,rulerStreamHigh]
      have inkTwo (raw : Fin b) : D.putB raw (rulerStreamLow true j) (rulerStreamHigh true h j)=
          D.putB raw false (decide (j+1=h)) := by simp [rulerStreamLow,rulerStreamHigh]
      have lastYes : j+1=h → D.highA u=true := fun he => lastBit.trans (by simp [he])
      have lastNo : j+1≠h → D.highA u≠true := by
        intro no eq
        have distinct : decide (j+1=h)=false := by simp [no]
        have impossible := eq.symm.trans (lastBit.trans distinct)
        cases impossible
      cases second with
      | false =>
        have q : x.state=0 := live
        change rulerDoubleTable D x.state u v=_
        unfold rulerDoubleTable
        rw [q]
        change (if D.highA u=true then _ else _)=_
        by_cases last : j+1=h
        · simp only [ite_eq_left (lastYes last),ite_eq_left last,ink,inkOne,first,move,
            rulerStreamEntry,rulerStreamExit]; rfl
        · simp only [ite_eq_right (lastNo last),ite_eq_right last,ink,inkOne,first,move,
            rulerStreamEntry,rulerStreamExit]; rfl
      | true =>
        have q : x.state=3 := live
        change rulerDoubleTable D x.state u v=_
        unfold rulerDoubleTable
        rw [q]
        change (if D.highA u=true then _ else _)=_
        by_cases last : j+1=h
        · have observed : decide (j+1=h)=true := by simp [last]
          simp only [ite_eq_left last,ink,inkTwo,lastBit,observed,
            ite_true,move,rulerStreamEntry,rulerStreamExit]
        · have observed : decide (j+1=h)=false := by simp [last]
          have no : ¬((false : Bool)=true) := by decide
          simp only [ite_eq_right last,ink,inkTwo,lastBit,observed,
            ite_eq_right no,ite_true,move,rulerStreamEntry,rulerStreamExit]
    let B' := overwrite x.tapeB B ink
    have copyA : overwrite x.tapeA x.headA u=x.tapeA := by
      funext z
      by_cases here : z=x.headA
      · subst z; simp [overwrite,u]
      · simp [overwrite,here]
    have landed (base : Int) : base+Int.ofNat j+move.delta=base+Int.ofNat (min (j+1) (h-1)) := by
      by_cases last : j+1=h
      · have m : h-1=j := by omega
        have dir : move=Motion.stay := ite_eq_left last
        rw [dir,show Motion.stay.delta=0 from rfl,Int.add_zero,m,
          Nat.min_eq_right (show j≤j+1 by omega)]
      · have dir : move=Motion.right := ite_eq_right last
        rw [dir,Nat.min_eq_left (show j+1≤h-1 by omega),castNext]
        change base+Int.ofNat j+1=base+(Int.ofNat j+1)
        omega
    have next : r (j+1)=
        ⟨(if j+1=h then rulerStreamExit second else rulerStreamEntry second),x.tapeA,B',
          c.headA+Int.ofNat (min (j+1) (h-1)),c.headB+Int.ofNat (min (j+1) (h-1))⟩ := by
      change step T x=_
      unfold step
      dsimp only
      change (let rowNow := T x.state u v
        (⟨rowNow.state,overwrite x.tapeA x.headA rowNow.writeA,overwrite x.tapeB x.headB rowNow.writeB,
          x.headA+rowNow.moveA.delta,x.headB+rowNow.moveB.delta⟩ : Configuration 6 a b))=_
      dsimp only
      rw [row]
      change (⟨(if j+1=h then rulerStreamExit second else rulerStreamEntry second),
        overwrite x.tapeA x.headA u,overwrite x.tapeB x.headB ink,x.headA+move.delta,x.headB+move.delta⟩ :
          Configuration 6 a b)=_
      rw [copyA,pA,pB,landed,landed]
    have exactCell : B' B=ink := by simp [B',overwrite]
    have untouched (z : Int) (off : z≠B) : B' z=x.tapeB z := by simp [B',overwrite,off]
    change RulerStreamFrame D second h (j+1) c (r (j+1))
    rw [next]
    refine ⟨rfl,rfl,rfl,prior.keepA,?_,?_,?_⟩
    · intro i hi
      by_cases this : i=j
      · subst i
        change B' B=_
        rw [exactCell]
        exact congrArg (fun v => D.putB v (rulerStreamLow second j) (rulerStreamHigh second h j)) clean
      · have off : c.headB+Int.ofNat i≠B := fun eq => this (offInject c.headB i j eq)
        change B' (c.headB+Int.ofNat i)=_
        rw [untouched _ off]
        exact prior.written i (by omega)
    · intro z
      by_cases atCell : z=B
      · subst z
        change D.keptB (B' B)=_
        rw [exactCell]
        exact (D.outKept _ _ _).trans (congrArg D.keptB clean)
      · change D.keptB (B' z)=_
        rw [untouched _ atCell]
        exact prior.kept z
    · intro z off
      exact (untouched z (off j (by omega))).trans
        (prior.exterior z (fun i hi => off i (by omega)))

end TwoTapes.Physical.Preparation
