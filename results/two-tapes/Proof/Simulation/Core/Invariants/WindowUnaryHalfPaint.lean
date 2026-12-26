module

public import WindowUnaryHalfCore
public import WindowUnaryLiteralHalfRows

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Every processed token has the actual new work bit, all
unprocessed tokens (and the entire exterior) retain their raw word.
No assumption of clean inactive scratch or of consecutive live tokens. -/
structure UnaryHalfPaint {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (s t : Nat) (c x : Configuration 9 a b) : Prop where
  state : x.state=(if t=s then unaryHalfRewindMode (literalHalfSaw (unaryHalfOldLive U c.tapeB c.headB) t)
    else unaryHalfScanMode (literalHalfOdd (unaryHalfOldLive U c.tapeB c.headB) t)
      (literalHalfSaw (unaryHalfOldLive U c.tapeB c.headB) t))
  headA : x.headA=c.headA
  headB : x.headB=unaryCountAddress c.headB (min t (s-1))
  tapeA : x.tapeA=c.tapeA
  painted : ∀ i : Nat, i<t →
    x.tapeB (unaryCountAddress c.headB i)=U.putCount
      (c.tapeB (unaryCountAddress c.headB i)) (unaryHalfKept (unaryHalfOldLive U c.tapeB c.headB) i)
  keptB : ∀ z : Int, U.keepB (x.tapeB z)=U.keepB (c.tapeB z)
  exterior : ∀ z : Int, (∀ i : Nat, i<t → z≠unaryCountAddress c.headB i) →
    x.tapeB z=c.tapeB z

theorem actualUnaryHalfPaint {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (s : Nat) (c : Configuration 9 a b) (positive : 0<s)
    (entry : c.state=0)
    (head : unaryCountHeader U c.tapeB c.headB s)
    (ownsA ownsB scratchB : Int → Prop)
    (anchor : ownsA c.headA)
    (read : ∀ i : Nat, i<s → ownsB (unaryCountAddress c.headB i))
    (_write : ∀ i : Nat, i<s → scratchB (unaryCountAddress c.headB i)) :
    ∀ t : Nat, t≤s →
      let x := run (unaryHalfTable U) c t
      UnaryHalfPaint U s t c x ∧ ownsA x.headA ∧ ownsB x.headB := by
  intro t cap
  let T := unaryHalfTable U
  let r := run T c
  let B := c.headB
  let live := unaryHalfOldLive U c.tapeB B
  have startOffset : unaryCountAddress B 0=B := by
    change B+Int.ofNat 0=B
    rw [show Int.ofNat 0=0 from rfl,Int.add_zero]
  have offsetNext (j : Nat) : unaryCountAddress B (j+1)=unaryCountAddress B j+1 := by
    unfold unaryCountAddress
    rw [show Int.ofNat (j+1)=Int.ofNat j+1 from Int.natCast_add j 1]
    exact (Int.add_assoc _ _ _).symm
  have offsetInj (i j : Nat) (eq : unaryCountAddress B i=unaryCountAddress B j) : i=j :=
    Int.ofNat_inj.mp (Int.add_left_cancel eq)
  have noAWrite (w : Int → Fin a) (p : Int) : overwrite w p (w p)=w := by
    funext z
    by_cases same : z=p
    · subst z; simp [overwrite]
    · simp [overwrite,same]
  induction t with
  | zero =>
    have base : r 0=c := rfl
    have liveMode : c.state=(if (0:Nat)=s then unaryHalfRewindMode (literalHalfSaw live 0)
        else unaryHalfScanMode (literalHalfOdd live 0) (literalHalfSaw live 0)) := by
      rw [ite_eq_right (show (0:Nat)≠s by omega)]
      exact entry
    have atB : c.headB=unaryCountAddress B (min 0 (s-1)) := by
      rw [Nat.zero_min,startOffset]
    have frame : UnaryHalfPaint U s 0 c c :=
      ⟨liveMode,rfl,atB,rfl,fun i hi => (Nat.not_lt_zero i hi).elim,fun _ => rfl,fun _ _ => rfl⟩
    change UnaryHalfPaint U s 0 c (r 0) ∧ ownsA (r 0).headA ∧ ownsB (r 0).headB
    rw [base]
    refine ⟨frame,anchor,?_⟩
    have owner := read 0 positive
    rwa [startOffset] at owner
  | succ j ih =>
    have inside : j<s := by omega
    have fits : j≤s-1 := by omega
    let x := r j
    have prior : UnaryHalfPaint U s j c x := (ih (by omega)).1
    have xMode : x.state=unaryHalfScanMode (literalHalfOdd live j) (literalHalfSaw live j) := by
      have prev := prior.state
      rw [ite_eq_right (Nat.ne_of_lt inside)] at prev
      exact prev
    let p := unaryCountAddress B j
    have xPos : x.headB=p := by
      have prev := prior.headB
      rw [Nat.min_eq_left fits] at prev
      exact prev
    let u := x.tapeA x.headA
    let v := x.tapeB x.headB
    have clean : v=c.tapeB p := by
      change x.tapeB x.headB=_
      rw [xPos]
      exact prior.exterior p (fun i hi same => by have eq := offsetInj j i same; omega)
    have token : U.token (U.keepB v)=true := by rw [clean]; exact (head j inside).1
    have endBit : U.last (U.keepB v)=decide (j+1=s) := by rw [clean]; exact (head j inside).2.2
    have current : U.consumed v=live j := by rw [clean]; rfl
    let mark := U.putCount v (unaryHalfKept live j)
    let mode := if j+1=s then unaryHalfRewindMode (literalHalfSaw live (j+1))
      else unaryHalfScanMode (literalHalfOdd live (j+1)) (literalHalfSaw live (j+1))
    let move := if j+1=s then Motion.stay else Motion.right
    have row : T x.state u v=⟨mode,u,mark,.stay,move⟩ := by
      change unaryHalfTable U x.state u v=_
      rw [xMode,literalHalfScanRow U _ _ u v token]
      rw [current,endBit]
      by_cases last : j+1=s
      · have yes : decide (j+1=s)=true := by simp [last]
        have keep : (live j && literalHalfOdd live j)=unaryHalfKept live j := rfl
        have saw := literalHalfSawNext live j
        rw [keep] at saw
        simp only [yes,ite_true,ite_eq_left last,mode,move,mark,keep,← saw]
      · have no : decide (j+1=s)=false := by simp [last]
        have fail : ¬((false : Bool)=true) := by decide
        have keep : (live j && literalHalfOdd live j)=unaryHalfKept live j := rfl
        have saw := literalHalfSawNext live j
        rw [keep] at saw
        have odd := literalHalfOddNext live j
        simp only [no,ite_eq_right fail,ite_eq_right last,mode,move,mark,keep,← saw,← odd]
    have land : x.headB+move.delta=unaryCountAddress B (min (j+1) (s-1)) := by
      rw [xPos]
      by_cases done : j+1=s
      · have stop : min (j+1) (s-1)=j := by omega
        rw [show move=Motion.stay from ite_eq_left done,show Motion.stay.delta=0 from rfl,Int.add_zero,stop]
      · have stepPos : min (j+1) (s-1)=j+1 := Nat.min_eq_left (by omega)
        rw [show move=Motion.right from ite_eq_right done,show Motion.right.delta=1 from rfl,
          stepPos,offsetNext]
    let nextB := overwrite x.tapeB p mark
    have next : r (j+1)=
        ⟨mode,c.tapeA,nextB,c.headA,unaryCountAddress B (min (j+1) (s-1))⟩ := by
      change step T x=_
      unfold step
      dsimp only
      change (let rowNow := T x.state u v
        (⟨rowNow.state,overwrite x.tapeA x.headA rowNow.writeA,overwrite x.tapeB x.headB rowNow.writeB,
          x.headA+rowNow.moveA.delta,x.headB+rowNow.moveB.delta⟩ : Configuration 9 a b))=_
      dsimp only
      rw [row]
      change (⟨mode,overwrite x.tapeA x.headA (x.tapeA x.headA),overwrite x.tapeB x.headB mark,
        x.headA+Motion.stay.delta,x.headB+move.delta⟩ : Configuration 9 a b)=_
      rw [land,xPos,noAWrite,show Motion.stay.delta=0 from rfl,Int.add_zero,prior.headA,prior.tapeA]
    have whereWrite : nextB p=mark := by simp [nextB,overwrite]
    have beyond (z : Int) (outside : z≠p) : nextB z=x.tapeB z := by simp [nextB,overwrite,outside]
    change UnaryHalfPaint U s (j+1) c (r (j+1)) ∧ ownsA (r (j+1)).headA ∧ ownsB (r (j+1)).headB
    rw [next]
    refine ⟨⟨rfl,rfl,rfl,rfl,?_,?_,?_⟩,anchor,read _ (by omega)⟩
    · intro i hi
      by_cases same : i=j
      · subst i
        change nextB p=_
        rw [whereWrite]
        exact congrArg (fun y => U.putCount y (unaryHalfKept live j)) clean
      · have off : unaryCountAddress B i≠p := fun e => same (offsetInj i j e)
        change nextB (unaryCountAddress B i)=_
        rw [beyond _ off]
        exact prior.painted i (by omega)
    · intro z
      by_cases atCell : z=p
      · subst z
        change U.keepB (nextB p)=_
        rw [whereWrite]
        exact (U.countKeep _ _).trans (congrArg U.keepB clean)
      · change U.keepB (nextB z)=_
        rw [beyond _ atCell]
        exact prior.keptB z
    · intro z outside
      exact (beyond z (outside j (by omega))).trans (prior.exterior z (fun i hi => outside i (by omega)))

end TwoTapes.Physical.Preparation
