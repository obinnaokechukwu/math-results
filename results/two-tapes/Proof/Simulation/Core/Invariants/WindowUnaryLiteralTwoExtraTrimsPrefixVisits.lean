module
public import WindowUnaryLiteralTwoSaturatedTrims
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Every actual paid visit of the two saturated trims, including the
one producing singleton clear. This uses the same literal fourteen
rows and exact clock as the verified endpoint theorem. -/
theorem literalTwoExtraTrimsPrefixVisits {a b pa pb k : Nat}
    {U : UnaryCountCodec a b pa pb} (S : LiteralShortCopyFields (p:=k) U)
    (m : Nat) (c : Configuration 5 a b)
    (positive : 0<m) (entry : c.state=0)
    (extent : literalShortExtent S c.headB c.tapeB m)
    (ownsA ownsB writeShort : Int → Prop) (anchor : ownsA c.headA)
    (read : ∀ i<m,ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<m,writeShort (unaryCountAddress c.headB i)) :
    let R:=run (literalExtraTrimTable S) (literalExtraTrimLift 0 c)
    ∀ t≤extraTrimClock m,(R t).headA=c.headA ∧ ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro R t ht
  let T:=literalExtraTrimTable S
  have addrZero (B : Int) : unaryCountAddress B 0=B := by simp [unaryCountAddress]
  have add (i j : Nat) : R (i+j)=run T (R i) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (R (i+j))=step T (run T (R i) j)
      rw [ih]
  have onePrefix (phase : Fin 2) (seed : Configuration 5 a b) (e : seed.state=0)
      (ex : literalShortExtent S seed.headB seed.tapeB 1)
      (aa : ownsA seed.headA) (bb : ownsB seed.headB) (ww : writeShort seed.headB)
      (j : Nat) (hj : j≤1) :
      let z:=run T (literalExtraTrimLift phase seed) j
      z.headA=seed.headA ∧ ownsA z.headA ∧ ownsB z.headB := by
    intro z
    have split : j=0 ∨ j=1 := by omega
    rcases split with rfl|rfl
    · exact ⟨rfl,aa,bb⟩
    · obtain ⟨_,atA,_,_,aOwn,bOwn,_,_,_,_,_,_⟩ :=
        literalExtraSingletonToZero S phase seed e ex ownsA ownsB writeShort aa bb ww
      exact ⟨atA,aOwn,bOwn⟩
  by_cases one : m=1
  · subst m
    have bb : ownsB c.headB := by simpa only [addrZero] using read 0 (by decide)
    have ww : writeShort c.headB := by simpa only [addrZero] using write 0 (by decide)
    exact onePrefix 0 c entry extent anchor bb ww t ht
  · have room : 2≤m := by omega
    obtain ⟨_,visits,done,ex,_⟩ :=
      literalMeasuredShortTrim S m c room entry extent ownsA ownsB writeShort anchor read write
    by_cases early : t≤2*m
    · have same : R t=literalExtraTrimLift 0 (run (literalMeasuredShortTrimTable S) c t) :=
        literalExtraPositiveReplays S 0 m c room entry extent ownsA ownsB writeShort anchor read write t early
      rw [same]
      exact ⟨(visits t early).1,(visits t early).2.1,(visits t early).2.2.1⟩
    · let x:=run (literalMeasuredShortTrimTable S) c (2*m)
      have mode : x.state=3 := congrArg (fun y=>y.state) done
      have atA : x.headA=c.headA := congrArg (fun y=>y.headA) done
      have atB : x.headB=c.headB := congrArg (fun y=>y.headB) done
      let next : Configuration 5 a b:=⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
      have hop : R (2*m)=literalExtraTrimLift 1 next := by
        have replay:=literalExtraPositiveReplays S 0 m c room entry extent ownsA ownsB writeShort anchor read write (2*m) (Nat.le_refl _)
        rw [show R (2*m)=_ from replay]
        change literalExtraTrimLift 0 x=literalExtraTrimLift 1 next
        unfold literalExtraTrimLift
        rw [mode]
        rfl
      have nextA : next.headA=c.headA := atA
      have nextB : next.headB=c.headB := atB
      have aa : ownsA next.headA := by rw [nextA]; exact anchor
      have rr (i : Nat) (hi : i<m-1) : ownsB (unaryCountAddress next.headB i) := by
        rw [nextB]; exact read i (by omega)
      have ww (i : Nat) (hi : i<m-1) : writeShort (unaryCountAddress next.headB i) := by
        rw [nextB]; exact write i (by omega)
      have nx : literalShortExtent S next.headB next.tapeB (m-1) := by
        change literalShortExtent S x.headB x.tapeB (m-1)
        rw [show x=_ from done]
        exact ex
      have date : 2*m+(t-2*m)=t := by omega
      have stitch : R t=run T (literalExtraTrimLift 1 next) (t-2*m) := by
        calc
          R t=R (2*m+(t-2*m)) := congrArg R date.symm
          _=_ := by rw [add,hop]
      by_cases two : m=2
      · have clock : extraTrimClock m=2*m+1 := by simp [extraTrimClock,two]
        have remBound : t-2*m≤1 := by omega
        have bb : ownsB next.headB := by simpa only [addrZero] using rr 0 (by omega)
        have wb : writeShort next.headB := by simpa only [addrZero] using ww 0 (by omega)
        have single : literalShortExtent S next.headB next.tapeB 1 := by simpa [two] using nx
        have h:=onePrefix 1 next rfl single aa bb wb (t-2*m) remBound
        rw [stitch]
        exact ⟨h.1.trans nextA,h.2.1,h.2.2⟩
      · have room₂ : 2≤m-1 := by omega
        have clock : extraTrimClock m=2*m+2*(m-1) := by simp [extraTrimClock,show ¬m≤1 by omega,two]
        have remBound : t-2*m≤2*(m-1) := by omega
        have replay:=literalExtraPositiveReplays S 1 (m-1) next room₂ rfl nx ownsA ownsB writeShort aa rr ww (t-2*m) remBound
        obtain ⟨_,visits₂,_,_,_⟩ := literalMeasuredShortTrim S (m-1) next room₂ rfl nx ownsA ownsB writeShort aa rr ww
        rw [stitch,replay]
        have h:=visits₂ (t-2*m) remBound
        exact ⟨h.1.trans nextA,h.2.1,h.2.2.1⟩

end TwoTapes.Physical.Preparation
