module

public import WindowUnaryRulerStream

public section

namespace TwoTapes.Physical.Preparation

/-- The two physical streams occupy disjoint adjacent B intervals;
the source of every retagged B symbol is the real original raw B at
that cell. Every new interior endpoint bit was erased. -/
theorem rulerDoubleStreamImage {a b p : Nat} (D : RulerDoubleCodec a b p)
    (h : Nat) (c first again output : Configuration 6 a b) (positive : 0<h)
    (one : RulerStreamFrame D false h h c first)
    (two : RulerStreamFrame D true h h again output)
    (adjacent : again.headB=c.headB+Int.ofNat h)
    (held : again.tapeB=first.tapeB) :
    rulerDoubleImage D h c output := by
  have add (j : Nat) : again.headB+Int.ofNat j=c.headB+Int.ofNat (h+j) := by
    rw [adjacent,Int.add_assoc]
    exact congrArg (fun k : Int => c.headB+k) (Int.natCast_add h j).symm
  have mismatch (i j : Nat) (neq : i≠j) :
      c.headB+Int.ofNat i≠c.headB+Int.ofNat j := fun eq =>
    neq (Int.ofNat_inj.mp (Int.add_left_cancel eq))
  unfold rulerDoubleImage
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases early : i<h
    · have untouched (j : Nat) (_ : j<h) : c.headB+Int.ofNat i≠again.headB+Int.ofNat j := by
        rw [add]
        exact mismatch i (h+j) (by omega)
      rw [two.exterior _ untouched,held,one.written i early]
      have notEnd : i+1≠2*h := by omega
      simp [rulerStreamLow,rulerStreamHigh,notEnd]
    · let j := i-h
      have ij : h+j=i := by dsimp only [j]; omega
      have jBound : j<h := by omega
      have coord : again.headB+Int.ofNat j=c.headB+Int.ofNat i := (add j).trans
        (congrArg (fun t : Nat => c.headB+Int.ofNat t) ij)
      have prev : first.tapeB (c.headB+Int.ofNat i)=c.tapeB (c.headB+Int.ofNat i) := by
        apply one.exterior
        intro z hz
        exact mismatch i z (by omega)
      have copied := two.written j jBound
      rw [coord,held,prev] at copied
      rw [copied]
      have left : i≠0 := by omega
      have last : decide (j+1=h)=decide (i+1=2*h) := by
        by_cases endAt : j+1=h
        · have atI : i+1=2*h := by omega
          simp [endAt,atI]
        · have atI : i+1≠2*h := by omega
          simp [endAt,atI]
      simp [rulerStreamLow,rulerStreamHigh,left,last]
  · intro z off
    have awaySecond (j : Nat) (hj : j<h) : z≠again.headB+Int.ofNat j := by
      rw [add]
      exact off (h+j) (by omega)
    rw [two.exterior z awaySecond,held]
    exact one.exterior z (fun j hj => off j (by omega))

end TwoTapes.Physical.Preparation
