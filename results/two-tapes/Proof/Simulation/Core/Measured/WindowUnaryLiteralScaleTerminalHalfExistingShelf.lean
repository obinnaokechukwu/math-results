module
public import WindowUnaryLiteralScaleRanksExistingShelf
public import WindowTexShortScaleArithmetic

public section
namespace TwoTapes.Physical.Preparation

/-- The final singleton probe is a measured physical half, not a
read of an abstract unary length. It reaches the actual FIN52 bank's
done mode. The outer two saturating trims are not included here. -/
theorem literalScaleTerminalHalfOnExistingShelf {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := k) U)
    (held : ∀ (w : Fin b) (v : Bool), S.live (U.putCount w v)=S.live w ∧
      S.first (U.putCount w v)=S.first w ∧ S.last (U.putCount w v)=S.last w) (s : Nat) (c : Configuration 9 a b)
    (positive : 0<s) (entry : c.state=0)
    (header : unaryCountHeader U c.tapeB c.headB s)
    (extent : literalShortExtent S c.headB c.tapeB s)
    (initialLive : unaryLiveCount (unaryHalfOldLive U
      c.tapeB c.headB) s=s)
    (ownsA ownsB scratchB : Int → Prop) (anchor : ownsA c.headA)
    (read : ∀ i<s, ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<s, scratchB (unaryCountAddress c.headB i)) :
    let h := unaryHalvingDepth s
    let T := literalScaleCycleTable S
    let R := run T (literalScaleHalfLift 0 c)
    let clock := literalScaleClock s h + 2*s
    let x := R clock
    x.state=50 ∧ x.headA=c.headA ∧ x.headB=c.headB ∧ x.tapeA=c.tapeA ∧
    unaryCountHeader U x.tapeB c.headB s ∧ literalShortExtent S c.headB x.tapeB (s-h/5) ∧
    unaryLiveCount (unaryHalfOldLive U x.tapeB c.headB) s=0 ∧
    texShortExponent s=(s-h/5)-2 ∧ clock≤24*2^s := by
  intro h T R clock x
  obtain ⟨lo,hi⟩ := unaryHalvingDepthDyadic s positive
  have narrow : s/2^h=1 := by
    change 2^h≤s at lo
    change s<2^(h+1) at hi
    rw [Nat.pow_succ] at hi
    have pos := Nat.two_pow_pos h
    have one : 1≤s/2^h := (Nat.le_div_iff_mul_le pos).2 (by omega)
    have two : s/2^h<2 := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
    omega
  obtain ⟨mode,rankA,rankB,A,H,E,N⟩ :=
    literalScaleSuccessfulRanksOnExistingShelf S held s c positive entry header extent initialLive
      ownsA ownsB scratchB anchor read write h lo
  let atLast := R (literalScaleClock s h)
  let seed : Configuration 9 a b :=
    ⟨0,atLast.tapeA,atLast.tapeB,atLast.headA,atLast.headB⟩
  let bank := Fin.ofNat 5 h
  have ready : atLast=literalScaleHalfLift bank seed := by
    have state : atLast.state=literalScaleHalfMode bank 0 := mode
    exact congrArg (fun q : Fin 52 => (⟨q,atLast.tapeA,atLast.tapeB,atLast.headA,atLast.headB⟩ :
      Configuration 52 a b)) state
  have atA : seed.headA=c.headA := rankA
  have atB : seed.headB=c.headB := rankB
  have own : ownsA seed.headA := by rw [atA]; exact anchor
  have rr (i : Nat) (p : i<s) : ownsB (unaryCountAddress seed.headB i) := by
    rw [atB]; exact read i p
  have ww (i : Nat) (p : i<s) : scratchB (unaryCountAddress seed.headB i) := by
    rw [atB]; exact write i p
  have sh : unaryCountHeader U seed.tapeB seed.headB s := by rw [atB]; exact H
  have ex : literalShortExtent S seed.headB seed.tapeB (s-h/5) := by rw [atB]; exact E
  have live : unaryLiveCount (unaryHalfOldLive U seed.tapeB seed.headB) s=1 := by
    rw [atB]
    exact N.trans narrow
  have append (j : Nat) : R (literalScaleClock s h+j)=run T atLast j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (R (literalScaleClock s h+j))=step T (run T atLast j)
      rw [ih]
  have finish : x=run T (literalScaleHalfLift bank seed) (2*s) := by
    change R (literalScaleClock s h+2*s)=_
    rw [append,ready]
  obtain ⟨m₁,a₁,b₁,A₁,H₁,E₁,N₁⟩ :=
    literalScaleHalfEndOnExistingShelf S held bank s (s-h/5) seed positive (Nat.sub_le _ _) rfl sh ex
      ownsA ownsB scratchB own rr ww
  have terminal : x.state=50 := by
    rw [finish]
    exact m₁.trans (by rw [live]; rfl)
  have pureClock := literalScaleClockBudget s h
  have bound := unaryHalvingDepthClock s positive
  have enlarge : h+h/5+1≤2*(h+1) := by omega
  have costs : 2*s*(h+h/5+1)≤2*(2*s*(h+1)) := by
    have p := Nat.mul_le_mul_left (2*s) enlarge
    rw [show 2*s*(2*(h+1))=2*(2*s*(h+1)) by ac_rfl] at p
    exact p
  have elapsed : clock≤24*2^s := by
    have exactClock : 2*s*(h+h/5+1)=2*s*(h+h/5)+2*s := by
      rw [Nat.mul_add,Nat.mul_one]
    change 2*s*(h+1)≤12*2^s at bound
    change literalScaleClock s h + 2*s≤24*2^s
    omega
  refine ⟨terminal,?_,?_,?_,?_,?_,?_,tex_short_exponent_eq_remaining_minus_two s positive,elapsed⟩
  · rw [finish]; exact a₁.trans atA
  · rw [finish]; exact b₁.trans atB
  · rw [finish]; exact A₁.trans A
  · rw [finish,← atB]; exact H₁
  · rw [finish,← atB]; exact E₁
  · rw [finish,← atB]; exact N₁.trans (by rw [live])

end TwoTapes.Physical.Preparation
