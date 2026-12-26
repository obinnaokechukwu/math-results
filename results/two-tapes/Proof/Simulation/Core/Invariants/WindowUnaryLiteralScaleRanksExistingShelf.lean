module
public import WindowUnaryLiteralScaleSuccessfulRanks
import all WindowUnaryLiteralScaleSuccessfulRanks
public import WindowUnaryLiteralScaleHalfEndExistingShelf

public section
namespace TwoTapes.Physical.Preparation

theorem literalScaleSuccessfulRanksOnExistingShelf {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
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
    let R := run (literalScaleCycleTable S) (literalScaleHalfLift 0 c)
    ∀ h : Nat, 2^h≤s →
      let x := R (literalScaleClock s h)
      x.state=literalScaleHalfMode (Fin.ofNat 5 h) 0 ∧ x.headA=c.headA ∧ x.headB=c.headB ∧
      x.tapeA=c.tapeA ∧ unaryCountHeader U x.tapeB c.headB s ∧
      literalShortExtent S c.headB x.tapeB (s-h/5) ∧
      unaryLiveCount (unaryHalfOldLive U x.tapeB c.headB) s=s/2^h := by
  intro R h bound
  let T := literalScaleCycleTable S
  have add (i j : Nat) : R (i+j)=run T (R i) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (R (i+j))=step T (run T (R i) j)
      rw [ih]
  have lin (g : Nat) : g+1≤2^g := by
    induction g with
    | zero => decide
    | succ g ih =>
      rw [Nat.pow_succ]
      omega
  have clockZero : literalScaleClock s 0 = 0 := rfl
  have clockNext (j : Nat) : literalScaleClock s (j+1) =
      literalScaleClock s j + 2*s + (if j%5=4 then 2*(s-j/5) else 0) := rfl
  induction h with
  | zero =>
    rw [clockZero]
    have q : (literalScaleHalfLift (0:Fin 5) c).state=literalScaleHalfMode (Fin.ofNat 5 0) 0 := by
      change literalScaleAfterHalf 0 c.state=_
      rw [entry]
      rfl
    refine ⟨q,rfl,rfl,rfl,header,extent,?_⟩
    change unaryLiveCount (unaryHalfOldLive U c.tapeB c.headB) s=s/2^0
    simpa only [Nat.pow_zero,Nat.div_one] using initialLive
  | succ h ih =>
    have pow : 2^(h+1)=2^h*2 := Nat.pow_succ _ _
    have positivePower : 0<(2:Nat)^h := Nat.two_pow_pos h
    have priorBound : 2^h≤s := by rw [pow] at bound; omega
    obtain ⟨q,a0,b0,rawA,oldHeader,oldExtent,oldCount⟩ := ih priorBound
    let pos := literalScaleClock s h
    let x := R pos
    let bank := Fin.ofNat 5 h
    let m := s-h/5
    let c₀ : Configuration 9 a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
    have same : x=literalScaleHalfLift bank c₀ := by
      have mode : x.state=literalScaleHalfMode bank 0 := q
      exact congrArg (fun u : Fin 52 => (⟨u,x.tapeA,x.tapeB,x.headA,x.headB⟩ :
        Configuration 52 a b)) mode
    have cA : c₀.headA=c.headA := a0
    have cB : c₀.headB=c.headB := b0
    have cH : unaryCountHeader U c₀.tapeB c₀.headB s := by rw [cB]; exact oldHeader
    have cE : literalShortExtent S c₀.headB c₀.tapeB m := by rw [cB]; exact oldExtent
    have cOwn : ownsA c₀.headA := by rw [cA]; exact anchor
    have cRead (i : Nat) (hi : i<s) : ownsB (unaryCountAddress c₀.headB i) := by
      rw [cB]; exact read i hi
    have cWrite (i : Nat) (hi : i<s) : scratchB (unaryCountAddress c₀.headB i) := by
      rw [cB]; exact write i hi
    have enough : 2≤s/2^h := (Nat.le_div_iff_mul_le positivePower).2 (by
      simpa only [pow,Nat.mul_comm] using bound)
    have count₀ : unaryLiveCount (unaryHalfOldLive U c₀.tapeB c₀.headB) s=s/2^h := by
      rw [cB]; exact oldCount
    let y := R (pos+2*s)
    have handoff : y=run T (literalScaleHalfLift bank c₀) (2*s) := by
      change R (pos+2*s)=_
      rw [add]
      exact congrArg (fun z => run T z (2*s)) same
    obtain ⟨q₁,a₁,b₁,A₁,H₁,E₁,N₁⟩ :=
      literalScaleHalfEndOnExistingShelf S held bank s m c₀ positive (Nat.sub_le _ _) rfl cH cE
        ownsA ownsB scratchB cOwn cRead cWrite
    have outMode : y.state=literalScaleAfterHalf bank 7 := by
      have actualMode : (run T (literalScaleHalfLift bank c₀) (2*s)).state=_ := q₁
      rw [handoff,actualMode,count₀]
      simp [enough,unaryHalfDoneMode]
    have outA : y.headA=c.headA := by
      rw [handoff]
      exact a₁.trans cA
    have outB : y.headB=c.headB := by
      rw [handoff]
      exact b₁.trans cB
    have outTapeA : y.tapeA=c.tapeA := by
      rw [handoff]
      exact A₁.trans rawA
    have outHeader : unaryCountHeader U y.tapeB c.headB s := by
      rw [handoff,← cB]
      exact H₁
    have outExtent : literalShortExtent S c.headB y.tapeB m := by
      rw [handoff,← cB]
      exact E₁
    have outCount : unaryLiveCount (unaryHalfOldLive U y.tapeB c.headB) s=s/2^(h+1) := by
      rw [handoff,← cB]
      exact N₁.trans (by rw [count₀,Nat.div_div_eq_div_mul,pow])
    have bval : bank.val=h%5 := rfl
    by_cases fifth : h%5=4
    · have atFour : bank=4 := Fin.ext (bval.trans fifth)
      have hour : literalScaleClock s (h+1)=pos+2*s+2*m := by
        rw [clockNext,ite_eq_left fifth]
      have yMode : y.state=literalScaleTrimMode 0 := by
        rw [outMode,atFour]
        rfl
      let trim : Configuration 5 a b := ⟨0,y.tapeA,y.tapeB,y.headA,y.headB⟩
      have stitch : y=literalScaleTrimLift trim := by
        exact congrArg (fun u : Fin 52 => (⟨u,y.tapeA,y.tapeB,y.headA,y.headB⟩ :
          Configuration 52 a b)) yMode
      have trimA : trim.headA=c.headA := outA
      have trimB : trim.headB=c.headB := outB
      have trimHeader : unaryCountHeader U trim.tapeB trim.headB s := by rw [trimB]; exact outHeader
      have trimExtent : literalShortExtent S trim.headB trim.tapeB m := by rw [trimB]; exact outExtent
      have leaseA : ownsA trim.headA := by rw [trimA]; exact anchor
      have leaseR (i : Nat) (hi : i<m) : ownsB (unaryCountAddress trim.headB i) := by
        rw [trimB]; exact read i (lt_of_lt_of_le hi (Nat.sub_le _ _))
      have leaseW (i : Nat) (hi : i<m) : scratchB (unaryCountAddress trim.headB i) := by
        rw [trimB]; exact write i (lt_of_lt_of_le hi (Nat.sub_le _ _))
      have room : 2≤m := by
        have hFit := lin (h+1)
        dsimp [m]
        omega
      obtain ⟨hit,a,b,A,H,E,N⟩ :=
        literalScaleTrimEnd S s m trim room rfl trimHeader trimExtent ownsA ownsB scratchB leaseA leaseR leaseW
      have trimCount : unaryLiveCount (unaryHalfOldLive U trim.tapeB trim.headB) s=s/2^(h+1) := by
        rw [trimB]
        exact outCount
      have rank0 : Fin.ofNat 5 (h+1)=0 := Fin.ext (by change (h+1)%5=0; omega)
      have shorten : s-(h+1)/5=m-1 := by dsimp [m]; omega
      dsimp only
      rw [hour,add]
      rw [show R (pos+2*s)=literalScaleTrimLift trim from stitch]
      exact ⟨by simpa only [rank0] using hit,a.trans trimA,b.trans trimB,A.trans outTapeA,
        by simpa only [trimB] using H,by simpa only [trimB,shorten] using E,
        (by simpa only [trimB] using N.trans trimCount)⟩
    · have diff : bank≠4 := by
        intro eq
        apply fifth
        exact bval.symm.trans (congrArg (fun u : Fin 5 => u.val) eq)
      have inc : Fin.ofNat 5 (bank.val+1)=Fin.ofNat 5 (h+1) := by
        apply Fin.ext
        change ((h%5)+1)%5=(h+1)%5
        omega
      have hit : y.state=literalScaleHalfMode (Fin.ofNat 5 (h+1)) 0 := by
        rw [outMode]
        simp [literalScaleAfterHalf,diff,inc]
      have hour : literalScaleClock s (h+1)=pos+2*s := by
        rw [clockNext,ite_eq_right fifth,Nat.add_zero]
      have unchanged : s-(h+1)/5=m := by dsimp [m]; omega
      dsimp only
      rw [hour,unchanged]
      exact ⟨hit,outA,outB,outTapeA,outHeader,outExtent,outCount⟩

end TwoTapes.Physical.Preparation
