module
public import WindowUnaryLiteralScaleRanksExistingShelf
import all WindowUnaryLiteralScaleSuccessfulRanks
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Every paid head visit on the real rank-and-trim scale bank, including
the terminal singleton half. The measured rank endpoint is used only
to locate the next actual local run; every prefix is from the real
half-pass or trim-pass lease theorem. -/
theorem literalScaleExistingShelfPrefixVisits {a b pa pb k : Nat}
    {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p:=k) U)
    (held : ∀ (w : Fin b) (v : Bool), S.live (U.putCount w v)=S.live w ∧
      S.first (U.putCount w v)=S.first w ∧ S.last (U.putCount w v)=S.last w)
    (s : Nat) (c : Configuration 9 a b)
    (positive : 0<s) (entry : c.state=0)
    (header : unaryCountHeader U c.tapeB c.headB s)
    (extent : literalShortExtent S c.headB c.tapeB s)
    (initialLive : unaryLiveCount (unaryHalfOldLive U c.tapeB c.headB) s=s)
    (ownsA ownsB scratchB : Int → Prop) (anchor : ownsA c.headA)
    (read : ∀ i<s, ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<s, scratchB (unaryCountAddress c.headB i)) :
    let R:=run (literalScaleCycleTable S) (literalScaleHalfLift 0 c)
    ∀ h, 2^h≤s → ∀ t≤literalScaleClock s h+2*s,
      (R t).headA=c.headA ∧ ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro R
  let T:=literalScaleCycleTable S
  have add (i j : Nat) : R (i+j)=run T (R i) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (R (i+j))=step T (run T (R i) j)
      rw [ih]
  have clockNext (j : Nat) : literalScaleClock s (j+1)=
      literalScaleClock s j+2*s+(if j%5=4 then 2*(s-j/5) else 0) := rfl
  have lin (j : Nat) : j+1≤2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; omega
  have halfPrefix (h : Nat) (bound : 2^h≤s) (t : Nat) (ht : t≤2*s) :
      (R (literalScaleClock s h+t)).headA=c.headA ∧
        ownsA (R (literalScaleClock s h+t)).headA ∧
        ownsB (R (literalScaleClock s h+t)).headB := by
    obtain ⟨q,a0,b0,_,oldHeader,_,_⟩ :=
      literalScaleSuccessfulRanksOnExistingShelf S held s c positive entry header extent initialLive
        ownsA ownsB scratchB anchor read write h bound
    let pos:=literalScaleClock s h
    let x:=R pos
    let bank:=Fin.ofNat 5 h
    let seed : Configuration 9 a b:=⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
    have stitch : x=literalScaleHalfLift bank seed :=
      congrArg (fun u : Fin 52 => (⟨u,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration 52 a b)) q
    have ha : seed.headA=c.headA := a0
    have hb : seed.headB=c.headB := b0
    have head : unaryCountHeader U seed.tapeB seed.headB s := by rw [hb]; exact oldHeader
    have aa : ownsA seed.headA := by rw [ha]; exact anchor
    have rr (i : Nat) (hi : i<s) : ownsB (unaryCountAddress seed.headB i) := by rw [hb]; exact read i hi
    have ww (i : Nat) (hi : i<s) : scratchB (unaryCountAddress seed.headB i) := by rw [hb]; exact write i hi
    have active := unaryHalfActiveBeforeFinish U s seed positive rfl head ownsA ownsB scratchB aa rr ww
    have replay := literalScaleHalfCycleReplay S bank seed (2*s) active t ht
    have visit := (actualUnaryHalfPass U s seed positive rfl head ownsA ownsB scratchB aa rr ww).1 t ht
    change (R (pos+t)).headA=c.headA ∧ ownsA (R (pos+t)).headA ∧ ownsB (R (pos+t)).headB
    rw [add,show R pos=literalScaleHalfLift bank seed from stitch]
    have replayEq : run T (literalScaleHalfLift bank seed) t=_ := replay
    rw [replayEq]
    exact ⟨visit.1.trans ha,visit.2.2.1,visit.2.2.2.1⟩
  have trimPrefix (h : Nat) (bound : 2^(h+1)≤s) (fifth : h%5=4)
      (t : Nat) (ht : t≤2*(s-h/5)) :
      (R (literalScaleClock s h+2*s+t)).headA=c.headA ∧
        ownsA (R (literalScaleClock s h+2*s+t)).headA ∧
        ownsB (R (literalScaleClock s h+2*s+t)).headB := by
    have power : 2^(h+1)=2^h*2 := Nat.pow_succ _ _
    have prior : 2^h≤s := by rw [power] at bound; omega
    have enough : 2≤s/2^h := (Nat.le_div_iff_mul_le (Nat.two_pow_pos h)).2 (by
      simpa only [power,Nat.mul_comm] using bound)
    obtain ⟨q,a0,b0,_,oldHeader,oldExtent,oldCount⟩ :=
      literalScaleSuccessfulRanksOnExistingShelf S held s c positive entry header extent initialLive
        ownsA ownsB scratchB anchor read write h prior
    let pos:=literalScaleClock s h
    let x:=R pos
    let bank:=Fin.ofNat 5 h
    let m:=s-h/5
    let seed : Configuration 9 a b:=⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
    have stitch : x=literalScaleHalfLift bank seed :=
      congrArg (fun u : Fin 52 => (⟨u,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration 52 a b)) q
    have ha : seed.headA=c.headA := a0
    have hb : seed.headB=c.headB := b0
    have head : unaryCountHeader U seed.tapeB seed.headB s := by rw [hb]; exact oldHeader
    have ex : literalShortExtent S seed.headB seed.tapeB m := by rw [hb]; exact oldExtent
    have aa : ownsA seed.headA := by rw [ha]; exact anchor
    have rr (i : Nat) (hi : i<s) : ownsB (unaryCountAddress seed.headB i) := by rw [hb]; exact read i hi
    have ww (i : Nat) (hi : i<s) : scratchB (unaryCountAddress seed.headB i) := by rw [hb]; exact write i hi
    have count : unaryLiveCount (unaryHalfOldLive U seed.tapeB seed.headB) s=s/2^h := by rw [hb]; exact oldCount
    let y:=R (pos+2*s)
    have endEq : y=run T (literalScaleHalfLift bank seed) (2*s) := by
      change R (pos+2*s)=_
      rw [add]
      exact congrArg (fun z=>run T z (2*s)) stitch
    obtain ⟨mode,atA,atB,_,_,outExtent,_⟩ :=
      literalScaleHalfEndOnExistingShelf S held bank s m seed positive (Nat.sub_le _ _) rfl head ex
        ownsA ownsB scratchB aa rr ww
    have four : bank=4 := Fin.ext fifth
    have yMode : y.state=literalScaleTrimMode 0 := by
      rw [endEq]
      have q₁ : (run T (literalScaleHalfLift bank seed) (2*s)).state=_ := mode
      rw [q₁,count]
      have done : literalScaleAfterHalf bank (unaryHalfDoneMode (decide (2≤s/2^h)))=literalScaleAfterHalf bank 7 := by
        simp [enough,unaryHalfDoneMode]
      rw [done,four]
      rfl

    have ya : y.headA=c.headA := by rw [endEq]; exact atA.trans ha
    have yb : y.headB=c.headB := by rw [endEq]; exact atB.trans hb
    let trim : Configuration 5 a b:=⟨0,y.tapeA,y.tapeB,y.headA,y.headB⟩
    have join : y=literalScaleTrimLift trim :=
      congrArg (fun u : Fin 52 => (⟨u,y.tapeA,y.tapeB,y.headA,y.headB⟩ : Configuration 52 a b)) yMode
    have tx : literalShortExtent S trim.headB trim.tapeB m := by
      change literalShortExtent S y.headB y.tapeB m
      rw [endEq,atB]
      exact outExtent
    have ta : ownsA trim.headA := by change ownsA y.headA; rw [ya]; exact anchor
    have tr (i : Nat) (hi : i<m) : ownsB (unaryCountAddress trim.headB i) := by
      change ownsB (unaryCountAddress y.headB i)
      rw [yb]; exact read i (lt_of_lt_of_le hi (Nat.sub_le _ _))
    have tw (i : Nat) (hi : i<m) : scratchB (unaryCountAddress trim.headB i) := by
      change scratchB (unaryCountAddress y.headB i)
      rw [yb]; exact write i (lt_of_lt_of_le hi (Nat.sub_le _ _))
    have room : 2≤m := by have hFit:=lin (h+1); dsimp [m]; omega
    obtain ⟨early,visits,_,_,_⟩ :=
      literalMeasuredShortTrim S m trim room rfl tx ownsA ownsB scratchB ta tr tw
    have replay := literalScaleTrimCycleReplay S trim (2*m) early t ht
    have visit := visits t ht
    change (R (pos+2*s+t)).headA=c.headA ∧ ownsA (R (pos+2*s+t)).headA ∧ ownsB (R (pos+2*s+t)).headB
    rw [add,show R (pos+2*s)=literalScaleTrimLift trim from join,replay]
    exact ⟨visit.1.trans ya,visit.2.1,visit.2.2.1⟩
  intro h bound
  induction h with
  | zero =>
    intro t ht
    have z : literalScaleClock s 0=0 := rfl
    rw [z,Nat.zero_add] at ht
    have h:=halfPrefix 0 bound t ht
    simpa only [z,Nat.zero_add] using h
  | succ h ih =>
    intro t ht
    have power : 2^(h+1)=2^h*2 := Nat.pow_succ _ _
    have prior : 2^h≤s := by rw [power] at bound; omega
    by_cases old : t≤literalScaleClock s h+2*s
    · exact ih prior t old
    · by_cases before : t<literalScaleClock s (h+1)
      · by_cases fifth : h%5=4
        · have hour : literalScaleClock s (h+1)=literalScaleClock s h+2*s+2*(s-h/5) := by rw [clockNext,ite_eq_left fifth]
          have deltaBound : t-(literalScaleClock s h+2*s)≤2*(s-h/5) := by omega
          have cut : literalScaleClock s h+2*s+(t-(literalScaleClock s h+2*s))=t := by omega
          have ans:=trimPrefix h bound fifth (t-(literalScaleClock s h+2*s)) deltaBound
          rwa [cut] at ans
        · have hour : literalScaleClock s (h+1)=literalScaleClock s h+2*s := by rw [clockNext,ite_eq_right fifth,Nat.add_zero]
          omega
      · have deltaBound : t-literalScaleClock s (h+1)≤2*s := by omega
        have cut : literalScaleClock s (h+1)+(t-literalScaleClock s (h+1))=t := by omega
        have ans:=halfPrefix (h+1) bound (t-literalScaleClock s (h+1)) deltaBound
        rwa [cut] at ans

end TwoTapes.Physical.Preparation
