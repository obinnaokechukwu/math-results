module
public import WindowTexFixedBFrameSlotsCyclicSeekRows
public import WindowTexCyclicMeasuredParkedBSeek

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texFrameSlotsMeasuredArithmeticHigh {a b raw : Nat} (K : Nat) (v : Fin 4)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool) (T0 : Int) (u : Nat) (pos : 0<u)
    (c : Configuration (texFrameSlotsModeCount K) a b)
    (mode : c.state=texFrameSlotsHighMode K v) (atLow : c.headB=T0)
    (guide : ∀ i<u, F.hi (c.tapeB (T0+Int.ofNat i))=decide (i+1=u))
    (ownsA ownsB : Int → Prop) (parked : ownsA c.headA)
    (grant : ∀ i<u, ownsB (T0+Int.ofNat i)) :
    let R := run (texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh) c
    (∀ t<u, (R t).state=texFrameSlotsHighMode K v) ∧
    (R u).state=texFrameSlotsNavMode K v 0 ∧ (R u).headB=T0+Int.ofNat (u-1) ∧
    ∀ t≤u, (R t).headA=c.headA ∧ (R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB ∧
      ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro R
  have addr (i : Nat) :
      signedRulerAddress c.headB .right i=T0+Int.ofNat i := by
    rw [atLow]
    exact texSlotKNavRightAddress T0 i
  obtain ⟨early,done,head,all⟩ := texMeasuredParkedBSeek
    (texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh)
    (texFrameSlotsHighMode K v) (texFrameSlotsNavMode K v 0) F.hi .right
    (texFrameSlotsSeekArithmeticHighRow K F putFirst putLater shortLow shortHigh v) c u pos mode
    (fun i hi => by rw [addr]; exact guide i hi) ownsA ownsB parked
    (fun i hi => by rw [addr]; exact grant i hi)
  exact ⟨early,done,head.trans (addr (u-1)),all⟩

theorem texFrameSlotsMeasuredArithmeticLow {a b raw : Nat} (K : Nat)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool) (T0 : Int) (u : Nat) (pos : 0<u)
    (c : Configuration (texFrameSlotsModeCount K) a b)
    (mode : c.state=texFrameSlotsCountLowMode K) (atHigh : c.headB=T0+Int.ofNat (u-1))
    (guide : ∀ i<u, F.lo (c.tapeB (T0+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int → Prop) (parked : ownsA c.headA)
    (grant : ∀ i<u, ownsB (T0+Int.ofNat i)) :
    let R := run (texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh) c
    (∀ t<u, (R t).state=texFrameSlotsCountLowMode K) ∧
    (R u).state=texFrameSlotsCounterMode K 1 0 ∧ (R u).headB=T0 ∧
    ∀ t≤u, (R t).headA=c.headA ∧ (R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB ∧
      ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro R
  have addr (i : Nat) (hi : i<u) :
      signedRulerAddress c.headB .left i=T0+Int.ofNat (u-1-i) := by
    rw [atHigh]
    exact texSlotKNavLeftAddress T0 u i hi
  have mark (i : Nat) (hi : i<u) :
      F.lo (c.tapeB (signedRulerAddress c.headB .left i))=decide (i+1=u) := by
    have j : u-1-i<u := by omega
    have last : u-1-i=0 ↔ i+1=u := by omega
    rw [addr i hi,guide _ j]
    simp only [last]
  obtain ⟨early,done,head,all⟩ := texMeasuredParkedBSeek
    (texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh)
    (texFrameSlotsCountLowMode K) (texFrameSlotsCounterMode K 1 0) F.lo .left
    (texFrameSlotsSeekArithmeticLowRow K F putFirst putLater shortLow shortHigh) c u pos mode
    mark ownsA ownsB parked (fun i hi => by rw [addr i hi]; exact grant _ (by omega))
  have endAt := addr (u-1) (Nat.sub_lt pos (by decide : 0<(1 : Nat)))
  rw [Nat.sub_self] at endAt
  exact ⟨early,done,head.trans (endAt.trans (Int.add_zero _)),all⟩

theorem texFrameSlotsMeasuredShortHigh {a b raw : Nat} (K : Nat)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool) (B0 : Int) (m : Nat) (pos : 0<m)
    (c : Configuration (texFrameSlotsModeCount K) a b)
    (mode : c.state=texFrameSlotsShortHighMode K) (atAnchor : c.headB=texSlotKNavAnchor B0 m K)
    (guide : ∀ i<m, shortHigh (c.tapeB (B0+Int.ofNat i))=decide (i+1=m))
    (ownsA ownsB : Int → Prop) (parked : ownsA c.headA)
    (grant : ∀ i<m, ownsB (B0+Int.ofNat i)) :
    let paid := if K%2=0 then 1 else m
    let R := run (texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh) c
    (∀ t<paid, (R t).state=texFrameSlotsShortHighMode K) ∧
    (R paid).state=texFrameSlotsCountLowMode K ∧ (R paid).headB=B0+Int.ofNat (m-1) ∧
    ∀ t≤paid, (R t).headA=c.headA ∧ (R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB ∧
      ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro paid R
  have paidPos : 0<paid := by by_cases even : K%2=0 <;> simp [paid,even,pos]
  have addr (i : Nat) :
      signedRulerAddress c.headB .right i=c.headB+Int.ofNat i :=
    texSlotKNavRightAddress c.headB i
  have atIndex (i : Nat) (inside : i<paid) :
      ∃ j<m, signedRulerAddress c.headB .right i=B0+Int.ofNat j ∧
        (j+1=m ↔ i+1=paid) := by
    by_cases even : K%2=0
    · have one : paid=1 := ite_eq_left even
      have zero : i=0 := by omega
      refine ⟨m-1,Nat.sub_lt pos (by decide : 0<(1 : Nat)),?_,by omega⟩
      rw [addr,zero]
      change c.headB+(0 : Int)=B0+Int.ofNat (m-1)
      rw [Int.add_zero,atAnchor,texSlotKNavAnchor,ite_eq_left even]
    · have width : paid=m := ite_eq_right even
      refine ⟨i,lt_of_lt_of_eq inside width,?_,by rw [width]⟩
      rw [addr,atAnchor,texSlotKNavAnchor,ite_eq_right even]
  have read (i : Nat) (inside : i<paid) : ownsB (signedRulerAddress c.headB .right i) := by
    obtain ⟨j,jin,eq,_⟩ := atIndex i inside
    rw [eq]
    exact grant _ jin
  have mark (i : Nat) (inside : i<paid) :
      shortHigh (c.tapeB (signedRulerAddress c.headB .right i))=decide (i+1=paid) := by
    obtain ⟨j,jin,eq,last⟩ := atIndex i inside
    rw [eq,guide j jin]
    simp only [last]
  obtain ⟨early,done,head,all⟩ := texMeasuredParkedBSeek
    (texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh)
    (texFrameSlotsShortHighMode K) (texFrameSlotsCountLowMode K) shortHigh .right
    (texFrameSlotsSeekShortHighRow K F putFirst putLater shortLow shortHigh) c paid paidPos mode
    mark ownsA ownsB parked read
  obtain ⟨j,_jin,eq,last⟩ := atIndex (paid-1) (Nat.sub_lt paidPos (by decide : 0<(1 : Nat)))
  have top : j=m-1 := by
    have fin : j+1=m := last.2 (Nat.sub_add_cancel (Nat.succ_le_of_lt paidPos))
    omega
  rw [top] at eq
  exact ⟨early,done,head.trans eq,all⟩

end TwoTapes.Physical.Preparation
