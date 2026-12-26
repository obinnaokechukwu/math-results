module
public import WindowTexActualPlacementMeasuredEchoAppendMaterial
public import WindowUnarySignedRulerSweepPair
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual native opposite A scans. The only changed choice is the
literal final forward B advance of this existing scan primitive:
the new expression uses no B guide or write. -/
theorem texActualPlacementMeasuredPairRun {a b : Nat}
    (low high : Fin a → Bool) (last : Bool)
    (ta : Int → Fin a) (tb : Int → Fin b) (A B : Int)
    (h : Nat) (positive : 0<h)
    (guide : ∀ i<h, let x := ta (A+Int.ofNat i)
      low x=decide (i=0) ∧ high x=decide (i+1=h))
    (ownsA ownsB : Int → Prop)
    (leaseA : ∀ i<h, ownsA (A+Int.ofNat i))
    (leaseB : ∀ i≤(if last then h else h-1), ownsB (B+Int.ofNat i)) :
    TexActualPlacementMeasuredEcho (signedRulerSweepPair low high .right .stay last false)
      ⟨0,ta,tb,A,B⟩ 3 (h+h) (B+Int.ofNat (if last then h else h-1)) ownsA ownsB := by
  let c : Configuration 2 a b := ⟨0,ta,tb,A,B⟩
  let d := if last then h else h-1
  have lease₁ : ∀ i≤d, ownsB (signedRulerAddress c.headB .right i) := by
    intro i hi
    simpa only [c,signedRulerAddress,Motion.delta,Int.one_mul] using leaseB i hi
  have lease₂ : ∀ i≤h-1, ownsB
      (signedRulerAddress (signedRulerAddress c.headB .right d) .stay i) := by
    intro i _hi
    simpa only [c,signedRulerAddress,Motion.delta,Int.one_mul,Int.zero_mul,Int.add_zero]
      using leaseB d (Nat.le_refl _)
  have native := signedRulerSweepPairRun low high .right .stay last false c h positive rfl guide
    ownsA ownsB leaseA lease₁ lease₂
  change TexActualPlacementMeasuredEcho _ (phaseSpliceOldCfg 2 c) 3 (h+h)
    (B+Int.ofNat d) ownsA ownsB
  unfold TexActualPlacementMeasuredEcho
  change (∀ t<h+h,(run (signedRulerSweepPair low high .right .stay last false)
      (phaseSpliceOldCfg 2 c) t).state≠3) ∧
    run (signedRulerSweepPair low high .right .stay last false) (phaseSpliceOldCfg 2 c) (h+h)=
      ⟨3,ta,tb,A,B+Int.ofNat d⟩ ∧
    (∀ t≤h+h,ownsA (run (signedRulerSweepPair low high .right .stay last false)
      (phaseSpliceOldCfg 2 c) t).headA ∧
      ownsB (run (signedRulerSweepPair low high .right .stay last false)
      (phaseSpliceOldCfg 2 c) t).headB)
  simpa only [c,d,signedRulerAddress,Motion.delta,Int.one_mul,Int.zero_mul,Int.add_zero]
    using native

/-- A newly named literal concatenation of n+1 genuine advancing
pairs. This is a candidate local table expression, not an identity
with the presently missing historical placement owner. -/
def texActualPlacementAdvancingPairsCandidate {a b : Nat} (low high : Fin a → Bool) :
    (n : Nat) → Table (4*(n+1)) a b
  | 0 => signedRulerSweepPair low high .right .stay true false
  | n+1 => phaseSpliceTable (texActualPlacementAdvancingPairsCandidate low high n)
      (signedRulerSweepPair low high .right .stay true false)
      ⟨4*(n+1)-1,by change 4*(n+1)-1 < 4*(n+1); omega⟩ (0 : Fin 4)

theorem texActualPlacementAdvancingPairsCandidateRun {a b : Nat}
    (low high : Fin a → Bool)
    (ta : Int → Fin a) (tb : Int → Fin b) (A : Int)
    (h : Nat) (positive : 0<h)
    (guide : ∀ i<h, let x := ta (A+Int.ofNat i)
      low x=decide (i=0) ∧ high x=decide (i+1=h))
    (ownsA ownsB : Int → Prop)
    (leaseA : ∀ i<h, ownsA (A+Int.ofNat i)) (n : Nat) :
    ∀ (B : Int), (∀ i≤(n+1)*h, ownsB (B+Int.ofNat i)) →
      TexActualPlacementMeasuredEcho (texActualPlacementAdvancingPairsCandidate low high n)
        ⟨⟨0,by omega⟩,ta,tb,A,B⟩ ⟨4*(n+1)-1,by omega⟩
        ((n+1)*(h+h)) (B+Int.ofNat ((n+1)*h)) ownsA ownsB := by
  induction n with
  | zero =>
    intro B lease
    simp only [Nat.zero_add,Nat.one_mul,texActualPlacementAdvancingPairsCandidate]
    change TexActualPlacementMeasuredEcho (signedRulerSweepPair low high .right .stay true false)
      (⟨0,ta,tb,A,B⟩ : Configuration 4 a b) (3 : Fin 4) (h+h) (B+Int.ofNat h) ownsA ownsB
    have pair := texActualPlacementMeasuredPairRun low high true ta tb A B h positive guide
      ownsA ownsB leaseA (fun i hi => lease i (by change i≤h at hi; simpa only [Nat.zero_add,Nat.one_mul] using hi))
    change TexActualPlacementMeasuredEcho (signedRulerSweepPair low high .right .stay true false)
      (⟨0,ta,tb,A,B⟩ : Configuration 4 a b) (3 : Fin 4) (h+h) (B+Int.ofNat h) ownsA ownsB at pair
    exact pair
  | succ n ih =>
    intro B lease
    let old : Table (4*(n+1)) a b := texActualPlacementAdvancingPairsCandidate low high n
    let next : Table 4 a b := signedRulerSweepPair low high .right .stay true false
    let seed : Configuration (4*(n+1)) a b := ⟨⟨0,by omega⟩,ta,tb,A,B⟩
    let gate : Fin (4*(n+1)) := ⟨4*(n+1)-1,by omega⟩
    let mid := B+Int.ofNat ((n+1)*h)
    have bound : (n+2)*h=(n+1)*h+h := Nat.succ_mul (n+1) h
    have boundSucc : (n+1+1)*h=(n+1)*h+h := Nat.succ_mul (n+1) h
    have oldLease (i : Nat) (hi : i≤(n+1)*h) : ownsB (B+Int.ofNat i) :=
      lease i (by rw [boundSucc]; omega)
    have nextLease (i : Nat) (hi : i≤h) : ownsB (mid+Int.ofNat i) := by
      have sum : (n+1)*h+i≤(n+1+1)*h := by rw [boundSucc]; omega
      have addr : mid+Int.ofNat i=B+Int.ofNat ((n+1)*h+i) := by
        change B+Int.ofNat ((n+1)*h)+Int.ofNat i=B+Int.ofNat ((n+1)*h+i)
        calc
          _ = B+(Int.ofNat ((n+1)*h)+Int.ofNat i) := Int.add_assoc _ _ _
          _ = _ := congrArg (fun z : Int => B+z) (Int.natCast_add ((n+1)*h) i).symm
      rw [addr]
      exact lease _ sum
    have left : TexActualPlacementMeasuredEcho old seed gate ((n+1)*(h+h)) mid ownsA ownsB :=
      ih B oldLease
    have right : TexActualPlacementMeasuredEcho next ⟨0,ta,tb,A,mid⟩ 3
        (h+h) (mid+Int.ofNat h) ownsA ownsB :=
      texActualPlacementMeasuredPairRun low high true ta tb A mid h positive guide
        ownsA ownsB leaseA nextLease
    have joined := texActualPlacementMeasuredEchoAppend old next gate (0 : Fin 4) (3 : Fin 4)
      seed ((n+1)*(h+h)) (h+h) (by omega) mid (mid+Int.ofNat h) ownsA ownsB left right
    have modeEq : phaseSpliceNewMode (4*(n+1)) (3 : Fin 4)=
        (⟨4*(n+2)-1,by omega⟩ : Fin (4*(n+2))) := by
      apply Fin.ext
      change 4*(n+1)+3=4*(n+2)-1
      omega
    have clockEq : (n+1)*(h+h)+(h+h)=(n+2)*(h+h) := (Nat.succ_mul (n+1) (h+h)).symm
    have addrEq : mid+Int.ofNat h=B+Int.ofNat ((n+2)*h) := by
      change B+Int.ofNat ((n+1)*h)+Int.ofNat h=B+Int.ofNat ((n+2)*h)
      calc
        _ = B+(Int.ofNat ((n+1)*h)+Int.ofNat h) := Int.add_assoc _ _ _
        _ = B+Int.ofNat ((n+1)*h+h) :=
          congrArg (fun z : Int => B+z) (Int.natCast_add ((n+1)*h) h).symm
        _ = _ := congrArg (fun z : Nat => B+Int.ofNat z) bound.symm
    change TexActualPlacementMeasuredEcho (phaseSpliceTable old next gate (0 : Fin 4))
      (phaseSpliceOldCfg 4 seed) (⟨4*(n+2)-1,by omega⟩ : Fin (4*(n+2)))
      ((n+2)*(h+h)) (B+Int.ofNat ((n+2)*h)) ownsA ownsB
    rw [←modeEq,←clockEq,←addrEq]
    exact joined

/-- Candidate short itinerary: n actual advancing pairs followed
by one pair whose final B move is suppressed, exactly as required
by the original last-cell landing. -/
def texActualPlacementShortPairsCandidate {a b : Nat} (low high : Fin a → Bool) :
    (n : Nat) → Table (4*(n+1)) a b
  | 0 => signedRulerSweepPair low high .right .stay false false
  | n+1 => phaseSpliceTable (texActualPlacementAdvancingPairsCandidate low high n)
      (signedRulerSweepPair low high .right .stay false false)
      ⟨4*(n+1)-1,by change 4*(n+1)-1 < 4*(n+1); omega⟩ (0 : Fin 4)

theorem texActualPlacementShortPairsCandidateRun {a b : Nat}
    (low high : Fin a → Bool)
    (ta : Int → Fin a) (tb : Int → Fin b) (A B : Int)
    (h : Nat) (positive : 0<h)
    (guide : ∀ i<h, let x := ta (A+Int.ofNat i)
      low x=decide (i=0) ∧ high x=decide (i+1=h))
    (ownsA ownsB : Int → Prop)
    (leaseA : ∀ i<h, ownsA (A+Int.ofNat i))
    (n : Nat) (leaseB : ∀ i≤(n+1)*h-1, ownsB (B+Int.ofNat i)) :
    TexActualPlacementMeasuredEcho (texActualPlacementShortPairsCandidate low high n)
      ⟨⟨0,by omega⟩,ta,tb,A,B⟩ ⟨4*(n+1)-1,by omega⟩
      ((n+1)*(h+h)) (B+Int.ofNat ((n+1)*h-1)) ownsA ownsB := by
  cases n with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul,texActualPlacementShortPairsCandidate]
    change TexActualPlacementMeasuredEcho (signedRulerSweepPair low high .right .stay false false)
      (⟨0,ta,tb,A,B⟩ : Configuration 4 a b) (3 : Fin 4) (h+h) (B+Int.ofNat (h-1)) ownsA ownsB
    have pair := texActualPlacementMeasuredPairRun low high false ta tb A B h positive guide
      ownsA ownsB leaseA (fun i hi => leaseB i (by change i≤h-1 at hi; simpa only [Nat.zero_add,Nat.one_mul] using hi))
    change TexActualPlacementMeasuredEcho (signedRulerSweepPair low high .right .stay false false)
      (⟨0,ta,tb,A,B⟩ : Configuration 4 a b) (3 : Fin 4) (h+h) (B+Int.ofNat (h-1)) ownsA ownsB at pair
    exact pair
  | succ n =>
    let old : Table (4*(n+1)) a b := texActualPlacementAdvancingPairsCandidate low high n
    let next : Table 4 a b := signedRulerSweepPair low high .right .stay false false
    let seed : Configuration (4*(n+1)) a b := ⟨⟨0,by omega⟩,ta,tb,A,B⟩
    let gate : Fin (4*(n+1)) := ⟨4*(n+1)-1,by omega⟩
    let mid := B+Int.ofNat ((n+1)*h)
    have bound : (n+2)*h=(n+1)*h+h := Nat.succ_mul (n+1) h
    have boundSucc : (n+1+1)*h=(n+1)*h+h := Nat.succ_mul (n+1) h
    have oldLease (i : Nat) (hi : i≤(n+1)*h) : ownsB (B+Int.ofNat i) :=
      leaseB i (by rw [boundSucc]; omega)
    have nextLease (i : Nat) (hi : i≤h-1) : ownsB (mid+Int.ofNat i) := by
      have sum : (n+1)*h+i≤(n+1+1)*h-1 := by rw [boundSucc]; omega
      have addr : mid+Int.ofNat i=B+Int.ofNat ((n+1)*h+i) := by
        change B+Int.ofNat ((n+1)*h)+Int.ofNat i=B+Int.ofNat ((n+1)*h+i)
        calc
          _ = B+(Int.ofNat ((n+1)*h)+Int.ofNat i) := Int.add_assoc _ _ _
          _ = _ := congrArg (fun z : Int => B+z) (Int.natCast_add ((n+1)*h) i).symm
      rw [addr]
      exact leaseB _ sum
    have left : TexActualPlacementMeasuredEcho old seed gate ((n+1)*(h+h)) mid ownsA ownsB :=
      texActualPlacementAdvancingPairsCandidateRun low high ta tb A h positive guide ownsA ownsB leaseA n B oldLease
    have right : TexActualPlacementMeasuredEcho next ⟨0,ta,tb,A,mid⟩ 3
        (h+h) (mid+Int.ofNat (h-1)) ownsA ownsB :=
      texActualPlacementMeasuredPairRun low high false ta tb A mid h positive guide
        ownsA ownsB leaseA nextLease
    have joined := texActualPlacementMeasuredEchoAppend old next gate (0 : Fin 4) (3 : Fin 4)
      seed ((n+1)*(h+h)) (h+h) (by omega) mid (mid+Int.ofNat (h-1)) ownsA ownsB left right
    have modeEq : phaseSpliceNewMode (4*(n+1)) (3 : Fin 4)=
        (⟨4*(n+2)-1,by omega⟩ : Fin (4*(n+2))) := by
      apply Fin.ext
      change 4*(n+1)+3=4*(n+2)-1
      omega
    have clockEq : (n+1)*(h+h)+(h+h)=(n+2)*(h+h) := (Nat.succ_mul (n+1) (h+h)).symm
    have finish : (n+1)*h+(h-1)=(n+2)*h-1 := by rw [bound]; omega
    have addrEq : mid+Int.ofNat (h-1)=B+Int.ofNat ((n+2)*h-1) := by
      change B+Int.ofNat ((n+1)*h)+Int.ofNat (h-1)=B+Int.ofNat ((n+2)*h-1)
      calc
        _ = B+(Int.ofNat ((n+1)*h)+Int.ofNat (h-1)) := Int.add_assoc _ _ _
        _ = B+Int.ofNat ((n+1)*h+(h-1)) :=
          congrArg (fun z : Int => B+z) (Int.natCast_add ((n+1)*h) (h-1)).symm
        _ = _ := congrArg (fun z : Nat => B+Int.ofNat z) finish
    change TexActualPlacementMeasuredEcho (phaseSpliceTable old next gate (0 : Fin 4))
      (phaseSpliceOldCfg 4 seed) (⟨4*(n+2)-1,by omega⟩ : Fin (4*(n+2)))
      ((n+2)*(h+h)) (B+Int.ofNat ((n+2)*h-1)) ownsA ownsB
    rw [←modeEq,←clockEq,←addrEq]
    exact joined

/-- Actual one-tick stationary-A separator. The mark is constantly
true, so the very first native drive row moves B right and stops. -/
theorem texActualPlacementMeasuredSeparatorRun {a b : Nat}
    (ta : Int → Fin a) (tb : Int → Fin b) (A B : Int)
    (ownsA ownsB : Int → Prop) (leaseA : ownsA A)
    (leaseB : ∀ i≤1, ownsB (B+Int.ofNat i)) :
    TexActualPlacementMeasuredEcho (signedRulerDriveTable (fun _ : Fin a => true) .stay .right true)
      ⟨0,ta,tb,A,B⟩ 1 1 (B+1) ownsA ownsB := by
  let c : Configuration 2 a b := ⟨0,ta,tb,A,B⟩
  have guide (i : Nat) (hi : i<1) :
      (fun _ : Fin a => true) (c.tapeA (signedRulerAddress c.headA .stay i))=decide (i+1=1) := by
    have z : i=0 := by omega
    subst i
    rfl
  have aLease : ∀ i<1, ownsA (signedRulerAddress c.headA .stay i) := by
    intro i _hi
    simpa only [c,signedRulerAddress,Motion.delta,Int.zero_mul,Int.add_zero] using leaseA
  have bLease : ∀ i≤1, ownsB (signedRulerAddress c.headB .right i) := by
    intro i hi
    simpa only [c,signedRulerAddress,Motion.delta,Int.one_mul] using leaseB i hi
  obtain ⟨active,done,visits⟩ := signedRulerDriveRun (fun _ : Fin a => true) .stay .right true
    c 1 (by decide) rfl guide ownsA ownsB aLease bLease
  change TexActualPlacementMeasuredEcho _ c 1 1 (B+1) ownsA ownsB
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [active t ht]
    change (0 : Fin 2) ≠ 1
    decide
  · change run (signedRulerDriveTable (fun _ : Fin a => true) .stay .right true) c 1=
      ⟨1,ta,tb,A,B+Int.ofNat 1⟩
    simpa only [c,signedRulerAddress,Motion.delta,Int.zero_mul,Int.add_zero,Int.one_mul,ite_true] using done
  · exact visits

end TwoTapes.Physical.Preparation
