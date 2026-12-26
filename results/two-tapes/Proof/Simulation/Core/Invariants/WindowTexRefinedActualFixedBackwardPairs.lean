module
public import WindowUnarySignedRulerSweepPair
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original measured signed leftward B primitives repeated a once-fixed
number of times. The additional finite control counts physical
local-area strokes, never runtime child arity. This uses existing
advance/rewind rows exactly; constructing this bank does not depend
on the unavailable historical RemainingStationaryControls object. -/
def texRefinedFixedBackwardPairs {a b : Nat} (low high : Fin a→Bool) :
    (n : Nat)→Table (4*(n+1)) a b
  | 0 => signedRulerSweepPair low high .left .stay true false
  | n+1 => phaseSpliceTable (texRefinedFixedBackwardPairs low high n)
      (signedRulerSweepPair low high .left .stay true false)
      ⟨4*(n+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos n)) (by decide : 0<1)⟩ (0:Fin 4)

def texRefinedFixedBackwardPairSeed {a b : Nat} (n : Nat) (c : Configuration 2 a b) :
    Configuration (4*(n+1)) a b :=
  ⟨⟨0,by omega⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩

/-- One actual ruler-driven left B stroke and stationary-B A rewind.
Every visit comes from the established measured two-scan theorem,
including the advancing last physical row. -/
theorem texRefinedActualFixedBackwardShortPair {a b : Nat}
    (low high : Fin a→Bool) (advance : Bool)
    (c : Configuration 2 a b) (m : Nat) (mp : 0<m) (entry : c.state=0)
    (chart : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤(if advance then m else m-1),ownsB (c.headB-Int.ofNat i)) :
    ReadOnlyBankRun (signedRulerSweepPair low high .left .stay advance false)
      (phaseSpliceOldCfg 2 c) (m+m) 3 c.headA
      (c.headB-Int.ofNat (if advance then m else m-1)) ownsA ownsB := by
  have b1 (i : Nat) (hi : i≤(if advance then m else m-1)) :
      ownsB (signedRulerAddress c.headB .left i) := by
    have h := leaseB i hi
    simpa [signedRulerAddress,Motion.delta,Int.sub_eq_add_neg] using h
  have b2 (i : Nat) (_hi : i≤(if false then m else m-1)) :
      ownsB (signedRulerAddress
        (signedRulerAddress c.headB .left (if advance then m else m-1)) .stay i) := by
    have grant := leaseB (if advance then m else m-1) le_rfl
    cases advance <;> simpa [signedRulerAddress,Motion.delta,Int.sub_eq_add_neg] using grant
  obtain ⟨first,stop,visits⟩ := signedRulerSweepPairRun low high .left .stay advance false
    c m mp entry chart ownsA ownsB leaseA b1 b2
  refine ⟨first,?_,visits⟩
  change run (signedRulerSweepPair low high .left .stay advance false) (phaseSpliceOldCfg 2 c) (m+m)=
    ⟨3,c.tapeA,c.tapeB,c.headA,c.headB-Int.ofNat (if advance then m else m-1)⟩
  cases advance <;> simpa [signedRulerAddress,Motion.delta,Int.sub_eq_add_neg] using stop

/-- Exact actual fixed-count advancing strokes. All intermediate
positions are paid and confined by the supplied chosen physical
corridor; the source does not infer visits from the endpoint. -/
theorem texRefinedFixedBackwardPairsMeasured {a b : Nat}
    (n m : Nat) (low high : Fin a→Bool) (c : Configuration 2 a b)
    (mp : 0<m) (entry : c.state=0)
    (chart : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤(n+1)*m,ownsB (c.headB-Int.ofNat i)) :
    ReadOnlyBankRun (texRefinedFixedBackwardPairs low high n) (texRefinedFixedBackwardPairSeed n c)
      ((n+1)*(m+m)) ⟨4*(n+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos n)) (by decide : 0<1)⟩ c.headA
      (c.headB-Int.ofNat ((n+1)*m)) ownsA ownsB := by
  induction n with
  | zero =>
    have pair := texRefinedActualFixedBackwardShortPair low high true c m mp entry chart ownsA ownsB leaseA
      (fun i hi => leaseB i (by simpa using hi))
    have eq : texRefinedFixedBackwardPairSeed 0 c=phaseSpliceOldCfg 2 c := by
      cases c
      simp_all [texRefinedFixedBackwardPairSeed,phaseSpliceOldCfg,phaseSpliceOldMode]
    rw [eq]
    change ReadOnlyBankRun (signedRulerSweepPair low high .left .stay true false) (phaseSpliceOldCfg 2 c)
      ((0+1)*(m+m)) (3:Fin 4) c.headA (c.headB-Int.ofNat ((0+1)*m)) ownsA ownsB
    simp only [Nat.zero_add,Nat.one_mul]
    exact pair
  | succ n ih =>
    let d := (n+1)*m
    have smaller (i : Nat) (hi : i≤d) : ownsB (c.headB-Int.ofNat i) := by
      apply leaseB
      rw [Nat.succ_mul (n+1) m]
      omega
    have first := ih smaller
    let next : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB-Int.ofNat d⟩
    have shifted (i : Nat) (hi : i≤(if true then m else m-1)) :
        ownsB (next.headB-Int.ofNat i) := by
      change ownsB (c.headB-(d:Int)-(i:Int))
      rw [Int.sub_sub,←Int.natCast_add]
      apply leaseB
      dsimp [d]
      rw [Nat.add_mul (n+1) 1,Nat.one_mul]
      have hi' : i≤m := hi
      omega
    have second := texRefinedActualFixedBackwardShortPair low high true next m mp rfl chart ownsA ownsB
      leaseA shifted
    have join := readOnlyBankAppend (texRefinedFixedBackwardPairs low high n)
      (signedRulerSweepPair low high .left .stay true false)
      (texRefinedFixedBackwardPairSeed n c) ((n+1)*(m+m)) (m+m)
      ⟨4*(n+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos n)) (by decide : 0<1)⟩ 0 3 c.headA (c.headB-Int.ofNat d) c.headA
      (next.headB-Int.ofNat m) ownsA ownsB first second (by omega)
    have seed : phaseSpliceOldCfg 4 (texRefinedFixedBackwardPairSeed n c)=
        texRefinedFixedBackwardPairSeed (n+1) c := rfl
    have stop : phaseSpliceNewMode (4*(n+1)) (3:Fin 4)=
        (⟨4*(n+1+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos (n+1))) (by decide : 0<1)⟩ : Fin (4*(n+1+1))) := by
      apply Fin.ext
      change 4*(n+1)+3=4*(n+1+1)-1
      rw [Nat.succ_mul]
      omega
    have bill : (n+1)*(m+m)+(m+m)=(n+1+1)*(m+m) := by rw [Nat.add_mul (n+1) 1,Nat.one_mul]
    have dest : next.headB-Int.ofNat m=c.headB-Int.ofNat ((n+1+1)*m) := by
      change c.headB-(((n+1)*m:Nat):Int)-(m:Int)=c.headB-(((n+1+1)*m:Nat):Int)
      rw [Int.sub_sub,←Int.natCast_add]
      have addr : (n+1)*m+m=(n+1+1)*m := by rw [Nat.add_mul (n+1) 1,Nat.one_mul]
      exact congrArg (fun z:Nat=>c.headB-(z:Int)) addr
    rw [seed,stop,bill,dest] at join
    exact join


end TwoTapes.Physical.Preparation
