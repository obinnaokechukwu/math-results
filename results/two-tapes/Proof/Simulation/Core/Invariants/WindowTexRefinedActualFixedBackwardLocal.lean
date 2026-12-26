module
public import WindowTexRefinedActualFixedBackwardPairs
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The complete fixed local approach consists of n ordinary
advancing short pairs and one final short pair holding B on the
last scanned cell. This is exactly the exact leftward displacement
(blocks−1)*m−1 with blocks=n+2, measured from the actual local start.
No dynamic table size or charged phantom transition. -/
def texRefinedFixedBackwardLocalBank {a b : Nat} (low high : Fin a→Bool) :
    (n : Nat)→Table (4*(n+1)) a b
  | 0 => signedRulerSweepPair low high .left .stay false false
  | n+1 => phaseSpliceTable (texRefinedFixedBackwardPairs low high n)
      (signedRulerSweepPair low high .left .stay false false)
      ⟨4*(n+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos n)) (by decide : 0<1)⟩ (0:Fin 4)

theorem texRefinedFixedBackwardLocalMeasured {a b : Nat}
    (n m : Nat) (low high : Fin a→Bool) (c : Configuration 2 a b)
    (mp : 0<m) (entry : c.state=0)
    (chart : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤(n+1)*m-1,ownsB (c.headB-Int.ofNat i)) :
    ReadOnlyBankRun (texRefinedFixedBackwardLocalBank low high n) (texRefinedFixedBackwardPairSeed n c)
      ((n+1)*(m+m)) ⟨4*(n+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos n)) (by decide : 0<1)⟩ c.headA
      (c.headB-Int.ofNat ((n+1)*m-1)) ownsA ownsB := by
  cases n with
  | zero =>
    have pair := texRefinedActualFixedBackwardShortPair low high false c m mp entry chart ownsA ownsB leaseA
      (fun i hi => leaseB i (by simpa using hi))
    have eq : texRefinedFixedBackwardPairSeed 0 c=phaseSpliceOldCfg 2 c := by
      cases c
      simp_all [texRefinedFixedBackwardPairSeed,phaseSpliceOldCfg,phaseSpliceOldMode]
    rw [eq]
    change ReadOnlyBankRun (signedRulerSweepPair low high .left .stay false false) (phaseSpliceOldCfg 2 c)
      ((0+1)*(m+m)) (3:Fin 4) c.headA (c.headB-Int.ofNat ((0+1)*m-1)) ownsA ownsB
    simp only [Nat.zero_add,Nat.one_mul]
    exact pair
  | succ n =>
    let d := (n+1)*m
    have smaller (i : Nat) (hi : i≤d) : ownsB (c.headB-Int.ofNat i) := by
      apply leaseB
      rw [Nat.succ_mul (n+1) m]
      omega
    have first := texRefinedFixedBackwardPairsMeasured n m low high c mp entry chart ownsA ownsB leaseA smaller
    let next : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB-Int.ofNat d⟩
    have shifted (i : Nat) (hi : i≤(if false then m else m-1)) :
        ownsB (next.headB-Int.ofNat i) := by
      change ownsB (c.headB-(d:Int)-(i:Int))
      rw [Int.sub_sub,←Int.natCast_add]
      apply leaseB
      dsimp [d]
      rw [Nat.add_mul (n+1) 1,Nat.one_mul]
      have hi' : i≤m-1 := hi
      omega
    have second := texRefinedActualFixedBackwardShortPair low high false next m mp rfl chart ownsA ownsB
      leaseA shifted
    have join := readOnlyBankAppend (texRefinedFixedBackwardPairs low high n)
      (signedRulerSweepPair low high .left .stay false false)
      (texRefinedFixedBackwardPairSeed n c) ((n+1)*(m+m)) (m+m)
      ⟨4*(n+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos n)) (by decide : 0<1)⟩ 0 3 c.headA (c.headB-Int.ofNat d) c.headA
      (next.headB-Int.ofNat (m-1)) ownsA ownsB first second (by omega)
    have seed : phaseSpliceOldCfg 4 (texRefinedFixedBackwardPairSeed n c)=
        texRefinedFixedBackwardPairSeed (n+1) c := rfl
    have stop : phaseSpliceNewMode (4*(n+1)) (3:Fin 4)=
        (⟨4*(n+1+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos (n+1))) (by decide : 0<1)⟩ : Fin (4*(n+1+1))) := by
      apply Fin.ext
      change 4*(n+1)+3=4*(n+1+1)-1
      rw [Nat.succ_mul]
      omega
    have bill : (n+1)*(m+m)+(m+m)=(n+1+1)*(m+m) := by rw [Nat.add_mul (n+1) 1,Nat.one_mul]
    have dest : next.headB-Int.ofNat (m-1)=c.headB-Int.ofNat ((n+1+1)*m-1) := by
      change c.headB-(((n+1)*m:Nat):Int)-((m-1:Nat):Int)=c.headB-(((n+1+1)*m-1:Nat):Int)
      rw [Int.sub_sub,←Int.natCast_add]
      have addr : (n+1)*m+(m-1)=(n+1+1)*m-1 := by
        rw [Nat.add_mul (n+1) 1,Nat.one_mul]
        omega
      exact congrArg (fun z:Nat=>c.headB-(z:Int)) addr
    rw [seed,stop,bill,dest] at join
    exact join

end TwoTapes.Physical.Preparation
