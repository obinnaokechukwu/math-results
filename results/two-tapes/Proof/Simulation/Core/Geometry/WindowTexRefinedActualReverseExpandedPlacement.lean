module
public import WindowTexRefinedActualFixedBackwardLocal
public import WindowTexRefinedActualExpandedPlacementBIndependent
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real reverse of the revised local geometry: n+2 short leftward
strokes (last held at its final address), then exactly four long
leftward strokes. Every stroke still uses the original paid A
forward/rewind physical pair. The count is fixed at compile time. -/
def texRefinedActualReverseExpandedPlacement {a b : Nat} (n : Nat)
    (longLo longHi shortLo shortHi : Fin a→Bool) :
    Table (4*(n+2)+16) a b :=
  phaseSpliceTable (texRefinedFixedBackwardLocalBank shortLo shortHi (n+1))
    (texRefinedFixedBackwardPairs longLo longHi 3)
    ⟨4*(n+2)-1,by omega⟩ ⟨0,by omega⟩

theorem texRefinedActualReverseExpandedPlacementMeasured {a b : Nat}
    (n L m : Nat) (longLo longHi shortLo shortHi : Fin a→Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (mp : 0<m) (fit : m≤L)
    (long : ∀ i<L,let w:=c.tapeA (c.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L))
    (short : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<L,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤((n+2)*m-1)+4*L,ownsB (c.headB-Int.ofNat i)) :
    let seed : Configuration (4*(n+2)+16) a b :=
      ⟨⟨0,by omega⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let paid := (n+2)*(m+m)+4*(L+L)
    ReadOnlyBankRun (texRefinedActualReverseExpandedPlacement n longLo longHi shortLo shortHi)
      seed paid ⟨4*(n+2)+16-1,by omega⟩ c.headA
      (c.headB-Int.ofNat (((n+2)*m-1)+4*L)) ownsA ownsB := by
  intro seed paid
  have Lpos : 0<L := by omega
  let d := (n+2)*m-1
  let first : Table (4*(n+2)) a b := texRefinedFixedBackwardLocalBank shortLo shortHi (n+1)
  let next : Table 16 a b := texRefinedFixedBackwardPairs longLo longHi 3
  let x := texRefinedFixedBackwardPairSeed (n+1) c
  let y : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB-Int.ofNat d⟩
  have rA (i : Nat) (hi : i<m) : ownsA (c.headA+Int.ofNat i) := leaseA i (hi.trans_le fit)
  have rB (i : Nat) (hi : i≤(n+1+1)*m-1) : ownsB (c.headB-Int.ofNat i) := by
    have h : i≤(n+2)*m-1 := by
      have eq : n+1+1=n+2 := by omega
      rw [eq] at hi
      exact hi
    exact leaseB i (h.trans (Nat.le_add_right _ _))
  have firstRun := texRefinedFixedBackwardLocalMeasured (n+1) m shortLo shortHi c mp entry short ownsA ownsB rA rB
  have secondB (i : Nat) (hi : i≤4*L) : ownsB (y.headB-Int.ofNat i) := by
    change ownsB (c.headB-(d:Int)-(i:Int))
    rw [Int.sub_sub,←Int.natCast_add]
    exact leaseB (d+i) (by dsimp [d]; omega)
  have secondRun := texRefinedFixedBackwardPairsMeasured 3 L longLo longHi y Lpos rfl long ownsA ownsB leaseA secondB
  have joined := readOnlyBankAppend first next x ((n+2)*(m+m)) (4*(L+L))
    ⟨4*(n+2)-1,by omega⟩ 0 15 c.headA (c.headB-Int.ofNat d)
    c.headA (y.headB-Int.ofNat (4*L)) ownsA ownsB firstRun secondRun (by omega)
  have sameSeed : phaseSpliceOldCfg 16 x=seed := rfl
  have stop : phaseSpliceNewMode (4*(n+2)) (15:Fin 16)=
      (⟨4*(n+2)+16-1,by omega⟩ : Fin (4*(n+2)+16)) := by
    apply Fin.ext
    rfl
  have dest : y.headB-Int.ofNat (4*L)=c.headB-Int.ofNat (d+4*L) := by
    change c.headB-(d:Int)-((4*L:Nat):Int)=c.headB-((d+4*L:Nat):Int)
    rw [Int.sub_sub,Int.natCast_add]
  rw [sameSeed,stop,dest] at joined
  exact joined

/-- The actual reverse placement control also consults just the
real A ruler; modifying an independent Bp field on its paid scan
does not affect any state/A write/head motion. -/
theorem texRefinedPlacementIndependentBackwardPair {a b : Nat}
    (lo hi : Fin a→Bool) (advance : Bool) :
    TexRefinedPlacementBIndependent (signedRulerSweepPair (b:=b) lo hi .left .stay advance false) := by
  unfold signedRulerSweepPair
  exact texRefinedPlacementIndependentSplice _ _ _ _
    (texRefinedPlacementIndependentDrive hi .right .left advance)
    (texRefinedPlacementIndependentDrive lo .left .stay false)

theorem texRefinedPlacementIndependentBackwardPairs {a b : Nat}
    (lo hi : Fin a→Bool) (n : Nat) :
    TexRefinedPlacementBIndependent (texRefinedFixedBackwardPairs (b:=b) lo hi n) := by
  induction n with
  | zero => exact texRefinedPlacementIndependentBackwardPair lo hi true
  | succ n ih =>
    unfold texRefinedFixedBackwardPairs
    exact texRefinedPlacementIndependentSplice _ _ _ _ ih (texRefinedPlacementIndependentBackwardPair lo hi true)

theorem texRefinedPlacementIndependentBackwardLocal {a b : Nat}
    (lo hi : Fin a→Bool) (n : Nat) :
    TexRefinedPlacementBIndependent (texRefinedFixedBackwardLocalBank (b:=b) lo hi n) := by
  cases n with
  | zero => exact texRefinedPlacementIndependentBackwardPair lo hi false
  | succ n =>
    unfold texRefinedFixedBackwardLocalBank
    exact texRefinedPlacementIndependentSplice _ _ _ _
      (texRefinedPlacementIndependentBackwardPairs lo hi n) (texRefinedPlacementIndependentBackwardPair lo hi false)

theorem texRefinedActualReverseExpandedPlacementIndependent {a b : Nat}
    (n : Nat) (longLo longHi shortLo shortHi : Fin a→Bool) :
    TexRefinedPlacementBIndependent (texRefinedActualReverseExpandedPlacement (b:=b)
      n longLo longHi shortLo shortHi) := by
  unfold texRefinedActualReverseExpandedPlacement
  exact texRefinedPlacementIndependentSplice _ _ _ _
    (texRefinedPlacementIndependentBackwardLocal shortLo shortHi (n+1))
    (texRefinedPlacementIndependentBackwardPairs longLo longHi 3)

end TwoTapes.Physical.Preparation
