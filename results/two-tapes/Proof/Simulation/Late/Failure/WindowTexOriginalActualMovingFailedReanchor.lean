module
public import WindowTexOriginalFailedSuffixReturnedStationaryActuallyFindsArithmeticLow
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- After actual moving writeback, leave A parked at its reached
A1 and seek the original right guide, cross left one cell and find
the dedicated arithmetic low. The original failed-suffix clear
and flag-count bank then really finds the stopped slot and index.
Do not prematurely increment the ordinal here. -/
def texOriginalActualMovingFailedReanchorTable {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b → Bool) : Table 6 a b :=
  let near:=texOriginalRetainedSeekParentRight (a:=a) guide
  let goLow:=phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=a) (b:=b))
    (texOriginalWritebackParkedBLeftTable F.lo) (1:Fin 2) (0:Fin 2)
  phaseSpliceTable near goLow (1:Fin 2) (0:Fin 4)

def texOriginalActualMovingFailedReanchorStop : Fin 6 := 5

theorem texOriginalActualMovingFailedReanchor {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b → Bool) (c : Configuration 2 a b)
    (entry:c.state=0) (A1 W Bc ALo:Int) (m n u:Nat)
    (mp:0<m) (np:10≤n) (up:0<u) (uCap:u≤2*m)
    (atA:c.headA=A1) (atB:c.headB=W+Int.ofNat (6*m))
    (layout:Bc=W+Int.ofNat ((n+2)*m))
    (high:ALo+Int.ofNat (u-1)=Bc-2)
    (rightChart:∀z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ruler:∀i<u,let w:=c.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (ownsA ownsB:Int → Prop) (park:ownsA A1)
    (corridor:∀z,c.headB≤z → z≤Bc-1 → ownsB z)
    (arith:∀i<u,ownsB (ALo+Int.ofNat i)) :
    let T:=texOriginalActualMovingFailedReanchorTable (a:=a) F guide
    let paid:=((Bc-1)-c.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
    ReadOnlyBankRun T (phaseSpliceOldCfg 4 c) paid texOriginalActualMovingFailedReanchorStop A1 ALo ownsA ownsB ∧
    paid≤(n+5)*m := by
  intro T paid
  have span:c.headB≤Bc-1:=by
    have h : 12*m≤(n+2)*m := Nat.mul_le_mul_right m (by omega)
    have bound : 6*m+1≤(n+2)*m := by omega
    have rawBound : Int.ofNat (6*m+1)≤Int.ofNat ((n+2)*m) := Int.ofNat_le.mpr bound
    have cast : Int.ofNat (6*m+1)=Int.ofNat (6*m)+1 := (Int.ofNat_add_ofNat (6*m) 1).symm
    rw [cast] at rawBound
    rw [atB,layout]
    omega
  have found:=texOriginalFailedSuffixReturnedStationaryActuallyFindsArithmeticLow F guide c entry A1 c.headB Bc ALo atA rfl span u up high rightChart ruler
    ownsA ownsB park corridor arith
  refine ⟨found,?_⟩
  let rightTicks := ((Bc-1)-c.headB).toNat+1
  have cast1 : Int.ofNat ((Bc-1)-c.headB).toNat=(Bc-1)-c.headB :=
    Int.toNat_of_nonneg (by omega)
  have rightCast : Int.ofNat rightTicks=Int.ofNat ((Bc-1)-c.headB).toNat+1 :=
    (Int.ofNat_add_ofNat _ 1).symm
  have mulEq : (n+2)*m=n*m+2*m := by rw [Nat.add_mul]
  have mulCast : Int.ofNat ((n+2)*m)=Int.ofNat (n*m)+Int.ofNat (2*m) := by
    rw [mulEq]
    exact (Int.ofNat_add_ofNat _ _).symm
  have reserve : Int.ofNat (2*m+1)≤Int.ofNat (6*m) := Int.ofNat_le.mpr (by omega)
  have reserveCast : Int.ofNat (2*m+1)=Int.ofNat (2*m)+1 := (Int.ofNat_add_ofNat _ 1).symm
  rw [reserveCast] at reserve
  have rightBound : rightTicks+1≤n*m := by
    apply Int.ofNat_le.mp
    change Int.ofNat (rightTicks+1)≤Int.ofNat (n*m)
    have billCast : Int.ofNat (rightTicks+1)=Int.ofNat rightTicks+1 :=
      (Int.ofNat_add_ofNat _ 1).symm
    rw [billCast,rightCast,cast1,atB,layout,mulCast]
    omega
  have lowEq : (Bc-1)-1-ALo=Int.ofNat (u-1) := by omega
  have lowTicks : ((Bc-1)-1-ALo).toNat+1=u := by
    rw [lowEq]
    change u-1+1=u
    omega
  have bill : paid=rightTicks+1+u := by
    dsimp only [paid,rightTicks]
    rw [show 1+((Bc-1)-1-ALo).toNat+1=1+u by omega]
    omega
  have cap : (n+5)*m=n*m+5*m := by rw [Nat.add_mul]
  rw [bill,cap]
  omega


end TwoTapes.Physical.Preparation
