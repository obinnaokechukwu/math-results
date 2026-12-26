module
public import WindowTexActualMovingReturnBodyDecisionCausalMaterial
public import WindowTexActualDetectorToSuccessfulShiftCausalChainMaterial
public import WindowTexActualMovingSuccessContinuationMeasuredMaterial
public import WindowTexActualEnlargedMovingSaverIncomingGrantsMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual measured entry from the W-high pose, including code2 and header branch. -/
theorem texActualEnlargedMovingEntryPaidCapMaterial (blocks m e:Nat)
    (mp:0<m) (eCap:e≤m) (W Bc:Int)
    (layout:Bc=W+Int.ofNat ((blocks+2)*m))
    (wall:W+Int.ofNat (6*m)≤Bc-1) :
    let d:=((Bc-1)-(W+Int.ofNat (6*m))).toNat+1+1
    let readPaid:=d+2+max e 1
    let n:=4*m+1
    let tailPaid:=n+(n+n)+(if e=0 then 0 else 1+e)
    readPaid+tailPaid≤(blocks+24)*m :=by
  intro d readPaid n tailPaid
  have dist:((Bc-1)-(W+Int.ofNat (6*m))).toNat≤(blocks+2)*m:=by
    have cast:0≤(Int.ofNat (6*m):Int):=Int.natCast_nonneg _
    have bound:(Bc-1)-(W+Int.ofNat (6*m))≤Int.ofNat ((blocks+2)*m):=by rw [layout]; omega
    have nn:0≤(Bc-1)-(W+Int.ofNat (6*m)):=by omega
    have castN:Int.ofNat (((Bc-1)-(W+Int.ofNat (6*m))).toNat)=(Bc-1)-(W+Int.ofNat (6*m)):=Int.toNat_of_nonneg nn
    exact Int.ofNat_le.mp (by change Int.ofNat (((Bc-1)-(W+Int.ofNat (6*m))).toNat)≤Int.ofNat ((blocks+2)*m); rw [castN]; exact bound)
  have hMax:max e 1≤m:=max_le eCap (by omega)
  have hTail:(if e=0 then 0 else 1+e)≤1+m:=by
    split <;> omega
  have eq:(blocks+24)*m=(blocks+2)*m+22*m:=by
    rw [show blocks+24=blocks+2+22 by omega,Nat.add_mul]
  dsimp only [readPaid,d,n,tailPaid]
  rw [eq]
  omega

/-- One genuine moving sibling, including the two literal caller ticks,
fits the original moving tariff on its child width. Failure and last
leave unused clocks zero; the separately paid tail is not included here. -/
theorem texActualEnlargedMeasuredMovingSlotTariffMaterial
    (k K blocks m savePaid incomingPaid entryPaid returnPaid fitPaid shiftPaid continuationPaid:Nat)
    (mp:0<m)
    (saveCap:savePaid≤k*(6*m+3))
    (incomingCap:incomingPaid≤k*(44*m+2*k+10))
    (entryCap:entryPaid≤(blocks+24)*m)
    (returnCap:returnPaid≤(2*K+blocks+45)*m+4+k*(26*m+2*k+8)+(2*blocks+3)*m)
    (fitCap:fitPaid≤k*(40*m))
    (shiftCap:shiftPaid≤k*((2*blocks+82)*m))
    (continuationCap:continuationPaid≤(2*blocks+K+28)*m) :
    savePaid+incomingPaid+entryPaid+2+returnPaid+fitPaid+shiftPaid+continuationPaid≤
      (8*blocks+3*K+122+k*(221+2*blocks+4*k))*m :=by
  have save:savePaid≤k*(9*m):=saveCap.trans (Nat.mul_le_mul_left k (by omega))
  have two:2*k≤(2*k)*m:=by
    have h:=Nat.mul_le_mul_left (2*k) (show 1≤m by omega)
    simpa only [Nat.mul_one] using h
  have incoming:incomingPaid≤k*((54+2*k)*m):=by
    apply incomingCap.trans (Nat.mul_le_mul_left k ?_)
    rw [Nat.add_mul]
    omega
  have ret:returnPaid≤(2*K+3*blocks+52)*m+k*((34+2*k)*m):=by
    apply returnCap.trans
    have hk:26*m+2*k+8≤(34+2*k)*m:=by rw [Nat.add_mul]; omega
    have outer:k*(26*m+2*k+8)≤k*((34+2*k)*m):=Nat.mul_le_mul_left k hk
    have eq:(2*K+3*blocks+52)*m=(2*K+blocks+45)*m+(2*blocks+3)*m+4*m:=by ring
    rw [eq]
    omega
  have seam:2≤2*m:=by omega
  have bound:savePaid+incomingPaid+entryPaid+2+returnPaid+fitPaid+shiftPaid+continuationPaid≤
    k*(9*m)+k*((54+2*k)*m)+(blocks+24)*m+2*m+((2*K+3*blocks+52)*m+k*((34+2*k)*m))+k*(40*m)+k*((2*blocks+82)*m)+(2*blocks+K+28)*m:=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add save incoming) entryCap) seam) ret) fitCap) shiftCap) continuationCap
  have coeff:(6*blocks+3*K+106+k*(219+2*blocks+4*k))*m≤(8*blocks+3*K+122+k*(221+2*blocks+4*k))*m:=by
    apply Nat.mul_le_mul_right m
    have row:k*(219+2*blocks+4*k)≤k*(221+2*blocks+4*k):=Nat.mul_le_mul_left k (by omega)
    omega
  exact bound.trans (by
    calc
      _=(6*blocks+3*K+106+k*(219+2*blocks+4*k))*m:=by ring
      _≤_:=coeff)

end TwoTapes.Physical.Preparation
