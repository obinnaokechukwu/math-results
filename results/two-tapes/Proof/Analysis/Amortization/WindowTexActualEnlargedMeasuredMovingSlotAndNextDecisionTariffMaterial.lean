module
public import WindowTexActualEnlargedMeasuredMovingSlotTariffMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Price an actual ordinary moving slot that also executes the one next decision bank after its successful 49-mode continuation. The previous slot initial decision is not paid again. The measured next decision clock fits the slack in the same original moving coefficient; no ending tail is included here. Set nextDecisionPaid=0 on the actual detector-failure/true-last branch. -/
theorem texActualEnlargedMeasuredMovingSlotAndNextDecisionTariffMaterial
    (k K blocks m savePaid incomingPaid entryPaid returnPaid fitPaid shiftPaid continuationPaid nextDecisionPaid:Nat)
    (mp:0<m)
    (saveCap:savePaid≤k*(6*m+3))
    (incomingCap:incomingPaid≤k*(44*m+2*k+10))
    (entryCap:entryPaid≤(blocks+24)*m)
    (returnCap:returnPaid≤(2*K+blocks+45)*m+4+k*(26*m+2*k+8)+(2*blocks+3)*m)
    (fitCap:fitPaid≤k*(40*m))
    (shiftCap:shiftPaid≤k*((2*blocks+82)*m))
    (continuationCap:continuationPaid≤(2*blocks+K+28)*m)
    (decisionCap:nextDecisionPaid≤(2*blocks+3)*m) :
    savePaid+incomingPaid+entryPaid+2+returnPaid+fitPaid+shiftPaid+continuationPaid+nextDecisionPaid≤
      (8*blocks+3*K+122+k*(221+2*blocks+4*k))*m  := by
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
  have bound:savePaid+incomingPaid+entryPaid+2+returnPaid+fitPaid+shiftPaid+continuationPaid+nextDecisionPaid≤
    k*(9*m)+k*((54+2*k)*m)+(blocks+24)*m+2*m+((2*K+3*blocks+52)*m+k*((34+2*k)*m))+k*(40*m)+k*((2*blocks+82)*m)+(2*blocks+K+28)*m+(2*blocks+3)*m:=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add save incoming) entryCap) seam) ret) fitCap) shiftCap) continuationCap) decisionCap
  have coeff:(8*blocks+3*K+109+k*(219+2*blocks+4*k))*m≤(8*blocks+3*K+122+k*(221+2*blocks+4*k))*m:=by
    apply Nat.mul_le_mul_right m
    have row:k*(219+2*blocks+4*k)≤k*(221+2*blocks+4*k):=Nat.mul_le_mul_left k (by omega)
    omega
  exact bound.trans (by
    calc
      _=(8*blocks+3*K+109+k*(219+2*blocks+4*k))*m:=by ring
      _≤_:=coeff)

end TwoTapes.Physical.Preparation
