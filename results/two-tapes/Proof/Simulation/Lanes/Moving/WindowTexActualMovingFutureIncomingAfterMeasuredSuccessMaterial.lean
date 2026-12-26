module
public import WindowTexActualSuccessfulShiftReachesNextChartMaterial
public import WindowTexActualVirtualRunSavedSuffixLocalityMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual still-unvisited ordinary moving slots contain their next incoming
symbols from the physically broadcast stationary suffix, at the real current
signed center plus the distance of the remaining slot index. The final slot
has no saved incoming strip. -/
def TexActualMovingFutureIncomingMaterial {p a k g:Nat} (hp:0<p) (E:Fin p≃TexOriginalLogicalRecord k g)
    (A1:Int) (K m slots j:Nat) (center:Fin k→Int) (sign:Fin k→Bool) (used:Fin k→Nat)
    (filler:Fin g) (v:TexActualVirtualRecordMaterial k g) (tape:Int→Fin (TexActualSuccessShiftA p a)) : Prop :=
  ∀ d, j+d+1<slots → ∀ l:Fin k,∀ i<m,
    texEpochIncomingSlotDatum hp E (tape (A1+Int.ofNat ((j+d)*(K*m))+Int.ofNat i)) l=
      if i<used l then (v.data l (texActualSignedWindowColumnMaterial center sign m (6*m+1+d*used l+i) l),true)
      else (filler,false)

/-- The actual successful shift and actual child run preserve the causal future
incoming chart. The new center is exactly the actual measured shift; future
unvisited A payloads are held by the physical measured exterior. The logical
suffix is outside the true child's head envelope. No next symbol or head is
independently selected. -/
theorem texActualMovingFutureIncomingAfterMeasuredSuccessMaterial {p a k g:Nat}
    (hp:0<p) (E:Fin p≃TexOriginalLogicalRecord k g)
    (A1:Int) (K m slots j:Nat) (center:Fin k→Int) (sign:Fin k→Bool) (used:Fin k→Nat)
    (filler:Fin g) (entry out:TexActualVirtualRecordMaterial k g)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor:Nat) (rows:List (Fin k→Fin g))
    (actual:texActualVirtualRun source m cursor entry=some (out,rows))
    (oldFit:∀ l,center l-Int.ofNat m≤entry.head l∧entry.head l≤center l+Int.ofNat m)
    (before after:Int→Fin (TexActualSuccessShiftA p a))
    (invariant:TexActualMovingFutureIncomingMaterial hp E A1 K m slots j center sign used filler entry before)
    (custody:∀ d,(j+1)+d+1<slots → ∀ l i,i<m →
      texEpochIncomingSlotDatum hp E (after (A1+Int.ofNat (((j+1)+d)*(K*m))+Int.ofNat i)) l=
      texEpochIncomingSlotDatum hp E (before (A1+Int.ofNat (((j+1)+d)*(K*m))+Int.ofNat i)) l) :
    TexActualMovingFutureIncomingMaterial hp E A1 K m slots (j+1)
      (texActualSignedShiftedCenterMaterial center sign used) sign used filler out after :=by
  unfold TexActualMovingFutureIncomingMaterial at invariant ⊢
  intro d hd l i hi
  rw [custody d hd l i hi]
  have date:j+(d+1)=j+1+d:=by omega
  have old:=invariant (d+1) (by omega) l i hi
  rw [date] at old
  rw [old]
  by_cases active:i<used l
  · rw [ite_eq_left active,ite_eq_left active,texActualSuccessfulShiftCoordinateMaterial center sign used m (6*m+1+d*used l+i) l]
    have index:used l+(6*m+1+d*used l+i)=6*m+1+(d+1)*used l+i:=by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    rw [index]
    have held:=texActualVirtualRunOldWindowSavedSuffixData source m cursor ((d+1)*used l+i) entry out rows actual center sign l (oldFit l)
    have addr:6*m+1+((d+1)*used l+i)=6*m+1+(d+1)*used l+i:=by omega
    rw [addr] at held
    exact congrArg (fun z=> (z,true)) held.symm
  · rw [ite_eq_right active,ite_eq_right active]

end TwoTapes.Physical.Preparation
