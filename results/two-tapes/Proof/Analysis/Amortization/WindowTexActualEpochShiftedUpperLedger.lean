module
public import OriginalPaperBaseTwoLogScalars
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.TrailingInput

/-- Exact original shifted nested-log denominator comparison needed
for the normalized dyadic upper ledger. The lower ledger uses the
opposite inequality; this proves the missing upper direction. -/
theorem texEpochActualShiftedLogUpperRatio (U : Nat) (large : 4≤U) :
    let s := U.log2
    let h := Nat.log 2 s
    let L := originalPaperRealBaseTwoLog
    let numerator := L ((U:ℝ)+2)
    let denominator := L (L ((U:ℝ)+4))
    0<(h:ℝ) ∧ 0<denominator ∧ (s:ℝ)≤numerator ∧
      denominator≤3*(h:ℝ) ∧ (h:ℝ)≤(s:ℝ) := by
  intro s h L numerator denominator
  have up : 0<U := by omega
  have s2 : 2≤s := (Nat.le_log2 (by omega : U≠0)).2 (by omega)
  have sp : 0<s := by omega
  have hEq : h=s.log2 := Nat.log2_eq_log_two.symm
  have h1 : 1≤h := by
    rw [hEq]
    exact (Nat.le_log2 (by omega : s≠0)).2 (by omega)
  have hs : h≤s := by rw [hEq]; exact Nat.log2_le_self s
  have lo : 2^s≤U := Nat.log2_self_le (by omega : U≠0)
  have hi : U<2^(s+1) := Nat.lt_log2_self
  have hsPow : 8≤2^(s+1) := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 3≤s+1)
  have uPow : U+4≤2^(s+2) := by
    rw [show s+2=(s+1)+1 by omega,Nat.pow_succ]
    omega
  have sh : s<2^(h+1) := by rw [hEq]; exact Nat.lt_log2_self
  have hhPow : 4≤2^(h+1) := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 2≤h+1)
  have sPow : s+2≤2^(h+2) := by
    rw [show h+2=(h+1)+1 by omega,Nat.pow_succ]
    omega
  have loR : (2:ℝ)^s≤(U:ℝ)+2 := by
    have z : ((2^s:Nat):ℝ)≤((U+2:Nat):ℝ) := Nat.cast_le.mpr (by omega)
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] using z
  have uR : (U:ℝ)+4≤(2:ℝ)^(s+2) := by
    have z : ((U+4:Nat):ℝ)≤((2^(s+2):Nat):ℝ) := Nat.cast_le.mpr uPow
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] using z
  have sR : (s:ℝ)+2≤(2:ℝ)^(h+2) := by
    have z : ((s+2:Nat):ℝ)≤((2^(h+2):Nat):ℝ) := Nat.cast_le.mpr sPow
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] using z
  have twoLog : L 2=1 := by simpa [L] using original_paper_base_two_log_pow 1
  have oneLog : L 1=0 := by simpa [L] using original_paper_base_two_log_pow 0
  have uPos : (0:ℝ)<U := Nat.cast_pos.mpr up
  have inner : 1<L ((U:ℝ)+4) := by
    rw [←twoLog]
    exact original_paper_base_two_log_strict zero_lt_two (by linarith)
  have innerPos : 0<L ((U:ℝ)+4) := lt_trans zero_lt_one inner
  have denPos : 0<denominator := by
    change 0<L (L ((U:ℝ)+4))
    rw [←oneLog]
    exact original_paper_base_two_log_strict zero_lt_one inner
  have numLo : (s:ℝ)≤numerator := by
    have z := original_paper_base_two_log_mono (pow_pos (zero_lt_two : (0:ℝ)<2) s) loR
    rw [original_paper_base_two_log_pow] at z
    exact z
  have innerHi : L ((U:ℝ)+4)≤(s:ℝ)+2 := by
    have z := original_paper_base_two_log_mono (by linarith : (0:ℝ)<(U:ℝ)+4) uR
    rw [original_paper_base_two_log_pow] at z
    simpa only [Nat.cast_add,Nat.cast_ofNat] using z
  have outerHi : L ((s:ℝ)+2)≤(h:ℝ)+2 := by
    have spR : (0:ℝ)<s := Nat.cast_pos.mpr sp
    have z := original_paper_base_two_log_mono (by linarith : (0:ℝ)<(s:ℝ)+2) sR
    rw [original_paper_base_two_log_pow] at z
    simpa only [Nat.cast_add,Nat.cast_ofNat] using z
  have denHi : denominator≤(h:ℝ)+2 := by
    exact le_trans (original_paper_base_two_log_mono innerPos innerHi) outerHi
  have h1R : (1:ℝ)≤h := Nat.one_le_cast.mpr h1
  exact ⟨by linarith,denPos,numLo,by linarith,Nat.cast_le.mpr hs⟩

/-- Transfer the exact normalized real dyadic ledger to the literal
paper rate including both shifts. Here cost and early are the
same actual chronological epoch sum and its genuinely bounded
early part; no replacement by a distinct execution. -/
theorem texEpochNormalizedLedgerToRealRate (U : Nat) (large : 4≤U)
    (cost early A : ℝ) (hA : 0≤A)
    (ledger : (Nat.log 2 U.log2:ℝ)*cost≤
      (Nat.log 2 U.log2:ℝ)*early+A*(U:ℝ)*(U.log2:ℝ)) :
    cost≤early+3*A*originalPaperRealRoundRate (U:ℝ) := by
  let s := U.log2
  let h := Nat.log 2 s
  let L := originalPaperRealBaseTwoLog
  let n := L ((U:ℝ)+2)
  let d := L (L ((U:ℝ)+4))
  obtain ⟨hp,dp,num,den,_hs⟩ := texEpochActualShiftedLogUpperRatio U large
  have Upos : (0:ℝ)<U := Nat.cast_pos.mpr (by omega)
  have z : cost-early≤A*(U:ℝ)*(s:ℝ)/(h:ℝ) := by
    apply (le_div_iff₀ hp).2
    change (h:ℝ)*cost≤(h:ℝ)*early+A*(U:ℝ)*(s:ℝ) at ledger
    calc
      (cost-early)*(h:ℝ)=(h:ℝ)*cost-(h:ℝ)*early := by ring
      _≤A*(U:ℝ)*(s:ℝ) := by linarith
  have scale : A*(U:ℝ)*(s:ℝ)/(h:ℝ)≤3*A*(U:ℝ)*n/d := by
    apply (div_le_div_iff₀ hp dp).2
    calc
      A*(U:ℝ)*(s:ℝ)*d ≤ A*(U:ℝ)*(s:ℝ)*(3*(h:ℝ)) :=
        mul_le_mul_of_nonneg_left den (mul_nonneg (mul_nonneg hA Upos.le) (Nat.cast_nonneg _))
      _ = (3*A*(U:ℝ)*(h:ℝ))*(s:ℝ) := by ring
      _ ≤ (3*A*(U:ℝ)*(h:ℝ))*n :=
        mul_le_mul_of_nonneg_left num (mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0:ℝ)≤3) hA) Upos.le) hp.le)
      _ = 3*A*(U:ℝ)*n*(h:ℝ) := by ring
  have rateEq : 3*A*(U:ℝ)*n/d=3*A*originalPaperRealRoundRate (U:ℝ) := by
    rw [original_paper_real_round_rate_unfold]
    change 3*A*(U:ℝ)*n/d=3*A*((U:ℝ)*n/d)
    ring
  rw [rateEq] at scale
  linarith

/-- The literal shifted rate grows at least linearly up to factor 3;
the fixed finite early-epoch charge can therefore be absorbed in the
same big-O constant, not hidden by changing the rate convention. -/
theorem texEpochRealRateAbsorbsEarly (U : Nat) (large : 4≤U) :
    (U:ℝ)≤3*originalPaperRealRoundRate (U:ℝ) := by
  let s := U.log2
  let h := Nat.log 2 s
  let L := originalPaperRealBaseTwoLog
  let n := L ((U:ℝ)+2)
  let d := L (L ((U:ℝ)+4))
  obtain ⟨_,dp,num,den,hs⟩ := texEpochActualShiftedLogUpperRatio U large
  have Upos : (0:ℝ)<U := Nat.cast_pos.mpr (by omega)
  rw [original_paper_real_round_rate_unfold]
  change (U:ℝ)≤3*((U:ℝ)*n/d)
  rw [←mul_div_assoc]
  apply (le_div_iff₀ dp).2
  have dh : d≤3*n := by linarith
  calc
    (U:ℝ)*d≤(U:ℝ)*(3*n) := mul_le_mul_of_nonneg_left dh Upos.le
    _ = 3*((U:ℝ)*n) := by ring

end TwoTapes.TrailingInput
