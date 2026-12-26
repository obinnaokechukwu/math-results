module

public import Init.Data.Nat.Lemmas
import Lean.Elab.Tactic.Omega

public section
namespace TwoTapes.TrailingInput

/-- Every field concerns the literal internal T, outer U=T+1,
and the two exact natural log2 values in the checked rational rate. -/
structure OriginalPaperNaturalLogEnvelope (T : Nat) : Prop where
  time_pos : 0 < T
  inner_two : 2 ≤ T.log2
  inner_pos : 0 < T.log2
  outer_pos : 0 < T.log2.log2
  time_width : T+1 ≤ 2*T
  numerator_one : 1 ≤ T+1+2
  numerator_dyadic : T+1+2 < 2^(T.log2+2)
  dyadic_width : T.log2+2 ≤ 2*(T.log2+1)
  denominator_shift : T ≤ T+1+4

theorem original_paper_log2_nat_power_bounds (n : Nat) (positive : 0<n) :
    2^n.log2 ≤ n ∧ n < 2^(n.log2+1) :=
  ⟨Nat.log2_self_le (Nat.ne_of_gt positive),Nat.lt_log2_self⟩

theorem original_paper_natural_log_envelope (T : Nat) (large : 4≤T) :
    OriginalPaperNaturalLogEnvelope T := by
  have tp : 0<T := by omega
  have L2 : 2≤T.log2 :=
    (Nat.le_log2 (Nat.ne_of_gt tp)).2 (show (2 : Nat)^2≤T from large)
  have Lp : 0<T.log2 := by omega
  have E1 : 1≤T.log2.log2 :=
    (Nat.le_log2 (Nat.ne_of_gt Lp)).2 (show (2 : Nat)^1≤T.log2 from L2)
  have step : 2*T < 2*(2^(T.log2+1)) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n := T)) (by decide)
  have next : 2*(2^(T.log2+1))=2^(T.log2+2) :=
    (Nat.pow_succ' (m := 2) (n := T.log2+1)).symm
  have bump : T+1+2 < 2^(T.log2+2) := by
    calc
      T+1+2 ≤ 2*T := by omega
      _ < 2*(2^(T.log2+1)) := step
      _ = 2^(T.log2+2) := next
  exact ⟨tp,L2,Lp,(by omega),(by omega),(by omega),bump,(by omega),(by omega)⟩

/-- Reindex the paper's outer demand exactly, with a single extra final
round. The two model-specific lower cutoffs stay fixed. -/
theorem original_paper_external_log_horizon (cutOff large U : Nat)
    (ready : max 4 (max cutOff large)+1 ≤ U) :
    ∃ T, U=T+1 ∧ 4≤T ∧ cutOff≤T ∧ large≤T := by
  let T := U-1
  have ps : 1≤U := by omega
  have eq : T+1=U := Nat.sub_add_cancel ps
  have a : 4≤max 4 (max cutOff large) := Nat.le_max_left _ _
  have d : max cutOff large≤max 4 (max cutOff large) := Nat.le_max_right _ _
  have b : cutOff≤max cutOff large := Nat.le_max_left _ _
  have c : large≤max cutOff large := Nat.le_max_right _ _
  have h : max 4 (max cutOff large)≤T := by omega
  exact ⟨T,eq.symm,Nat.le_trans a h,
    Nat.le_trans b (Nat.le_trans d h),Nat.le_trans c (Nat.le_trans d h)⟩

/-- Exact positive factor of the rational rate, with the literal
checked ledger coefficient expanded. The model paper instantiates
g=psiDen+3 or with its actual positive confidence exponent. -/
theorem original_paper_real_log_ledger_factor_pos (p β g : Nat) (hg : 1≤g) :
    0 < ((32*(2*p+4)) *
      (4*(2*(2^g-1))*(2+((4*(512*(2^g)^2))*(p*β+1))*p))) := by
  have powLower : (2 : Nat)^1≤(2 : Nat)^g :=
    Nat.pow_le_pow_right (by decide : 0<(2 : Nat)) hg
  have countPos : 0<(2 : Nat)^g-1 := by omega
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
    (Nat.mul_pos
      (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) countPos))
      (by omega))

end TwoTapes.TrailingInput
