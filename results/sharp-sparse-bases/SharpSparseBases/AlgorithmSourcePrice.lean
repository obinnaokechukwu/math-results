module
public import SharpSparseBases.AlgorithmSourceCandidate
public import SharpSparseBases.WeightedOrdinaryBox
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
open Filter Topology
open WeightedAsymptotic WeightedAsymptotic.Parameters
variable {d R N C:ℕ} {Z:Fin d→Type}

theorem source_trial_price (P:Parameters d) (ε η:ℝ) (n:ℕ)
    (hε:ε<1) (hη:0<η) (hk:0<P.k ε n) (hr:0<P.r n)
    (hP:0<P.loss n) (hL:0<P.L n) (hJ:0<P.J n) (hstep:P.J n≤P.stepLog n)
    (hW:∀i,0<P.W i n)
    (hrowprice:1/((1-ε)*P.g n*(P.k ε n:ℝ))≤
      (1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.stepLog n/P.L n)
    (hlistprice:((d+1:ℕ):ℝ)*P.r n/(P.L n*(P.loss n)^4)≤
      η*P.J n/P.L n*(ε^2*P.r n/(128*(P.loss n)^2)))
    (trial:Trial (Fin C) (GridBox R N Z))
    (hcov:ε^2*P.r n/(128*(P.loss n)^2)≤trial.marks.card)
    (hrows:(trial.box.rows.card:ℝ)*((1-ε)*P.g n*(P.k ε n:ℝ))≤trial.marks.card)
    (hcost:(trial.cost:ℝ)≤trial.box.rows.card+
      (∑i:Fin d,P.W i.castSucc n*P.b i.castSucc n)+P.W (Fin.last d) n*P.b (Fin.last d) n) :
    (trial.cost:ℝ)≤(trial.marks.card:ℝ)*
      (((1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)+η)*P.stepLog n/P.L n) := by
  have hg:0<P.g n:=by unfold Parameters.g;positivity
  have hp:0<(1-ε)*P.g n*(P.k ε n:ℝ):=by positivity
  have hrow : (trial.box.rows.card:ℝ)≤(1/((1-ε)*P.g n*(P.k ε n:ℝ)))*trial.marks.card := by
    have hh := (le_div_iff₀ hp).mpr hrows
    convert hh using 1
    ring
  have hrow' := hrow.trans (mul_le_mul_of_nonneg_right hrowprice (Nat.cast_nonneg trial.marks.card))
  have hlists := P.actual_list_price n hL hr hP hW
  have hlist' := (hlists.trans hlistprice).trans
    (mul_le_mul_of_nonneg_left hcov (show 0≤η*P.J n/P.L n by positivity))
  have hlist'' := hlist'.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hη.le) hL.le) (Nat.cast_nonneg trial.marks.card))
  refine hcost.trans ?_
  calc
    _ ≤ ((1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.stepLog n/P.L n)*trial.marks.card+
      η*P.stepLog n/P.L n*trial.marks.card := by linarith only [hrow',hlist'']
    _ = _ := by ring

theorem source_trial_list_price_eventual (P:Parameters d) (H:P.InRange) {ε η:ℝ}
    (hε:0<ε) (hη:0<η) :
    ∀ᶠ n in atTop,((d+1:ℕ):ℝ)*P.r n/(P.L n*(P.loss n)^4)≤
      η*P.J n/P.L n*(ε^2*P.r n/(128*(P.loss n)^2)) := by
  have hh:=P.list_price_eventual H hε (show 0<η/4 by positivity)
  filter_upwards [hh] with n hn
  convert hn using 1
  ring

end SharpSparseBases.Algorithm
