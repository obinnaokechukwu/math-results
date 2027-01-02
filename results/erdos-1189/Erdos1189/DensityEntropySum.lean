module
public import Erdos1189.DensityBinomialEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset Set
open scoped BigOperators

theorem density_entropy_continuous : Continuous binaryEntropy := by
  unfold binaryEntropy
  have h:Continuous (fun x:ℝ=>1-x):=continuous_const.sub continuous_id
  have hEq: ((-(fun x:ℝ=>x*Real.log x))-(fun x:ℝ=>x*Real.log x) ∘ (fun x:ℝ=>1-x))=
      (fun u:ℝ=>-u*Real.log u-(1-u)*Real.log (1-u)):=by
    funext x
    rw [Pi.sub_apply,Pi.neg_apply,Function.comp_apply,neg_mul]
  rw [←hEq]
  exact Real.continuous_mul_log.neg.sub (Real.continuous_mul_log.comp h)

theorem density_neg_mul_log_bounds {a:ℝ} (ha:0≤a) (ha1:a≤1) :
    0≤-a*Real.log a ∧ -a*Real.log a≤1-a := by
  by_cases hz:a=0
  · subst a;simp
  have hp:0<a:=lt_of_le_of_ne ha (Ne.symm hz)
  have hlog:Real.log a≤0:=Real.log_nonpos ha ha1
  refine ⟨mul_nonneg (by linarith :0≤-Real.log a) ha |>.trans_eq (by ring),?_⟩
  have hh:=mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) ha
  have he:a*(1-a⁻¹)=a-1:=by field_simp [hp.ne']
  rw [he] at hh
  linarith

theorem density_entropy_bounds {a:ℝ} (ha:0≤a) (ha1:a≤1) :0≤binaryEntropy a ∧ binaryEntropy a≤1 := by
  have h1:=density_neg_mul_log_bounds ha ha1
  have h2:=density_neg_mul_log_bounds (show 0≤1-a by linarith) (show 1-a≤1 by linarith)
  unfold binaryEntropy
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

/-- Uniform one-row entropy deviation, with arbitrary small relative
loss. Small tuples are paid by a constant, large tuples by continuity. -/
theorem density_entropy_rounding (ε:ℝ) (hε:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (v u:ℕ) (ξ:ℝ),u≤v→0≤ξ→ξ≤1→
      |(u:ℝ)-ξ*(v:ℝ)|≤1→
      (v:ℝ)*binaryEntropy ξ≤(v:ℝ)*binaryEntropy ((u:ℝ)/v)+ε*(v:ℝ)+C := by
  have hUC:UniformContinuousOn binaryEntropy (Set.Icc 0 1):=
    isCompact_Icc.uniformContinuousOn_of_continuous density_entropy_continuous.continuousOn
  obtain ⟨δ,hδ,hδ'⟩:=Metric.uniformContinuousOn_iff.mp hUC ε hε
  refine ⟨1/δ,by positivity,?_⟩
  intro v u ξ hu hξ hξ1 hRound
  by_cases hv:v=0
  · subst v;simp;positivity
  have hV:0<(v:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hv
  have hUV:0≤(u:ℝ)/v:=by positivity
  have hUV1:(u:ℝ)/v≤1:=(div_le_iff₀ hV).mpr (by rw [one_mul];exact_mod_cast hu)
  by_cases hLarge:1/δ<(v:ℝ)
  · have hx:(1:ℝ)/(v:ℝ)<δ:=(div_lt_iff₀ hV).mpr (by
      have hh:1<(v:ℝ)*δ:=(div_lt_iff₀ hδ).mp hLarge
      linarith)
    have hh:|(u:ℝ)/v-ξ|≤1/v:=by
      rw [show (u:ℝ)/v-ξ=((u:ℝ)-ξ*v)/v from by field_simp,abs_div,abs_of_pos hV]
      exact div_le_div_of_nonneg_right hRound hV.le
    have hp:=hδ' ((u:ℝ)/v) (show (u:ℝ)/v∈Set.Icc 0 1 from ⟨hUV,hUV1⟩)
      ξ (show ξ∈Set.Icc 0 1 from ⟨hξ,hξ1⟩) (show dist ((u:ℝ)/v) ξ<δ by rw [Real.dist_eq];exact hh.trans_lt hx)
    rw [Real.dist_eq] at hp
    have hDiff:binaryEntropy ξ≤binaryEntropy ((u:ℝ)/v)+ε:=by
      have hh: -ε<binaryEntropy ((u:ℝ)/v)-binaryEntropy ξ:=(abs_lt.mp hp).1
      linarith
    have hM:=mul_le_mul_of_nonneg_left hDiff hV.le
    nlinarith [show 0≤1/δ by positivity]
  · have hBound:binaryEntropy ξ≤1:=(density_entropy_bounds hξ hξ1).2
    have hPos:0≤binaryEntropy ((u:ℝ)/v):=(density_entropy_bounds hUV hUV1).1
    have hM:=mul_le_mul_of_nonneg_left hBound hV.le
    nlinarith [le_of_not_gt hLarge,mul_nonneg hV.le hPos,mul_nonneg hε.le hV.le]

/-- Uniform total loss can be bounded by ε times the total optional
capacity plus a constant per actual tuple. This is o(x) when tuple
count is o(x), and avoids any assumed density in individual tuples. -/
theorem density_entropy_sum_lower (ε:ℝ) (hε:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ {ι:Type*} (T:Finset ι) (v u:ι→ℕ) (ξ:ℝ),
      0≤ξ→ξ≤1→(∀ i∈T,u i≤v i)→
      (∀ i∈T,|(u i:ℝ)-ξ*(v i:ℝ)|≤1)→
      (∑ i∈T,(v i:ℝ))*binaryEntropy ξ-
        ε*(∑ i∈T,(v i:ℝ))-C*(T.card:ℝ)≤
        ∑ i∈T,Real.log ((v i).choose (u i):ℝ) := by
  obtain ⟨K,hK,hRound⟩:=density_entropy_rounding (ε/2) (by positivity)
  let δ:=ε/4
  have hδ:0<δ:=by unfold δ;positivity
  let C:=K+2*(δ-Real.log δ)
  have hC:0≤C:=by
    have hh:=Real.log_le_sub_one_of_pos hδ
    unfold C
    linarith
  refine ⟨C,hC,?_⟩
  intro ι T v u ξ hξ hξ1 hUV hR
  have hPoint (i:ι) (hi:i∈T) :
      (v i:ℝ)*binaryEntropy ξ-ε*(v i:ℝ)-C≤Real.log ((v i).choose (u i):ℝ) := by
    have hh:=hRound (v i) (u i) ξ (hUV i hi) hξ hξ1 (hR i hi)
    have hbin:=(density_log_choose_bounds (v i) (u i) (hUV i hi)).1
    have hlog:=Real.log_le_sub_one_of_pos (show 0<δ*((v i:ℝ)+1) by positivity)
    rw [Real.log_mul hδ.ne' (by positivity)] at hlog
    have hlog':2*(1+Real.log ((v i:ℝ)+1))≤(ε/2)*(v i:ℝ)+2*(δ-Real.log δ):=by
      dsimp [δ] at hlog ⊢
      linarith
    unfold C
    linarith
  have hSum:=sum_le_sum (fun i hi=>hPoint i hi)
  rw [sum_sub_distrib,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,nsmul_eq_mul] at hSum
  simpa only [mul_comm (T.card:ℝ) C] using hSum

end Erdos1189
