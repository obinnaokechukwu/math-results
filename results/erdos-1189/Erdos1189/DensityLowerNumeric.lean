module
public import Erdos1189.DensityEntropySum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

/-- Deterministic elimination of the finite synchronized errors. The
physical count supplies M≥∏choose; B and tuple count are literal sums.
There is no convergence premise on the individual tuple capacities. -/
theorem density_lower_numeric (c t a:ℝ) (hc:0<c) (hc1:c≤1) (ht:0<t) (htc:t<c)
    (ha:a<c*binaryEntropy (t/c)) :
    ∃ δ:ℝ,0<δ ∧ ∀ {ι:Type*} (T:Finset ι) (v u:ι→ℕ) (ξ x:ℝ) (k M:ℕ),
      0<x→0≤ξ→ξ≤1→(∀ i∈T,u i≤v i)→(∀ i∈T,|(u i:ℝ)-ξ*(v i:ℝ)|≤1)→
      |(∑ i∈T,(v i:ℝ))/x-c|≤δ→(T.card:ℝ)/x≤δ→
      |(k:ℝ)/x-t|≤δ→|(∑ i∈T,(u i:ℝ))/x-(k:ℝ)/x|≤δ→
      (∏ i∈T,(v i).choose (u i))≤M→a<Real.log (M:ℝ)/x := by
  let g:=c*binaryEntropy (t/c)-a
  have hg:0<g:=by unfold g;linarith
  let ε:=g/8
  have hε:0<ε:=by unfold ε;positivity
  obtain ⟨C,hC,hSum⟩:=density_entropy_sum_lower ε hε
  obtain ⟨η,hη,hCont⟩:=Metric.continuousAt_iff.mp
    (density_entropy_continuous.continuousAt (x:=t/c)) (g/4) (by positivity)
  let δ:=min (min 1 (c*η/8)) (g/(8*(C+1)))
  have hδ:0<δ:=by unfold δ; positivity
  have hδ1:δ≤1:=(min_le_left _ _).trans (min_le_left _ _)
  have hδη:δ≤c*η/8:=(min_le_left _ _).trans (min_le_right _ _)
  have hδg:δ≤g/(8*(C+1)):=min_le_right _ _
  refine ⟨δ,hδ,?_⟩
  intro ι T v u ξ x k M hx hξ hξ1 hUV hR hB hN hK hSize hCount
  let B:ℝ:=∑ i∈T,(v i:ℝ)
  let U:ℝ:=∑ i∈T,(u i:ℝ)
  have hB0:0≤B:=sum_nonneg (fun _ _=>Nat.cast_nonneg _)
  have hB2:B/x≤2:=by
    have hh: B/x-c≤δ:=(abs_le.mp hB).2
    linarith
  have hRsum:|U-ξ*B|≤(T.card:ℝ):=by
    unfold U B
    rw [mul_sum,←sum_sub_distrib]
    calc
      _ ≤ ∑ i∈T,|(u i:ℝ)-ξ*(v i:ℝ)|:=abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i∈T,(1:ℝ):=sum_le_sum hR
      _ = _:=by simp
  have hRx:|U/x-ξ*(B/x)|≤δ:=by
    have he:U/x-ξ*(B/x)=(U-ξ*B)/x:=by ring
    rw [he,abs_div,abs_of_pos hx]
    exact (div_le_div_of_nonneg_right hRsum hx.le).trans hN
  have hDiff:|ξ*(B/x)-t|≤3*δ:=by
    have h1:=abs_le.mp hRx
    have h2:=abs_le.mp hK
    have h3:=abs_le.mp hSize
    apply abs_le.mpr
    constructor <;> linarith
  have hClose:|ξ*c-t|≤4*δ:=by
    have hmul:|ξ*(c-B/x)|≤δ:=by
      rw [abs_mul,abs_of_nonneg hξ,abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right hξ1 (abs_nonneg _)).trans (by simpa using hB)
    have he:ξ*c-t=ξ*(c-B/x)+(ξ*(B/x)-t):=by ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith)
  have hNear:dist ξ (t/c)<η:=by
    rw [Real.dist_eq,show ξ-t/c=(ξ*c-t)/c from by field_simp,abs_div,abs_of_pos hc]
    apply (div_lt_iff₀ hc).mpr
    nlinarith [hClose,hδη,mul_pos hc hη]
  have hCont':|binaryEntropy ξ-binaryEntropy (t/c)|<g/4:=by
    simpa only [Real.dist_eq] using hCont hNear
  have hE:=density_entropy_bounds hξ hξ1
  have hMain:(B/x)*binaryEntropy ξ≥c*binaryEntropy (t/c)-g/4-δ:=by
    have hh:binaryEntropy (t/c)-binaryEntropy ξ≤g/4:=by linarith [(abs_lt.mp hCont').1]
    have hMul:=mul_le_mul_of_nonneg_left hh hc.le
    have hG: c*(g/4)≤g/4:=by nlinarith
    have hB' : c-B/x≤δ:=by linarith [(abs_le.mp hB).1]
    have hBMul:=mul_le_mul_of_nonneg_right hB' hE.1
    have hEE:=mul_le_mul_of_nonneg_left hE.2 hδ.le
    nlinarith
  have hLog:=hSum T v u ξ hξ hξ1 hUV hR
  have hp:0<(∏ i∈T,(v i).choose (u i)):=prod_pos (fun i hi=>Nat.choose_pos (hUV i hi))
  have hLogM:=Real.log_le_log (show 0<((∏ i∈T,(v i).choose (u i)):ℝ) by exact_mod_cast hp)
    (show ((∏ i∈T,(v i).choose (u i)):ℝ)≤(M:ℝ) by exact_mod_cast hCount)
  rw [Real.log_prod (fun i hi=>by exact_mod_cast (Nat.choose_pos (hUV i hi)).ne')] at hLogM
  have hL:(B/x)*binaryEntropy ξ-ε*(B/x)-C*((T.card:ℝ)/x)≤Real.log (M:ℝ)/x:=by
    have hh:(B*binaryEntropy ξ-ε*B-C*(T.card:ℝ))≤Real.log (M:ℝ):=hLog.trans hLogM
    convert div_le_div_of_nonneg_right hh hx.le using 1; ring
  have hErr1:ε*(B/x)≤g/4:=by unfold ε;nlinarith
  have hErr2:C*((T.card:ℝ)/x)+δ≤g/8:=by
    have hm:=mul_le_mul_of_nonneg_left hN hC
    have hh:δ*(8*(C+1))≤g:=(le_div_iff₀ (by positivity)).mp hδg
    nlinarith
  unfold g at *
  linarith

end Erdos1189
