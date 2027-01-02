module
public import Erdos1189.CommonLogLimits
public import Erdos1189.SlackAnalytic
public import Erdos1189.RelaxedAsymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

/-- The final assertion of the slack proposition: any near-maximal sequence
has logarithmic slack exponent tending to one. -/
theorem slack_near_maximum (S:ℕ→Finset ℕ)
    (hS:∀ᶠ k in atTop,Irreducible (S k)∧(S k).card=k)
    (hW:Tendsto (fun k:ℕ=>(reciprocalWeight (S k):ℝ)/Real.log (k:ℝ)) atTop (𝓝 (3/2-Real.log 2))) :
    Tendsto (fun k:ℕ=>Real.log ((k-primePowerCost (commonPeriod (S k)):ℕ):ℝ)/Real.log (k:ℝ)) atTop (𝓝 1) := by
  obtain ⟨C,hC,hBound⟩:=slack_reciprocal_uniform
  let c:=1-Real.log 2
  have hc:0<c:=by unfold c;linarith [Real.log_lt_sub_one_of_pos (by norm_num:(0:ℝ)<2) (by norm_num)]
  have hErr : Tendsto (fun k:ℕ=>C*(Real.log (Real.log (k:ℝ))/Real.log (k:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero] using loglog_div_log_tendsto.const_mul C
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hGap:0<c*(1-a):=mul_pos hc (sub_pos.mpr ha)
    have hW' := hW.eventually (lt_mem_nhds (show (3/2-Real.log 2)-c*(1-a)/3<3/2-Real.log 2 by linarith))
    have hE' := hErr.eventually (gt_mem_nhds (show 0<c*(1-a)/3 by linarith))
    filter_upwards [hS,hBound,hW',hE',eventually_ge_atTop (2:ℕ)] with k hs hb hw he hk
    let d:=k-primePowerCost (commonPeriod (S k))
    let L:=Real.log (k:ℝ)
    have hL:0<L:=Real.log_pos (by exact_mod_cast (show 1<k by omega))
    have hB:=hb (S k) hs.1 hs.2
    change (reciprocalWeight (S k):ℝ)≤L/2+c*Real.log (d:ℝ)+C*Real.log L at hB
    have hh:(reciprocalWeight (S k):ℝ)/L≤1/2+c*(Real.log (d:ℝ)/L)+C*(Real.log L/L):=by
      apply (div_le_iff₀ hL).mpr
      field_simp [hL.ne']
      linarith
    change a<Real.log (d:ℝ)/L
    change (3/2-Real.log 2)-c*(1-a)/3<(reciprocalWeight (S k):ℝ)/L at hw
    change C*(Real.log L/L)<c*(1-a)/3 at he
    have hCeq:3/2-Real.log 2=1/2+c:=by unfold c;ring
    rw [hCeq] at hw
    by_contra! hBad
    have hM:=mul_le_mul_of_nonneg_left hBad hc.le
    nlinarith
  · intro a ha
    filter_upwards [hS,eventually_ge_atTop (2:ℕ)] with k hs hk
    let d:=k-primePowerCost (commonPeriod (S k))
    have hCost:=irreducible_primePowerCost (S k) hs.1
    rw [hs.2] at hCost
    have hd:0<d:=by dsimp [d];omega
    have hdk:d≤k:=Nat.sub_le _ _
    have hLog:=Real.log_le_log (show 0<(d:ℝ) by exact_mod_cast hd) (show (d:ℝ)≤k by exact_mod_cast hdk)
    have hL:0<Real.log (k:ℝ):=Real.log_pos (by exact_mod_cast (show 1<k by omega))
    have hOne:Real.log (d:ℝ)/Real.log (k:ℝ)≤1:=by
      apply (div_le_iff₀ hL).mpr
      simpa only [one_mul] using hLog
    exact hOne.trans_lt ha

theorem relaxed_divisor_ratio :
    Tendsto (fun k:ℕ=>(relaxedDivisorValue k:ℝ)/Real.log (k:ℝ)) atTop (𝓝 (3/2-Real.log 2)) := by
  obtain ⟨C,hC,hBound⟩:=relaxed_divisor_asymptotic
  have hLog:Tendsto (fun k:ℕ=>Real.log (k:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hSmall:Tendsto (fun k:ℕ=>C/Real.log (k:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hLog
  have hRem:Tendsto (fun k:ℕ=>((relaxedDivisorValue k:ℝ)-((3/2-Real.log 2)*Real.log (k:ℝ)+Real.log (Real.log (k:ℝ))/2))/Real.log (k:ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds] at hSmall ⊢
    intro ε he
    filter_upwards [hBound,hSmall ε he,eventually_ge_atTop (2:ℕ)] with k hb hs hk
    have hL:0<Real.log (k:ℝ):=Real.log_pos (by exact_mod_cast (show 1<k by omega))
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hL]
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hC hL.le)] at hs
    exact (div_le_div_of_nonneg_right hb hL.le).trans_lt hs
  have hLL:=loglog_div_log_tendsto.div_const 2
  rw [zero_div] at hLL
  have hJoin:= (hRem.add hLL).const_add (3/2-Real.log 2)
  simp only [add_zero] at hJoin
  apply hJoin.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
  have hL:0<Real.log (k:ℝ):=Real.log_pos (by exact_mod_cast (show 1<k by omega))
  field_simp [hL.ne']
  ring

/-- The gap conclusion of Proposition 10.1 follows from the actual reciprocal
main theorem (its normalized maximum). This lemma is a direct limit
comparison and does not posit a second extremum. -/
theorem relaxed_divisor_gap_of_main
    (hR:Tendsto (fun k:ℕ=>(enumeratedR k:ℝ)/Real.log (k:ℝ)) atTop (𝓝 (3/2-Real.log 2))) :
    Tendsto (fun k:ℕ=>((relaxedDivisorValue k:ℝ)-(enumeratedR k:ℝ))/Real.log (k:ℝ)) atTop (𝓝 0) := by
  simpa only [←sub_div,sub_self] using relaxed_divisor_ratio.sub hR

end Erdos1189
