module
public import SharpSparseBases.WeightedUniformSource

@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic

noncomputable def stepCoeff (d:ℕ) (ε η:ℝ) :=
  (1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)+η

theorem stepCoeff_limit (d:ℕ) :
    Tendsto (fun ε:ℝ=>stepCoeff d ε ε) (𝓝[>] 0) (𝓝 (((d+2:ℕ):ℝ)/(d+1:ℕ))) := by
  have ht : Tendsto (fun ε:ℝ=>ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hplus := (tendsto_const_nhds (x:=(1:ℝ))).add ht
  have hminus := (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  have hd := (hplus.pow 2).div (hminus.pow 2) (by norm_num)
  have hh := (((hd.mul_const (((d+2:ℕ):ℝ))).div_const ((d+1:ℕ):ℝ)).add ht)
  simpa [stepCoeff] using hh

theorem stepCoeff_choose (d:ℕ) {ζ:ℝ} (hζ:0<ζ) :
    ∃ ε:ℝ,0<ε ∧ ε<1/4 ∧ stepCoeff d ε ε<(1+ζ/2)*((d+2:ℕ):ℝ)/(d+1:ℕ) := by
  have hbase : 0<((d+2:ℕ):ℝ)/(d+1:ℕ) := by positivity
  have hlt : ((d+2:ℕ):ℝ)/(d+1:ℕ)<(1+ζ/2)*((d+2:ℕ):ℝ)/(d+1:ℕ) := by
    rw [mul_div_assoc]
    nlinarith
  have hh := (stepCoeff_limit d).eventually (gt_mem_nhds hlt)
  have hpos : ∀ᶠ x:ℝ in 𝓝[>] 0,0<x := self_mem_nhdsWithin
  have hsmall : ∀ᶠ x:ℝ in 𝓝[>] 0,x<1/4 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  exact (hh.and (hpos.and hsmall)).exists.imp (fun x h=>⟨h.2.1,h.2.2,h.1⟩)

namespace Parameters
variable {d:ℕ} (P:Parameters d)

theorem total_charge_leading (Amax:ℕ→ℝ) (H:P.FixedRange Amax)
    {ζ ε:ℝ} (hζ:0<ζ) (_hε:0<ε) (_hε':ε<1/4)
    (hc:stepCoeff d ε ε<(1+ζ/2)*((d+2:ℕ):ℝ)/(d+1:ℕ)) :
    ∀ᶠ n in atTop,
      (d+2:ℕ)*P.m n/(P.L n)^2+stepCoeff d ε ε*P.m n*(P.J n+(d+2:ℕ))/P.L n
        ≤(1+ζ)*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.m n*P.J n/P.L n := by
  let c := stepCoeff d ε ε
  have hL := Real.tendsto_log_atTop.comp H.N_top
  have hJ := H.J_top
  have hjinv : Tendsto (fun n=>1/P.J n) atTop (𝓝 0) := by
    simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hJ
  have hlinv : Tendsto (fun n=>1/P.L n) atTop (𝓝 0) := by
    change Tendsto (fun n=>1/Real.log (P.N n)) atTop (𝓝 0)
    simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hL
  have hterm := ((hlinv.mul hjinv).const_mul ((d+2:ℕ):ℝ)).add
    (((tendsto_const_nhds (x:=(1:ℝ))).add (hjinv.const_mul ((d+2:ℕ):ℝ))).const_mul c)
  have hlim : Tendsto (fun n=>((d+2:ℕ):ℝ)/(P.L n*P.J n)+c*(1+((d+2:ℕ):ℝ)/P.J n)) atTop (𝓝 c) := by
    apply (show Tendsto (fun n=>((d+2:ℕ):ℝ)*(1/P.L n*(1/P.J n))+c*(1+((d+2:ℕ):ℝ)*(1/P.J n))) atTop (𝓝 c) by simpa using hterm).congr
    intro n;ring
  have hlt : c<(1+ζ)*((d+2:ℕ):ℝ)/(d+1:ℕ) := by
    refine hc.trans ?_
    rw [mul_div_assoc,mul_div_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  filter_upwards [hlim.eventually (gt_mem_nhds hlt),H.m_pos,H.J_top.eventually_gt_atTop 0,H.N_top.eventually_gt_atTop 1] with n h hn hm hN
  have hLp : 0<P.L n := Real.log_pos hN
  have hh:=mul_le_mul_of_nonneg_right h.le (show 0≤P.m n*P.J n/P.L n by positivity)
  convert hh using 1 <;> field_simp [hm.ne',hLp.ne'] ; ring

end Parameters
end SharpSparseBases.WeightedAsymptotic
