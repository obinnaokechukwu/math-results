module
public import Erdos1189.IntegralGrowth

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

theorem loglog_div_log_tendsto :
    Tendsto (fun k:ℕ=>Real.log (Real.log (k:ℝ))/Real.log (k:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x:ℝ=>Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

end Erdos1189
