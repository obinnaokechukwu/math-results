module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators Topology

/-- The fixed number of types/slots and the logarithmically many
restricted prime choices contribute only a subpolynomial factor. -/
theorem construction_polylog_absorb (C:ℝ) (hC:0≤C) (k:ℕ)
    (ε:ℝ) (hε:0<ε) :
    ∀ᶠ x:ℝ in atTop,C*(1+Real.log x)^k<x^ε := by
  have hlim:Tendsto (fun x:ℝ=>Real.log x^(k:ℝ)/x^ε) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).tendsto_div_nhds_zero
  have hlim':Tendsto (fun x:ℝ=>(C*(2:ℝ)^k)*(Real.log x^(k:ℝ)/x^ε)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=C*(2:ℝ)^k)).mul hlim
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hlim'.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx hlog hsmall
  have hxpos:0<x:=by linarith
  have hxp:0<x^ε:=Real.rpow_pos_of_pos hxpos _
  have hpoly:(1+Real.log x)^k≤((2:ℝ)*Real.log x)^k:=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  calc
    _ ≤ C*((2:ℝ)*Real.log x)^k := mul_le_mul_of_nonneg_left hpoly hC
    _ = (C*(2:ℝ)^k)*Real.log x^(k:ℝ) := by rw [mul_pow,Real.rpow_natCast];ring
    _ < _ := by
      have hs:(C*2^k*Real.log x^(k:ℝ))/x^ε<1:=by simpa only [mul_div_assoc] using hsmall
      simpa only [one_mul] using (div_lt_iff₀ hxp).mp hs

/-- Exact strict exceptional-event rate from the manuscript choice
m(μ/2−lam)>6. The conditional moment constant and all fixed polylog
factors are absorbed uniformly before taking the union over ≤x
possible large parts. -/
theorem construction_exception_rate (C:ℝ) (hC:0≤C) (k m:ℕ)
    (μ lam:ℝ) (hgap:6<(m:ℝ)*(μ/2-lam)) :
    ∀ᶠ x:ℝ in atTop,x*(C*(1+Real.log x)^k*x^((m:ℝ)*lam))/(x^(μ/2))^m < x^(-4:ℝ) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    construction_polylog_absorb C hC k 1 (by norm_num)] with x hx hpoly
  have hxpos:0<x:=by linarith
  have hp:0<x^(μ/2):=Real.rpow_pos_of_pos hxpos _
  have hpow:0<x^((m:ℝ)*lam):=Real.rpow_pos_of_pos hxpos _
  calc
    _ ≤ x*(x^(1:ℝ)*x^((m:ℝ)*lam))/(x^(μ/2))^m :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly.le hpow.le) hxpos.le)
        (pow_nonneg hp.le _)
    _ = x^(1:ℝ)*(x^(1:ℝ)*x^((m:ℝ)*lam))/(x^(μ/2))^m := by rw [Real.rpow_one]
    _ = x^((1:ℝ)+(1+(m:ℝ)*lam)-(μ/2)*(m:ℝ)) := by
      rw [←Real.rpow_natCast (x^(μ/2)) m,←Real.rpow_mul hxpos.le,
        ←Real.rpow_add hxpos,←Real.rpow_add hxpos,←Real.rpow_sub hxpos]
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by nlinarith)

/-- Exact fixed-constant rate for the local weighted support estimate
after restoring fixed primes. The bounded reciprocal mass gives a
bounded Euler product, and μ/2 dominates every fixed polylog. -/
theorem construction_free_rate (B C:ℝ) (hB:0≤B) (hC:0≤C) (h:ℕ)
    (μ:ℝ) (hμ:0<μ) :
    ∀ᶠ x:ℝ in atTop,
      (1+B*(1+Real.log x))^h*x^(μ/2)*(C*x^(-μ))*Real.exp C<1 := by
  let K:ℝ:=(B+1)^h*C*Real.exp C
  have hK:0≤K:=by unfold K;positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 0,
    construction_polylog_absorb K hK h (μ/4) (by linarith)] with x hx hlog hpoly
  have hxpos:0<x:=by linarith
  have hu:0<x^(μ/2):=Real.rpow_pos_of_pos hxpos _
  have hv:0<x^(-μ):=Real.rpow_pos_of_pos hxpos _
  have hbase:1+B*(1+Real.log x)≤(B+1)*(1+Real.log x):=by nlinarith
  have hpow: (1+B*(1+Real.log x))^h≤((B+1)*(1+Real.log x))^h:=
    pow_le_pow_left₀ (by positivity) hbase _
  calc
    _ ≤ ((B+1)*(1+Real.log x))^h*x^(μ/2)*(C*x^(-μ))*Real.exp C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow hu.le) (mul_nonneg hC hv.le)) (Real.exp_pos _).le
    _ = (K*(1+Real.log x)^h)*x^(-μ/2) := by
      rw [mul_pow]
      unfold K
      calc
        _ = ((B+1)^h*C*Real.exp C*(1+Real.log x)^h)*(x^(μ/2)*x^(-μ)) := by ring
        _ = _ := by rw [←Real.rpow_add hxpos];congr 1;ring
    _ ≤ x^(μ/4)*x^(-μ/2) := mul_le_mul_of_nonneg_right hpoly.le (by positivity)
    _ = x^(-μ/4) := by rw [←Real.rpow_add hxpos];congr 1;ring
    _ < 1 := by
      rw [←Real.rpow_zero x]
      exact Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)

/-- Literal bounded Euler product used in (avoid). -/
theorem construction_free_product_bound {I:Type*} (F:Finset I) (w:I → ℝ)
    (hw:∀ q∈F,0≤w q) (C:ℝ) (hC:∑ q∈F,w q≤C) :
    ∏ q∈F,(1+w q)≤Real.exp C :=
  ((Finset.prod_le_prod₀ (fun i hi=>add_nonneg zero_le_one (hw i hi))
    (fun i _=>(add_comm 1 (w i)).le.trans (Real.add_one_le_exp _))).trans
      (Real.exp_sum F w).symm.le).trans (Real.exp_le_exp.mpr hC)

end Erdos1189
