module
public import Erdos1189.IntegralGrowth
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section
namespace Erdos1189
open Filter MeasureTheory intervalIntegral Asymptotics
open scoped Topology

noncomputable def primeCountStep (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
noncomputable def weightedPrimeSum (x : ℝ) : ℝ := ∑ p∈Nat.primesLE ⌊x⌋₊,((p:ℝ)-1)
noncomputable def weightedPrimeScale (x : ℝ) : ℝ := x^2/(2*Real.log x)
noncomputable def weightedPrimeDerivative (x : ℝ) : ℝ := x/Real.log x-x/(2*(Real.log x)^2)

theorem primeCountStep_mono : Monotone primeCountStep := by
  intro a b h
  unfold primeCountStep
  exact_mod_cast Nat.monotone_primeCounting (Nat.floor_le_floor h)

theorem primeCountStep_ratio : Tendsto (fun x=>primeCountStep x/(x/Real.log x)) atTop (𝓝 1) := by
  apply (isEquivalent_iff_tendsto_one ?_).mp Nat.isEquivalent_primeCounting
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  exact div_ne_zero (by linarith) (Real.log_pos hx).ne'

theorem weightedPrimeScale_atTop : Tendsto weightedPrimeScale atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (max (2:ℝ) (2*b))] with x hx
  have hx2 : 2≤x := (le_max_left _ _).trans hx
  have hxB : 2*b≤x:=(le_max_right _ _).trans hx
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos (by linarith)
  have hlog : Real.log x≤x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hhalf : x/2≤weightedPrimeScale x := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hl)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog hx0.le]
  exact (show b≤x/2 by linarith).trans hhalf

theorem weightedPrimeScale_hasDerivAt (x : ℝ) (hx:2≤x) :
    HasDerivAt weightedPrimeScale (weightedPrimeDerivative x) x := by
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos (by linarith)
  have h1 : HasDerivAt (fun t:ℝ=>t^2) (2*x) x := by
    change HasDerivAt ((id : ℝ→ℝ)^2) (2*x) x
    simpa [id_eq] using (hasDerivAt_id x).pow 2
  have h2 : HasDerivAt (fun t:ℝ=>2*Real.log t) (2*x⁻¹) x :=
    (Real.hasDerivAt_log hx0.ne').const_mul 2
  unfold weightedPrimeScale
  convert h1.div h2 (mul_ne_zero (by norm_num) hl.ne') using 1
  unfold weightedPrimeDerivative
  field_simp [hl.ne',hx0.ne']

theorem weightedPrimeDerivative_pos : ∀ᶠ x in atTop,0<weightedPrimeDerivative x := by
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
  have hx0:0<x:=(Real.exp_pos 1).trans hx
  have hl:1<Real.log x:=by rw [←Real.log_exp 1]; exact Real.strictMonoOn_log (Real.exp_pos _) hx0 hx
  unfold weightedPrimeDerivative
  have he : x/Real.log x-x/(2*(Real.log x)^2)=(x/Real.log x)*(1-1/(2*Real.log x)) := by
    field_simp [hl.ne']
  rw [he]
  apply mul_pos (div_pos hx0 (by linarith))
  apply sub_pos.mpr
  exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

theorem weightedPrimeDerivative_ratio : Tendsto (fun x=>weightedPrimeDerivative x/(x/Real.log x)) atTop (𝓝 1) := by
  have h : Tendsto (fun x:ℝ=>1/(2*Real.log x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.const_mul_atTop (by norm_num))
  have h' : Tendsto (fun x:ℝ=>1-1/(2*Real.log x)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos (by linarith)
  unfold weightedPrimeDerivative
  field_simp [hx0.ne',hl.ne']

theorem primeCountStep_derivative_ratio : Tendsto (fun x=>primeCountStep x/weightedPrimeDerivative x) atTop (𝓝 1) := by
  have h := primeCountStep_ratio.div weightedPrimeDerivative_ratio (by norm_num: (1:ℝ)≠0)
  rw [div_self (by norm_num : (1:ℝ)≠0)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ),weightedPrimeDerivative_pos] with x hx hd
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos (by linarith)
  change (primeCountStep x/(x/Real.log x))/(weightedPrimeDerivative x/(x/Real.log x))=primeCountStep x/weightedPrimeDerivative x
  field_simp [hx0.ne',hl.ne',hd.ne']

theorem primeCountStep_integral_ratio : Tendsto (fun x=>(∫ t in 2..x,primeCountStep t)/weightedPrimeScale x) atTop (𝓝 1) := by
  apply integral_growth_ratio primeCountStep weightedPrimeScale weightedPrimeDerivative
  · intro a b
    exact primeCountStep_mono.intervalIntegrable
  · intro a b ha hab
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have ht' : 1<t:=by linarith [ht.1]
    have ht0 : t≠0:=by linarith
    have hl : Real.log t≠0:=(Real.log_pos ht').ne'
    unfold weightedPrimeDerivative
    have hlog := Real.continuousAt_log ht0
    have hnum : ContinuousAt (fun x:ℝ=>x) t := continuousAt_id
    exact ((hnum.div hlog hl).sub (hnum.div ((hlog.pow 2).const_mul 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hl)))).continuousWithinAt
  · exact weightedPrimeScale_hasDerivAt
  · exact weightedPrimeDerivative_pos
  · exact weightedPrimeScale_atTop
  · exact primeCountStep_derivative_ratio

noncomputable def primeIndicatorReal (n : ℕ) : ℝ := if n.Prime then 1 else 0

theorem primeIndicator_prefix (x : ℝ) :
    (∑ p∈Finset.Icc 0 ⌊x⌋₊,primeIndicatorReal p)=primeCountStep x := by
  classical
  have he : (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime=Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.zero_le,true_and,Nat.mem_primesLE]
  unfold primeCountStep primeIndicatorReal
  rw [←Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.primesLE_card_eq_primeCounting]

/-- Exact Abel identity for the sum of p−1 over the actual prime roster. -/
theorem weightedPrimeSum_abel (x : ℝ) (hx:2≤x) :
    weightedPrimeSum x=(x-1)*primeCountStep x-∫ t in 2..x,primeCountStep t := by
  classical
  have hd : deriv (fun t:ℝ=>t-1)=fun _=>1 := by
    funext t
    exact ((hasDerivAt_id t).sub_const 1).deriv
  have hInt : IntegrableOn (deriv (fun t:ℝ=>t-1)) (Set.Icc 2 x) := by
    rw [hd]
    exact continuous_const.continuousOn.integrableOn_Icc
  have he := sum_mul_eq_sub_integral_mul₁ (f:=fun t:ℝ=>t-1) primeIndicatorReal
    (by simp only [primeIndicatorReal,show ¬ Nat.Prime 0 by decide,ite_false])
    (by simp only [primeIndicatorReal,show ¬ Nat.Prime 1 by decide,ite_false]) x (fun t _=>((hasDerivAt_id t).sub_const 1).differentiableAt) hInt
  rw [hd] at he
  simp_rw [primeIndicator_prefix,one_mul] at he
  rw [←intervalIntegral.integral_of_le hx] at he
  have hRoster : (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime=Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.zero_le,true_and,Nat.mem_primesLE]
  have hSum : (∑ p∈Finset.Icc 0 ⌊x⌋₊,((p:ℝ)-1)*primeIndicatorReal p)=weightedPrimeSum x := by
    unfold primeIndicatorReal weightedPrimeSum
    simp_rw [mul_ite,mul_one,mul_zero]
    rw [←Finset.sum_filter,hRoster]
  rw [hSum] at he
  exact he

theorem weightedPrime_boundary_ratio : Tendsto (fun x=>(x-1)*primeCountStep x/weightedPrimeScale x) atTop (𝓝 2) := by
  have hInv : Tendsto (fun x:ℝ=>1/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hSub : Tendsto (fun x:ℝ=>2*(1-1/x)) atTop (𝓝 2) := by
    simpa only [sub_zero,mul_one] using (tendsto_const_nhds (x:=(1:ℝ)).sub hInv).const_mul (2:ℝ)
  have hProd := hSub.mul primeCountStep_ratio
  rw [mul_one] at hProd
  apply hProd.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos (by linarith)
  unfold weightedPrimeScale
  field_simp [hx0.ne',hl.ne']

/-- Weighted PNT required by both the area theorem and cutoff lcm costs. -/
theorem weightedPrimeSum_ratio : Tendsto (fun x=>weightedPrimeSum x/weightedPrimeScale x) atTop (𝓝 1) := by
  have h := weightedPrime_boundary_ratio.sub primeCountStep_integral_ratio
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  rw [weightedPrimeSum_abel x hx,sub_div]

theorem weightedPrimeSum_asymptotic : weightedPrimeSum ~[atTop] weightedPrimeScale := by
  apply (isEquivalent_iff_tendsto_one ?_).mpr weightedPrimeSum_ratio
  filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
  unfold weightedPrimeScale
  exact div_ne_zero (pow_ne_zero _ (by linarith)) (mul_ne_zero (by norm_num) (Real.log_pos (by linarith)).ne')

end Erdos1189
