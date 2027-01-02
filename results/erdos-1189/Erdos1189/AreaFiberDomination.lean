module
public import Erdos1189.AreaFiberLimits
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

theorem thresholdFiber_nonempty_bound {T:ℝ} {j:ℕ}
    (h:(thresholdPrimeFiber T j).Nonempty) : 5≤1+T*segmentGain j := by
  obtain ⟨p,hp⟩:=h
  have hh:=mem_filter.mp hp
  have hpf := (Nat.mem_primesLE.mp hh.1).1
  have h5:5≤⌊1+T*segmentGain j⌋₊ := hh.2.trans hpf
  have hx:0≤1+T*segmentGain j:=by
    by_contra! hneg
    rw [Nat.floor_of_nonpos hneg.le] at h5
    norm_num at h5
  exact_mod_cast (Nat.le_floor_iff hx).mp h5

theorem thresholdFiber_cost_nonneg (T:ℝ) (j:ℕ) : 0≤thresholdFiberCost T j := by
  apply sum_nonneg
  intro p hp
  have hh:(5:ℝ)≤(p:ℝ):=by exact_mod_cast (mem_filter.mp hp).2
  linarith

theorem thresholdFiber_cost_le_weighted (T:ℝ) (j:ℕ) :
    thresholdFiberCost T j≤weightedPrimeSum (1+T*segmentGain j) := by
  unfold thresholdFiberCost weightedPrimeSum
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro p hp _
  have hh:(2:ℝ)≤(p:ℝ):=by exact_mod_cast Nat.two_le_of_mem_primesLE hp
  linarith

theorem thresholdFiber_card_le_count (T:ℝ) (j:ℕ) :
    ((thresholdPrimeFiber T j).card:ℝ)≤primeCountStep (1+T*segmentGain j) := by
  unfold primeCountStep
  rw [←Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast card_filter_le _ _

/-- Uniform logarithmic ratio control on every nonempty actual fibre.
The gain lower bound avoids an artificial moving sqrt(T) cutoff. -/
theorem thresholdFiber_log_ratio {T:ℝ} {j:ℕ} (hT:2≤T) (hj:0<j)
    (h:(thresholdPrimeFiber T j).Nonempty) :
    Real.log T/Real.log (1+T*segmentGain j)≤1+Real.log ((j:ℝ)+1) := by
  let x:=1+T*segmentGain j
  have hx:5≤x:=thresholdFiber_nonempty_bound h
  have hx0:0<x:=by linarith
  have hlog:1≤Real.log x := by
    rw [←Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans (by linarith))
  have hj1:1≤(j:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hl:= (segmentGain_bounds hj).1
  have hprod:1≤((j:ℝ)+1)*segmentGain j := by
    have hh := (div_le_iff₀ (by positivity :0<(j:ℝ)+1)).mp hl
    simpa only [mul_comm] using hh
  have hTx:T≤((j:ℝ)+1)*x := by
    have h := mul_le_mul_of_nonneg_right hprod (show 0≤T by linarith)
    unfold x
    nlinarith
  have hLL := Real.log_le_log (show 0<T by linarith) hTx
  rw [Real.log_mul (by positivity) hx0.ne'] at hLL
  change Real.log T/Real.log x≤_
  apply (div_le_iff₀ (by linarith :0<Real.log x)).mpr
  have hJ:=Real.log_nonneg hj1
  nlinarith [mul_nonneg hJ (sub_nonneg.mpr hlog)]

/-- Uniform, summable majorants for both true normalized fibre sums. -/
theorem thresholdFiber_uniform_bound :
    ∃ C:ℝ,0≤C∧∀ T:ℝ,2≤T→∀ j:ℕ,0<j→
      ‖thresholdFiberCost T j*(2*Real.log T/T^2)‖ ≤
        C*(segmentGain j)^2*(1+Real.log ((j:ℝ)+1)) ∧
      ‖thresholdFiberValue T j*(Real.log T/T)‖ ≤
        C*(segmentGain j)^2*(1+Real.log ((j:ℝ)+1)) := by
  obtain ⟨K,hK,hprime⟩:=primeCountStep_global_upper
  refine ⟨8*K,by positivity,?_⟩
  intro T hT j hj
  let a:=segmentGain j
  let x:=1+T*a
  have ha:0<a:=segmentGain_pos hj
  have hT0:0<T:=by linarith
  have hTL:0<Real.log T:=Real.log_pos (by linarith)
  have hJ:0≤Real.log ((j:ℝ)+1):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  by_cases hn:(thresholdPrimeFiber T j).Nonempty
  · have hx:5≤x:=thresholdFiber_nonempty_bound hn
    have hx0:0<x:=by linarith
    have hxl:0<Real.log x:=Real.log_pos (by linarith)
    have hxupper:x≤2*T*a:=by unfold x at *;linarith
    have hrat:Real.log T/Real.log x≤1+Real.log ((j:ℝ)+1):=
      thresholdFiber_log_ratio hT hj hn
    have hc : thresholdFiberCost T j≤K*(x^2/Real.log x) := calc
      _ ≤ weightedPrimeSum x := thresholdFiber_cost_le_weighted T j
      _ ≤ x*primeCountStep x := weightedPrimeSum_le_count hx0.le
      _ ≤ x*(K*(x/Real.log x)) := mul_le_mul_of_nonneg_left (hprime x hx) hx0.le
      _ = _ := by ring
    have hv : thresholdFiberValue T j≤K*(x/Real.log x)*a :=
      mul_le_mul_of_nonneg_right ((thresholdFiber_card_le_count T j).trans (hprime x hx)) ha.le
    have hxr:x/T≤2*a := by
      apply (div_le_iff₀ hT0).mpr
      calc
        x≤2*T*a:=hxupper
        _ = _ := by ring
    have hxrp:0≤x/T:=by positivity
    constructor
    · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (thresholdFiber_cost_nonneg T j) (by positivity))]
      calc
        _ ≤ (K*(x^2/Real.log x))*(2*Real.log T/T^2) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 2*K*(x/T)^2*(Real.log T/Real.log x) := by ring
        _ ≤ 2*K*(2*a)^2*(1+Real.log ((j:ℝ)+1)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxrp hxr _) (by positivity)
          · exact hrat
          · positivity
          · positivity
        _ = _ := by unfold a;ring
    · have hp:0≤thresholdFiberValue T j:=by
        unfold thresholdFiberValue
        exact mul_nonneg (by positivity) ha.le
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (by positivity))]
      calc
        _ ≤ (K*(x/Real.log x)*a)*(Real.log T/T) :=
          mul_le_mul_of_nonneg_right hv (by positivity)
        _ = K*a*(x/T)*(Real.log T/Real.log x) := by ring
        _ ≤ K*a*(2*a)*(1+Real.log ((j:ℝ)+1)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hxr (by positivity)
          · exact hrat
          · positivity
          · positivity
        _ = 2*K*a^2*(1+Real.log ((j:ℝ)+1)) := by ring
        _ ≤ _ := by
          change 2*K*a^2*(1+Real.log ((j:ℝ)+1))≤8*K*a^2*(1+Real.log ((j:ℝ)+1))
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          linarith
  · have he:=not_nonempty_iff_eq_empty.mp hn
    simp only [thresholdFiberCost,thresholdFiberValue,he,sum_empty,card_empty,
      Nat.cast_zero,zero_mul,norm_zero]
    exact ⟨by positivity,by positivity⟩

end Erdos1189
