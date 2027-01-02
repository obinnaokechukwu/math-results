module
public import Erdos1189.AreaFiberDomination
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

/-- Absolute summability of the genuine logarithmic envelope. -/
theorem areaFiberEnvelope_summable :
    Summable (fun n:ℕ=>(segmentGain (n+1))^2*(1+Real.log (((n+1:ℕ):ℝ)+1))) := by
  have hR : Summable (fun n:ℕ=>(((n+1:ℕ):ℝ) ^ (-3/2:ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  apply Summable.of_nonneg_of_le (fun n=>mul_nonneg (sq_nonneg _) (by
    have h:0≤Real.log (((n+1:ℕ):ℝ)+1):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (n+1)])
    linarith)) _ (hR.mul_left 4)
  intro n
  let j:=n+1
  let x:ℝ:=j
  have hx:1≤x:=by
    change 1≤(j:ℝ)
    exact_mod_cast (show 1≤j by omega)
  have hx0:0<x:=by linarith
  have hL:Real.log (x+1)≤Real.log (2*x) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) hx0.ne'] at hL
  have h2:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)
  have hlog:=Real.log_le_rpow_div hx0.le (by norm_num:(0:ℝ)<1/2)
  have hr:1≤x^(1/2:ℝ):=Real.one_le_rpow hx (by norm_num)
  have hbound:1+Real.log (x+1)≤4*x^(1/2:ℝ):=by linarith
  have hG:= (segmentGain_bounds (show 0<j by omega)).2
  have hg:0≤segmentGain j:=(segmentGain_pos (show 0<j by omega)).le
  have hsq: (segmentGain j)^2≤x^(-2:ℝ) := by
    change segmentGain j≤1/x at hG
    calc
      _ ≤ (1/x)^2 := pow_le_pow_left₀ hg hG 2
      _ = _ := by rw [Real.rpow_neg hx0.le,show (2:ℝ)=(2:ℕ) by norm_num,
                     Real.rpow_natCast,div_pow,one_pow,one_div]
  change (segmentGain j)^2*(1+Real.log (x+1))≤4*x^(-3/2:ℝ)
  calc
    _ ≤ x^(-2:ℝ)*(4*x^(1/2:ℝ)) :=
      mul_le_mul hsq hbound (by
        have h:=Real.log_nonneg (show 1≤x+1 by linarith)
        linarith) (by positivity)
    _ = 4*(x^(-2:ℝ)*x^(1/2:ℝ)) := by ring
    _ = _ := by rw [←Real.rpow_add hx0];norm_num

theorem thresholdFiber_empty_of_index {T:ℝ} (hT:0≤T) {j:ℕ}
    (hj:⌈T⌉₊<j) : thresholdPrimeFiber T j=∅ := by
  apply not_nonempty_iff_eq_empty.mp
  intro hn
  obtain ⟨p,hp⟩:=hn
  have h:=mem_filter.mp hp
  have hj0:0<j:=by omega
  have hG:=segmentGain_pos hj0
  have hf:0≤1+T*segmentGain j:=by positivity
  have hpT: (p:ℝ)≤1+T*segmentGain j :=
    (Nat.le_floor_iff hf).mp (Nat.mem_primesLE.mp h.1).1
  have h5:(5:ℝ)≤(p:ℝ):=by exact_mod_cast h.2
  have hjR:(j:ℝ)>T:=(Nat.le_ceil T).trans_lt (by exact_mod_cast hj)
  have hjpos:0<(j:ℝ):=by positivity
  have hh:=mul_le_mul_of_nonneg_left (segmentGain_bounds hj0).2 hT
  have hz:T*(1/(j:ℝ))<1 := by
    rw [mul_one_div]
    exact (div_lt_iff₀ hjpos).mpr (by simpa using hjR)
  linarith

theorem areaFiber_sum_shift {R:Type*} [AddCommMonoid R] (N:ℕ) (f:ℕ→R) :
    (∑ n∈range N,f (n+1))=∑ j∈Icc 1 N,f j := by
  refine sum_bij (i:=fun n _=>n+1) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_Icc]
    have h:=mem_range.mp hn
    omega
  · intro a ha b hb h
    omega
  · intro j hj
    have h:=mem_Icc.mp hj
    exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
  · intros
    rfl

theorem areaThresholdCost_tsum {T:ℝ} (hT:0≤T) :
    areaThresholdCost T*(2*Real.log T/T^2)=
      ∑' n:ℕ,thresholdFiberCost T (n+1)*(2*Real.log T/T^2) := by
  rw [tsum_eq_sum (s:=range ⌈T⌉₊)]
  · rw [←sum_mul,areaThresholdCost_prime_fibers hT,areaFiber_sum_shift]
    rfl
  · intro n hn
    have h:⌈T⌉₊<n+1:=by rw [mem_range] at hn;omega
    simp [thresholdFiberCost,thresholdFiber_empty_of_index hT h]

theorem areaThresholdValue_tsum {T:ℝ} (hT:0≤T) :
    areaThresholdValue T*(Real.log T/T)=
      ∑' n:ℕ,thresholdFiberValue T (n+1)*(Real.log T/T) := by
  rw [tsum_eq_sum (s:=range ⌈T⌉₊)]
  · rw [←sum_mul,areaThresholdValue_prime_fibers hT,areaFiber_sum_shift]
    rfl
  · intro n hn
    have h:⌈T⌉₊<n+1:=by rw [mem_range] at hn;omega
    simp [thresholdFiberValue,thresholdFiber_empty_of_index hT h]

/-- True cumulative cost B(T) asymptotic with the manuscript's exact τ. -/
theorem areaThresholdCost_limit :
    Tendsto (fun T:ℝ=>areaThresholdCost T*(2*Real.log T/T^2)) atTop (𝓝 areaTau) := by
  obtain ⟨C,hC,h⟩:=thresholdFiber_uniform_bound
  have hS : Summable (fun n:ℕ=>C*(segmentGain (n+1))^2*(1+Real.log (((n+1:ℕ):ℝ)+1))) := by
    simpa only [mul_assoc] using areaFiberEnvelope_summable.mul_left C
  have hh:=tendsto_tsum_of_dominated_convergence
      (f:=fun T n=>thresholdFiberCost T (n+1)*(2*Real.log T/T^2))
      (g:=fun n=>(segmentGain (n+1))^2) hS
      (fun n=>thresholdFiberCost_limit (Nat.zero_lt_succ n))
      (by filter_upwards [eventually_ge_atTop (2:ℝ)] with T hT n
          exact (h T hT (n+1) (Nat.zero_lt_succ n)).1)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  exact (areaThresholdCost_tsum hT).symm

/-- True cumulative gain V(T) asymptotic, proved by the same genuine sum. -/
theorem areaThresholdValue_limit :
    Tendsto (fun T:ℝ=>areaThresholdValue T*(Real.log T/T)) atTop (𝓝 areaTau) := by
  obtain ⟨C,hC,h⟩:=thresholdFiber_uniform_bound
  have hS : Summable (fun n:ℕ=>C*(segmentGain (n+1))^2*(1+Real.log (((n+1:ℕ):ℝ)+1))) := by
    simpa only [mul_assoc] using areaFiberEnvelope_summable.mul_left C
  have hh:=tendsto_tsum_of_dominated_convergence
      (f:=fun T n=>thresholdFiberValue T (n+1)*(Real.log T/T))
      (g:=fun n=>(segmentGain (n+1))^2) hS
      (fun n=>thresholdFiberValue_limit (Nat.zero_lt_succ n))
      (by filter_upwards [eventually_ge_atTop (2:ℝ)] with T hT n
          exact (h T hT (n+1) (Nat.zero_lt_succ n)).2)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  exact (areaThresholdValue_tsum hT).symm

end Erdos1189
