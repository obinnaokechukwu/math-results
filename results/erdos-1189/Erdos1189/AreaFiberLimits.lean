module
public import Erdos1189.AreaThresholdSums
public import Erdos1189.AreaPrimeBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

noncomputable def thresholdFiberCost (T:ℝ) (j:ℕ) : ℝ :=
  ∑ p∈thresholdPrimeFiber T j,((p:ℝ)-1)
noncomputable def thresholdFiberValue (T:ℝ) (j:ℕ) : ℝ :=
  (thresholdPrimeFiber T j).card * segmentGain j

/-- Exact removal of 2 and 3 from the prime roster above any true x≥5. -/
theorem thresholdFiber_primes {T:ℝ} {j:ℕ} (h:5≤1+T*segmentGain j) :
    Nat.primesLE ⌊1+T*segmentGain j⌋₊ = {2,3} ∪ thresholdPrimeFiber T j := by
  ext p
  have hz:0≤1+T*segmentGain j:=by linarith
  have hf:5≤⌊1+T*segmentGain j⌋₊:=(Nat.le_floor_iff hz).mpr (by exact_mod_cast h)
  simp only [thresholdPrimeFiber,mem_union,mem_insert,mem_singleton,mem_filter,
    Nat.mem_primesLE]
  constructor
  · rintro ⟨hp,hprime⟩
    by_cases hh:5≤p
    · exact Or.inr ⟨⟨hp,hprime⟩,hh⟩
    · have hp2:=hprime.two_le
      have hp4:p≠4:=by intro he;subst p; exact (show ¬Nat.Prime 4 by decide) hprime
      exact Or.inl (by omega)
  · rintro (he|he)
    · rcases he with rfl|rfl
      · exact ⟨by omega,by decide⟩
      · exact ⟨by omega,by decide⟩
    · exact he.1

theorem thresholdFiber_disjoint (T:ℝ) (j:ℕ) :
    Disjoint ({2,3}:Finset ℕ) (thresholdPrimeFiber T j) := by
  apply disjoint_left.mpr
  intro p hp hf
  have hh:5≤p:=(mem_filter.mp hf).2
  simp only [mem_insert,mem_singleton] at hp
  omega

theorem thresholdFiber_cost_exact {T:ℝ} {j:ℕ} (h:5≤1+T*segmentGain j) :
    thresholdFiberCost T j=weightedPrimeSum (1+T*segmentGain j)-3 := by
  unfold weightedPrimeSum thresholdFiberCost
  rw [thresholdFiber_primes h,sum_union (thresholdFiber_disjoint T j)]
  norm_num

theorem thresholdFiber_card_exact {T:ℝ} {j:ℕ} (h:5≤1+T*segmentGain j) :
    ((thresholdPrimeFiber T j).card:ℝ)=primeCountStep (1+T*segmentGain j)-2 := by
  unfold primeCountStep
  rw [←Nat.primesLE_card_eq_primeCounting,thresholdFiber_primes h,
    card_union_of_disjoint (thresholdFiber_disjoint T j)]
  norm_num

theorem affine_pos_atTop {a:ℝ} (ha:0<a) :
    Tendsto (fun T:ℝ=>1+T*a) atTop atTop := by
  have ht : Tendsto (fun T:ℝ=>a*T) atTop atTop := tendsto_id.const_mul_atTop ha
  simpa only [mul_comm,add_comm] using tendsto_atTop_add_const_right _ 1 ht

theorem affine_over_self {a:ℝ} :
    Tendsto (fun T:ℝ=>(1+T*a)/T) atTop (𝓝 a) := by
  have hi : Tendsto (fun T:ℝ=>1/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hh:=hi.add_const a
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  field_simp

theorem log_affine_ratio {a:ℝ} (ha:0<a) :
    Tendsto (fun T:ℝ=>Real.log T/Real.log (1+T*a)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun T:ℝ=>Real.log ((1+T*a)/T)) atTop (𝓝 (Real.log a)) :=
    (Real.continuousAt_log ha.ne').tendsto.comp (affine_over_self (a:=a))
  have hSmall := hlog.div_atTop Real.tendsto_log_atTop
  have hRatio : Tendsto (fun T:ℝ=>Real.log (1+T*a)/Real.log T) atTop (𝓝 1) := by
    have hh:=hSmall.add_const 1
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have hT0:0<T:=by linarith
    have hX:0<1+T*a:=by positivity
    rw [Real.log_div hX.ne' hT0.ne']
    field_simp [(Real.log_pos hT).ne']
    ring
  have hh:=hRatio.inv₀ (by norm_num:(1:ℝ)≠0)
  simpa only [inv_div,inv_one] using hh

theorem thresholdFiberCost_limit {j:ℕ} (hj:0<j) :
    Tendsto (fun T:ℝ=>thresholdFiberCost T j*(2*Real.log T/T^2))
      atTop (𝓝 ((segmentGain j)^2)) := by
  let a:=segmentGain j
  have ha:0<a:=segmentGain_pos hj
  have hX:=affine_pos_atTop ha
  have hP:=weightedPrimeSum_ratio.comp hX
  have hS := (affine_over_self (a:=a)).pow 2
  have hL:=log_affine_ratio ha
  have hMain:=hP.mul (hS.mul hL)
  simp only [mul_one,one_mul] at hMain
  have hFull : Tendsto (fun T:ℝ=>weightedPrimeSum (1+T*a)*(2*Real.log T/T^2))
      atTop (𝓝 (a^2)) := by
    apply hMain.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ),hX.eventually_ge_atTop 5] with T hT hY
    have hT0:0<T:=by linarith
    have hY0:0<1+T*a:=by linarith
    have hYlog:0<Real.log (1+T*a):=Real.log_pos (by linarith)
    change weightedPrimeSum (1+T*a)/weightedPrimeScale (1+T*a)*
        (((1+T*a)/T)^2*(Real.log T/Real.log (1+T*a)))=_
    unfold weightedPrimeScale
    field_simp [hY0.ne',hYlog.ne',hT0.ne']
  have hSmall : Tendsto (fun T:ℝ=>Real.log T/T^2) atTop (𝓝 0) := by
    have h1:Tendsto (fun T:ℝ=>Real.log T/T) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2:Tendsto (fun T:ℝ=>1/T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hh:=h1.mul h2
    simp only [mul_zero] at hh
    apply hh.congr
    intro T
    ring
  have hRemove := hSmall.const_mul (6:ℝ)
  simp only [mul_zero] at hRemove
  have hh:=hFull.sub hRemove
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards [hX.eventually_ge_atTop 5] with T hT
  change 5≤1+T*segmentGain j at hT
  rw [thresholdFiber_cost_exact hT]
  unfold a
  ring

theorem thresholdFiberValue_limit {j:ℕ} (hj:0<j) :
    Tendsto (fun T:ℝ=>thresholdFiberValue T j*(Real.log T/T))
      atTop (𝓝 ((segmentGain j)^2)) := by
  let a:=segmentGain j
  have ha:0<a:=segmentGain_pos hj
  have hX:=affine_pos_atTop ha
  have hP:=primeCountStep_ratio.comp hX
  have hS:=affine_over_self (a:=a)
  have hL:=log_affine_ratio ha
  have hMain:=(hP.mul (hS.mul hL)).const_mul a
  simp only [mul_one,one_mul] at hMain
  rw [←pow_two] at hMain
  have hFull : Tendsto (fun T:ℝ=>primeCountStep (1+T*a)*a*(Real.log T/T))
      atTop (𝓝 (a^2)) := by
    apply hMain.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ),hX.eventually_ge_atTop 5] with T hT hY
    have hT0:0<T:=by linarith
    have hY0:0<1+T*a:=by linarith
    have hYlog:0<Real.log (1+T*a):=Real.log_pos (by linarith)
    let x:=1+T*a
    have hx0:0<x:=hY0
    have hxl:0<Real.log x:=hYlog
    change a*(primeCountStep x/(x/Real.log x)*
      ((x/T)*(Real.log T/Real.log x)))=primeCountStep x*a*(Real.log T/T)
    field_simp [hx0.ne',hxl.ne',hT0.ne']
  have hSmall : Tendsto (fun T:ℝ=>Real.log T/T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hRemove:=hSmall.const_mul (2*a)
  simp only [mul_zero] at hRemove
  have hh:=hFull.sub hRemove
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards [hX.eventually_ge_atTop 5] with T hT
  change 5≤1+T*segmentGain j at hT
  unfold thresholdFiberValue
  rw [thresholdFiber_card_exact hT]
  unfold a
  ring

end Erdos1189
