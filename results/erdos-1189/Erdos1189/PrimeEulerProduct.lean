module
public import Erdos1189.PrimeWindow
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

/-- The actual finite reciprocal Euler product over the prime roster. -/
noncomputable def primeEulerProduct (x:ℝ) : ℝ :=
  ∏ p∈Nat.primesLE ⌊x⌋₊,(1-1/(p:ℝ))⁻¹

theorem primeEulerProduct_pos (x:ℝ) : 0<primeEulerProduct x := by
  apply prod_pos
  intro p hp
  have h2:(2:ℝ)≤p:=by exact_mod_cast Nat.two_le_of_mem_primesLE hp
  have hp0:0<(p:ℝ):=by linarith
  have hh:1/(p:ℝ)<1:=(div_lt_iff₀ hp0).mpr (by linarith)
  exact inv_pos.mpr (sub_pos.mpr hh)

theorem primeEulerFactor_log_bounds {p:ℕ} (hp:2≤p) :
    1/(p:ℝ)≤Real.log ((1-1/(p:ℝ))⁻¹) ∧
    Real.log ((1-1/(p:ℝ))⁻¹)≤1/(p:ℝ)+2*(1/(p:ℝ))^2 := by
  let u:ℝ:=1/(p:ℝ)
  have h2:(2:ℝ)≤p:=by exact_mod_cast hp
  have hp0:0<(p:ℝ):=by linarith
  have hu0:0<u:=div_pos (by norm_num) hp0
  have hu2:u≤1/2:=by
    unfold u
    apply (div_le_iff₀ hp0).mpr
    linarith
  have hu:0<1-u:=by linarith
  change u≤Real.log ((1-u)⁻¹)∧Real.log ((1-u)⁻¹)≤u+2*u^2
  constructor
  · rw [Real.log_inv]
    have hh:=Real.log_le_sub_one_of_pos hu
    linarith
  · have hlog:=Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    have hE:(1-u)⁻¹-1=u/(1-u):=by field_simp;ring
    rw [hE] at hlog
    refine hlog.trans ?_
    apply (div_le_iff₀ hu).mpr
    nlinarith [mul_nonneg (sq_nonneg u) (show 0≤1-2*u by linarith)]

theorem primeEuler_log_bounds :
    ∃ C:ℝ,0≤C∧∀ x:ℝ,
      primeReciprocalHarmonic x≤Real.log (primeEulerProduct x)∧
      Real.log (primeEulerProduct x)≤primeReciprocalHarmonic x+C := by
  have hs:Summable (fun n:ℕ=>1/(n:ℝ)^2):=
    Real.summable_one_div_nat_pow.mpr (by decide:1<(2:ℕ))
  let C:=2*(∑' n:ℕ,1/(n:ℝ)^2)
  have hC:0≤C:=mul_nonneg (by norm_num) (tsum_nonneg (fun _=>by positivity))
  refine ⟨C,hC,?_⟩
  intro x
  let P:=Nat.primesLE ⌊x⌋₊
  have hE:primeReciprocalHarmonic x=∑ p∈P,1/(p:ℝ):=by
    rw [primeReciprocalHarmonic,prime_filter_eq_primesLE]
    simp only [one_div,P]
  have hlog:Real.log (primeEulerProduct x)=
      ∑ p∈P,Real.log ((1-1/(p:ℝ))⁻¹):=by
    unfold primeEulerProduct
    apply Real.log_prod
    intro p hp
    have h2:(2:ℝ)≤p:=by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have hp0:0<(p:ℝ):=by linarith
    have hh:1/(p:ℝ)<1:=(div_lt_iff₀ hp0).mpr (by linarith)
    exact (inv_pos.mpr (sub_pos.mpr hh)).ne'
  rw [hE,hlog]
  constructor
  · exact sum_le_sum fun p hp=>(primeEulerFactor_log_bounds (Nat.two_le_of_mem_primesLE hp)).1
  · calc
      _ ≤ ∑ p∈P,(1/(p:ℝ)+2*(1/(p:ℝ))^2):=
        sum_le_sum fun p hp=>(primeEulerFactor_log_bounds (Nat.two_le_of_mem_primesLE hp)).2
      _ = (∑ p∈P,1/(p:ℝ))+2*(∑ p∈P,1/(p:ℝ)^2) := by
        rw [sum_add_distrib,←mul_sum]
        simp only [div_pow,one_pow]
      _ ≤ _ := by
        have hh:=hs.sum_le_tsum P (fun _ _=>by positivity)
        unfold C
        linarith

/-- Actual Mertens Euler upper product, required for the weight of
integers with no large prime factor. -/
theorem primeEulerProduct_upper :
    ∃ C:ℝ,0<C∧∀ x:ℝ,2≤x→primeEulerProduct x≤C*Real.log x := by
  obtain ⟨J,hJ,hEuler⟩:=primeEuler_log_bounds
  obtain ⟨K,hK,hM⟩:=primeReciprocalHarmonic_error
  let B:=mertensReciprocalConstant+K/Real.log 2+J
  refine ⟨Real.exp B,Real.exp_pos _,?_⟩
  intro x hx
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hlog:0<Real.log x:=hlog2.trans_le (Real.log_le_log (by norm_num) hx)
  have hErr:= (abs_le.mp (hM x hx)).2
  have hDen:=div_le_div_of_nonneg_left hK hlog2 (Real.log_le_log (by norm_num) hx)
  have hBound:Real.log (primeEulerProduct x)≤Real.log (Real.log x)+B:=by
    unfold B
    linarith [hErr,hDen,(hEuler x).2]
  have he:=Real.exp_le_exp.mpr hBound
  rw [Real.exp_log (primeEulerProduct_pos x),Real.exp_add,Real.exp_log hlog,mul_comm] at he
  exact he

/-- Increasing fixed prime cutoffs have vanishing complementary product,
from the lower log bound and the proved quantitative Mertens theorem. -/
theorem primeEulerProduct_atTop : Tendsto primeEulerProduct atTop atTop := by
  obtain ⟨J,_,hEuler⟩:=primeEuler_log_bounds
  obtain ⟨K,hK,hM⟩:=primeReciprocalHarmonic_error
  have hMTop:Tendsto primeReciprocalHarmonic atTop atTop:=by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2:ℝ),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
        (b-mertensReciprocalConstant+K/Real.log 2)] with x hx hLL
    have hDen:=div_le_div_of_nonneg_left hK (Real.log_pos (by norm_num:(1:ℝ)<2))
      (Real.log_le_log (by norm_num) hx)
    have hErr : -(K/Real.log x)≤primeReciprocalHarmonic x-Real.log (Real.log x)-mertensReciprocalConstant:=
      (abs_le.mp (hM x hx)).1
    change b-mertensReciprocalConstant+K/Real.log 2≤Real.log (Real.log x) at hLL
    linarith
  exact tendsto_atTop_mono (fun x=> by
    have hh:=Real.exp_le_exp.mpr (hEuler x).1
    rwa [Real.exp_log (primeEulerProduct_pos x)] at hh) (Real.tendsto_exp_atTop.comp hMTop)

end Erdos1189
