module
public import Erdos1189.TightCutoffLoss
public import Erdos1189.WeightedPrimeAsymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

theorem primeCount_scaled_ratio (a:ℝ) (ha:0<a) :
    Tendsto (fun x=>primeCountStep (a*x)/(x/Real.log x)) atTop (𝓝 a) := by
  have hA : Tendsto (fun x:ℝ=>a*x) atTop atTop := tendsto_id.const_mul_atTop ha
  have hLogRatio : Tendsto (fun x:ℝ=>Real.log (a*x)/Real.log x) atTop (𝓝 1) := by
    have hC : Tendsto (fun x:ℝ=>Real.log a/Real.log x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h := hC.add (tendsto_const_nhds (x:=(1:ℝ)))
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
    have hx0:0<x:=by linarith
    have hl:0<Real.log x:=Real.log_pos (by linarith)
    rw [Real.log_mul ha.ne' hx0.ne',add_div,div_self hl.ne']
  have hRatio := (tendsto_const_nhds (x:=a)).div hLogRatio (by norm_num : (1:ℝ)≠0)
  rw [div_one] at hRatio
  have h := (primeCountStep_ratio.comp hA).mul hRatio
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ), hA.eventually_gt_atTop (2:ℝ)] with x hx hax
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos (by linarith)
  have hla:0<Real.log (a*x):=Real.log_pos (by linarith)
  change (primeCountStep (a*x)/(a*x/Real.log (a*x)))*(a/(Real.log (a*x)/Real.log x))=
    primeCountStep (a*x)/(x/Real.log x)
  field_simp [ha.ne',hx0.ne',hl.ne',hla.ne']

theorem primeWindow_scaled_count_ratio (a:ℝ) (ha:0<a) (ha1:a<1) :
    Tendsto (fun x=>((primeListInterval (a*x) x).card:ℝ)/(x/Real.log x)) atTop (𝓝 (1-a)) := by
  have h:=primeCountStep_ratio.sub (primeCount_scaled_ratio a ha)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
  have hax:a*x≤x:=by nlinarith
  have hsub:Nat.primesLE ⌊a*x⌋₊⊆Nat.primesLE ⌊x⌋₊:=by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_le_floor hax),(Nat.mem_primesLE.mp hp).2⟩
  have hcard : ((primeListInterval (a*x) x).card:ℝ)=primeCountStep x-primeCountStep (a*x) := by
    unfold primeListInterval primeCountStep
    rw [Finset.card_sdiff_of_subset hsub,Nat.cast_sub (Finset.card_le_card hsub),Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  rw [hcard,sub_div]

theorem fullPrimeSum_window (a:ℝ) (ha:0<a) (ha1:a<1) : ∀ᶠ x in atTop,
    fullPrimeSum x-fullPrimeSum (a*x)≤(8/a)*(1-a) := by
  have hA:Tendsto (fun x:ℝ=>a*x) atTop atTop:=tendsto_id.const_mul_atTop ha
  have hP:= (primeWindow_scaled_count_ratio a ha ha1).eventually (gt_mem_nhds (by linarith:1-a<2*(1-a)))
  filter_upwards [eventually_ge_atTop (Real.exp 1),hA.eventually_ge_atTop (2:ℝ),hP] with x hx hax hP
  have hx0:0<x:=(Real.exp_pos _).trans_le hx
  have hl:1≤Real.log x:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hx
  have hax':a*x≤x:=by nlinarith
  have hsub:Nat.primesLE ⌊a*x⌋₊⊆Nat.primesLE ⌊x⌋₊:=by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_le_floor hax'),(Nat.mem_primesLE.mp hp).2⟩
  have he : fullPrimeSum x-fullPrimeSum (a*x)=∑ p∈primeListInterval (a*x) x,(fullPrimeDigitWeight p:ℝ) := by
    unfold fullPrimeSum primeListInterval
    have h:=Finset.sum_sdiff (f:=fun p=>(fullPrimeDigitWeight p:ℝ)) hsub
    linarith
  rw [he]
  have hpt : (∑ p∈primeListInterval (a*x) x,(fullPrimeDigitWeight p:ℝ))≤
      ∑ _p∈primeListInterval (a*x) x,4*Real.log x/(a*x) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpp,hpa,hpx⟩:=(primeListInterval_mem (mul_nonneg ha.le hx0.le) hx0.le).mp hp
    have hp0:0<(p:ℝ):=by exact_mod_cast hpp.pos
    have hp2:2≤(p:ℝ):=by exact_mod_cast hpp.two_le
    have hH:=harmonic_le_one_add_log (p-1)
    rw [Nat.cast_sub hpp.one_le,Nat.cast_one] at hH
    have hlog:=Real.log_le_log (by linarith : 0<(p:ℝ)-1) (show (p:ℝ)-1≤x by linarith)
    unfold fullPrimeDigitWeight
    rw [Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one]
    calc
      _≤(2*Real.log x)/((p:ℝ)-1):=div_le_div_of_nonneg_right (by linarith) (by linarith)
      _≤(2*Real.log x)/(a*x/2):=div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _=_:=by ring
  have hCount : ((primeListInterval (a*x) x).card:ℝ)≤2*(1-a)*(x/Real.log x):=
    ((div_lt_iff₀ (div_pos hx0 (by linarith))).mp hP).le
  calc
    _≤_:=hpt
    _=((primeListInterval (a*x) x).card:ℝ)*(4*Real.log x/(a*x)):=by simp [nsmul_eq_mul]
    _≤(2*(1-a)*(x/Real.log x))*(4*Real.log x/(a*x)):=mul_le_mul_of_nonneg_right hCount (by positivity)
    _=_:=by field_simp [ha.ne',hx0.ne',show Real.log x≠0 by linarith];ring

end Erdos1189
