module
public import SharpSparseBases.WeightedGridAsymptotic
public import SharpSparseBases.WeightedPivotBridge
import Mathlib.Tactic

/-! # Exact exceptional-pivot numerical comparisons at the source scales -/
@[expose] public section
open Filter Topology
namespace SharpSparseBases.WeightedAsymptotic

theorem pivot_neighbor_count_eventual {h : ℝ} (hh : 2≤h) {ε : ℝ} (he : 0<ε)
    (N r S s H : ℕ→ℝ) (hN : Tendsto N atTop atTop)
    (hr : LogScale N r (1/h)) (hS : LogScale N S (ε/(2*h)))
    (hs : LogScale N s (ε/(4*h))) (hH : LogScale N H (1/h-ε/(10*h))) :
    ∀ᶠ n in atTop,s n*r n≤S n*H n/2 := by
  have hh0 : 0<h := by linarith
  have hscale := ((hS.mul hH).div ((hs.mul hr).mul (LogScale.const hN (by norm_num : 0<(2:ℝ)))))
  have hp : 0<ε/(2*h)+(1/h-ε/(10*h))-(ε/(4*h)+1/h+0) := by
    have he' : 0<ε/h := by positivity
    field_simp
    linarith
  have ht := hscale.to_atTop hN hp
  filter_upwards [ht.eventually_ge_atTop 1,hs.1,hr.1] with n hn hsp hrp
  exact (by
    change 1≤S n*H n/(s n*r n*2) at hn
    have hh' := (le_div_iff₀ (by positivity : 0<s n*r n*2)).mp hn
    linarith)

theorem pivot_common_tuple_eventual (d : ℕ) {ε : ℝ} (he : 0<ε) (he' : ε<1/4)
    (N U J ell H : ℕ→ℝ) (hN : Tendsto N atTop atTop)
    (hU : LogScale N U (1-1/((d:ℝ)+2)-1/(4*((d:ℝ)+2))))
    (hJ : LogScale N J (1-1/((d:ℝ)+2)-ε/(20*((d:ℝ)+2))))
    (hEll : LogScale N ell ((d:ℝ)/((d:ℝ)+2)))
    (hH : LogScale N H (1/((d:ℝ)+2)-ε/(10*((d:ℝ)+2)))) :
    ∀ᶠ n in atTop,ell n*H n < J n-d*U n := by
  let h : ℝ := d+2
  have hh : 0<h := by dsimp [h]; positivity
  have hu := hU.div hJ
  have hp : (1-1/h-1/(4*h))-(1-1/h-ε/(20*h))<0 := by
    field_simp
    linarith
  have ht := hu.to_zero hN hp
  have heh := (hEll.mul hH).div hJ
  have hneg : (d:ℝ)/h+(1/h-ε/(10*h))-(1-1/h-ε/(20*h))<0 := by
    field_simp
    dsimp [h]
    linarith
  have ht' := heh.to_zero hN hneg
  have hsmall := ((ht.const_mul (d:ℝ)).add ht').eventually_lt_const (show (d:ℝ)*0+0<1 by norm_num)
  filter_upwards [hsmall,hJ.1] with n hn hj
  change (d:ℝ)*(U n/J n)+(ell n*H n)/J n<1 at hn
  rw [←mul_div_assoc,←add_div] at hn
  have he := (div_lt_iff₀ hj).mp hn
  linarith

theorem pivot_cost_times_log_tendsto_zero {h : ℝ} (hh : 2≤h) {ε : ℝ} (he : 0<ε) (he' : ε<1/4)
    (d : ℕ) (N r s H W L : ℕ→ℝ) (hN : Tendsto N atTop atTop)
    (hr : LogScale N r (1/h)) (hs : LogScale N s (ε/(4*h)))
    (hH : LogScale N H (1/h-ε/(10*h))) (hW : LogScale N W 0) (hL : LogScale N L 0) :
    Tendsto (fun n=>L n*(4/H n)*(s n+W n*(d+r n/s n))) atTop (𝓝 0) := by
  have hh0 : 0<h := by linarith
  have h1 := (hL.mul hs).div hH
  have h2 := (hL.mul hW).div hH
  have h3 := ((hL.mul hW).mul (hr.div hs)).div hH
  have hp1 : 0+ε/(4*h)-(1/h-ε/(10*h))<0 := by
    field_simp
    linarith
  have hp2 : (0:ℝ)+0-(1/h-ε/(10*h))<0 := by
    field_simp
    linarith
  have hp3 : (0:ℝ)+0+(1/h-ε/(4*h))-(1/h-ε/(10*h))<0 := by
    field_simp
    linarith
  have ht := ((h1.to_zero hN hp1).add ((h2.to_zero hN hp2).const_mul (d:ℝ))).add (h3.to_zero hN hp3)
  have ht' := ht.const_mul (4:ℝ)
  simp only [mul_zero,add_zero] at ht'
  apply ht'.congr'
  filter_upwards [hH.1,hs.1] with n hHp hsp
  field_simp [hHp.ne',hsp.ne']; ring

/-- In the slowly diverging J range, the actual pivot cost is o(J/L). -/
theorem pivot_cost_relative_tendsto_zero {h : ℝ} (hh : 2≤h) {ε : ℝ} (he : 0<ε) (he' : ε<1/4)
    (d : ℕ) (N r s H W L J : ℕ→ℝ) (hN : Tendsto N atTop atTop)
    (hJ : Tendsto J atTop atTop)
    (hr : LogScale N r (1/h)) (hs : LogScale N s (ε/(4*h)))
    (hH : LogScale N H (1/h-ε/(10*h))) (hW : LogScale N W 0) (hL : LogScale N L 0) :
    Tendsto (fun n=>(4/H n*(s n+W n*(d+r n/s n)))/(J n/L n)) atTop (𝓝 0) := by
  have ht := (pivot_cost_times_log_tendsto_zero hh he he' d N r s H W L hN hr hs hH hW hL).div_atTop hJ
  apply ht.congr'
  filter_upwards [hL.1,hJ.eventually_gt_atTop 0] with n hl hj
  field_simp [hl.ne',hj.ne']

end SharpSparseBases.WeightedAsymptotic
