module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Erdos1189
open Filter MeasureTheory intervalIntegral
open scoped Topology

/-- If a locally integrable f is asymptotic to the positive derivative of
an eventually unbounded primitive G, the integral of f is asymptotic to G.
Proved by quantitative tail inequalities; no differentiability of f assumed. -/
theorem integral_growth_ratio (f G d : ℝ→ℝ)
    (hf : ∀ a b:ℝ, IntervalIntegrable f volume a b)
    (hd : ∀ a b:ℝ, 2≤a→a≤b→IntervalIntegrable d volume a b)
    (hD : ∀ x≥2,HasDerivAt G (d x) x)
    (hPos : ∀ᶠ x in atTop,0<d x)
    (hTop : Tendsto G atTop atTop)
    (hRatio : Tendsto (fun x=>f x/d x) atTop (𝓝 1)) :
    Tendsto (fun x=>(∫ t in 2..x,f t)/G x) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ:=ε/4
  have hδ:0<δ:=by dsimp [δ];linarith
  have hErr : ∀ᶠ x in atTop, |f x/d x-1|<δ := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hRatio δ hδ)
  obtain ⟨A,hA⟩:=eventually_atTop.mp (hErr.and hPos)
  let a:=max A 2
  have ha2 : 2≤a:=le_max_right _ _
  have haA : A≤a:=le_max_left _ _
  have hBound (t:ℝ) (ht:a≤t) : (1-δ)*d t≤f t ∧ f t≤(1+δ)*d t := by
    obtain ⟨herr,hp⟩:=hA t (haA.trans ht)
    obtain ⟨h1,h2⟩:=abs_lt.mp herr
    constructor
    · apply (le_div_iff₀ hp).mp
      linarith
    · apply (div_le_iff₀ hp).mp
      linarith
  let C:=|(∫ t in 2..a,f t)-G a|+δ*|G a|
  have hC : 0≤C:=add_nonneg (abs_nonneg _) (mul_nonneg hδ.le (abs_nonneg _))
  filter_upwards [eventually_ge_atTop a,(tendsto_atTop.mp hTop (C/δ+1))] with x hx hg
  have hgpos : 0<G x:=by
    have hcd:0≤C/δ:=div_nonneg hC hδ.le
    linarith
  have hCsmall : C<δ*G x:=by
    have hcd := (div_lt_iff₀ hδ).mp (show C/δ<G x by linarith)
    simpa only [mul_comm] using hcd
  have hInt : (∫ t in a..x,d t)=G x-G a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact hD t (ha2.trans ht.1)
    · exact hd a x ha2 hx
  have hLo : (1-δ)*(G x-G a)≤∫ t in a..x,f t := by
    rw [←hInt,←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hx ((hd a x ha2 hx).const_mul _) (hf a x) (fun t ht=>(hBound t ht.1).1)
  have hHi : (∫ t in a..x,f t)≤(1+δ)*(G x-G a) := by
    rw [←hInt,←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hx (hf a x) ((hd a x ha2 hx).const_mul _) (fun t ht=>(hBound t ht.1).2)
  have hSplit := intervalIntegral.integral_add_adjacent_intervals (hf 2 a) (hf a x)
  have hAbs1 := le_abs_self ((∫ t in 2..a,f t)-G a)
  have hAbs2 := neg_abs_le ((∫ t in 2..a,f t)-G a)
  have hAbs3 := mul_le_mul_of_nonneg_left (le_abs_self (G a)) hδ.le
  have hAbs4 := mul_le_mul_of_nonneg_left (neg_abs_le (G a)) hδ.le
  have hUpper : (∫ t in 2..x,f t)-G x≤C+δ*G x := by
    dsimp only [C]
    nlinarith [hHi,hSplit,hAbs1,hAbs4]
  have hLower : -(C+δ*G x)≤(∫ t in 2..x,f t)-G x := by
    dsimp only [C]
    nlinarith [hLo,hSplit,hAbs2,hAbs3]
  have hEq : (∫ t in 2..x,f t)/G x-1=((∫ t in 2..x,f t)-G x)/G x := by
    field_simp [hgpos.ne']
  rw [Real.dist_eq,hEq,abs_div,abs_of_pos hgpos]
  apply (div_lt_iff₀ hgpos).mpr
  rw [abs_lt]
  dsimp only [δ] at hCsmall hUpper hLower
  constructor <;> nlinarith

end Erdos1189
