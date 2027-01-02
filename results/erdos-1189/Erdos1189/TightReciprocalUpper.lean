module
public import Erdos1189.TightDigitUpper
public import Erdos1189.TightCutoffLoss
public import Erdos1189.TightMatchedBill
public import Erdos1189.ReciprocalExtrema
public import Erdos1189.RelaxedCandidateScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

theorem weightedPrimeScaleY_ratio : Tendsto (fun k:ℕ=>weightedPrimeSum (reciprocalScale (k:ℝ))/(k:ℝ)) atTop (𝓝 1) := by
  have hA:=reciprocalScale_atTop
  have hR : Tendsto (fun k:ℝ=>weightedPrimeScale (reciprocalScale k)/k) atTop (𝓝 1) := by
    simpa only [one_mul,one_pow] using reciprocalScale_weighted_ratio 1 (by norm_num)
  have h := (weightedPrimeSum_ratio.comp hA).mul hR
  rw [one_mul] at h
  have hReal : Tendsto (fun k:ℝ=>weightedPrimeSum (reciprocalScale k)/k) atTop (𝓝 1) := by
    apply h.congr'
    filter_upwards [hA.eventually_gt_atTop (2:ℝ)] with k hk
    have hne:weightedPrimeScale (reciprocalScale k)≠0:=div_ne_zero (pow_ne_zero _ (by linarith)) (mul_ne_zero (by norm_num) (Real.log_pos (by linarith)).ne')
    change weightedPrimeSum (reciprocalScale k)/weightedPrimeScale (reciprocalScale k)*
      (weightedPrimeScale (reciprocalScale k)/k)=weightedPrimeSum (reciprocalScale k)/k
    rw [div_mul_div_cancel₀ hne]
  exact hReal.comp tendsto_natCast_atTop_atTop

/-- At y=floor Y the first-digit rate times k is uniformly bounded.
This converts the o(k) PNT cost error into a genuine o(1) weight error. -/
theorem tight_rate_scale_eventually : ∀ᶠ k:ℕ in atTop,
    let y:=⌊reciprocalScale (k:ℝ)⌋₊
    2≤y ∧ (k:ℝ)*(firstDigitCostRate y:ℝ)≤16 := by
  filter_upwards [reciprocalScale_cutoffs_eventually] with k hSc
  obtain ⟨hk,hL,hY,_,_,_,hYk⟩:=hSc
  let Y:=reciprocalScale (k:ℝ)
  let y:=⌊Y⌋₊
  have hY0:0<Y:=by linarith
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hyfloor:=Nat.lt_floor_add_one Y
  have hylo:Y/2≤(y:ℝ):=by dsimp [y];dsimp [Y] at hyfloor;linarith
  have hyhi:(y:ℝ)≤Y:=Nat.floor_le hY0.le
  have hy2:2≤y:=by exact_mod_cast (show (2:ℝ)≤y by linarith)
  have hyQ:2≤(y:ℝ):=by exact_mod_cast hy2
  have hc : (harmonic (y-1):ℝ)≤2*Real.log (k:ℝ) := by
    have hh:=harmonic_le_one_add_log (y-1)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hh
    have hlog:=Real.log_le_log (by linarith : 0<(y:ℝ)-1) (show (y:ℝ)-1≤k by linarith)
    linarith
  have hDen:Y^2/8≤(y:ℝ)*((y:ℝ)-1):=by
    have hp2:Y/4≤(y:ℝ)-1:=by linarith
    nlinarith [mul_le_mul hylo hp2 (by positivity : 0≤Y/4) (by linarith : 0≤(y:ℝ))]
  have hYsq : Y^2=(k:ℝ)*Real.log (k:ℝ):=Real.sq_sqrt (mul_nonneg hk0.le (by linarith))
  refine ⟨hy2,?_⟩
  unfold firstDigitCostRate
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one]
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (mul_pos (by linarith : 0<(y:ℝ)) (by linarith : 0<(y:ℝ)-1))).mpr
  nlinarith [mul_le_mul_of_nonneg_left hc hk0.le,hYsq]

/-- Uniform tight reciprocal upper estimate, with arbitrary small error.
Both the PNT first-cost error and the large higher-digit tail vanish. -/
theorem tight_reciprocal_upper_eventually (ε:ℝ) (he:0<ε) : ∀ᶠ k:ℕ in atTop,
    ∀ S∈tightRoster k,(reciprocalWeight S:ℝ)≤fullPrimeSum (reciprocalScale (k:ℝ))+ε := by
  obtain ⟨M,hTail⟩:=tightPrimeTail_eventually_small (ε/3) (by linarith)
  have hY:=reciprocalScale_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hR:=Metric.tendsto_nhds.mp weightedPrimeScaleY_ratio (ε/48) (by linarith)
  have hK:= (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (3/ε)
  filter_upwards [tight_rate_scale_eventually,hY.eventually_ge_atTop ((M:ℝ)+1),hR,hK,eventually_ge_atTop (5:ℕ)] with k hRate hYlarge hR hK hk
  intro S hS
  obtain ⟨hI,hCard,hCost⟩:=(tightRoster_spec k S).mp hS
  let Y:=reciprocalScale (k:ℝ)
  let y:=⌊Y⌋₊
  have hy:2≤y:=hRate.1
  have hRateB:(k:ℝ)*(firstDigitCostRate y:ℝ)≤16:=hRate.2
  change (M:ℝ)+1≤Y at hYlarge
  have hyM:M≤y:= (Nat.le_floor_iff (by linarith : 0≤Y)).mpr (by linarith)
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hSnon:S.Nonempty:=coverable_nonempty hI.1
  let r:=S.max' hSnon
  have hr:r∈S:=Finset.max'_mem _ _
  have hrK:k+1≤r:=by
    have hs:S⊆Icc 2 r:=fun n hn=>mem_Icc.mpr ⟨hI.1.1 n hn,Finset.le_max' _ _ hn⟩
    have hc:=card_le_card hs
    rw [hCard,Nat.card_Icc] at hc
    omega
  have hTight:=actual_tight_reciprocal_bill S hI r hr (by rw [hCard,hCost])
  let N:=commonPeriod S
  have hU:=tight_digit_upper N y k hy (by rw [hCost];omega)
  let P:=N.primeFactors\Nat.primesLE y
  have hPr : ∀ p∈P,M<p:=by
    intro p hp
    obtain ⟨hpN,hpy⟩:=mem_sdiff.mp hp
    have hpgt:y<p:=lt_of_not_ge fun h=>hpy (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactors hpN⟩)
    exact hyM.trans_lt hpgt
  have hTail' := hTail P hPr
  have hTailCast : (∑ p∈P,(firstDigitCostRate p:ℝ))≤ε/3 := by
    have heq : (∑ p∈P,(firstDigitCostRate p:ℝ))=∑ p∈P,tightPrimeTail p:=by
      apply sum_congr rfl
      intro p hp
      rw [tightPrimeTail,ite_eq_left (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).two_le]
    exact heq.le.trans hTail'
  have hTightR : (reciprocalWeight S:ℝ)≤(r:ℝ)⁻¹+(digitHarmonicSum N:ℝ):=by
    simpa only [Rat.cast_add,Rat.cast_inv,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr hTight
  have hUR : (digitHarmonicSum N:ℝ)≤fullPrimeSum Y+(firstDigitCostRate y:ℝ)*
      ((k:ℝ)-weightedPrimeSum Y)+∑ p∈P,(firstDigitCostRate p:ℝ) := by
    unfold fullPrimeSum
    rw [weightedPrimeSum_natCast]
    exact_mod_cast hU
  rw [Real.dist_eq] at hR
  have hGap : (k:ℝ)-weightedPrimeSum Y≤(ε/48)*k := by
    have hh:= (abs_lt.mp hR).1
    have hh' : 1-ε/48≤weightedPrimeSum Y/k:=by linarith
    have hm:=(le_div_iff₀ hk0).mp hh'
    nlinarith
  have hRatePos : 0≤(firstDigitCostRate y:ℝ):=by exact_mod_cast firstDigitCostRate_nonneg hy
  have hGapW : (firstDigitCostRate y:ℝ)*((k:ℝ)-weightedPrimeSum Y)≤ε/3 := by
    have h:=mul_le_mul_of_nonneg_left hGap hRatePos
    have hh:=mul_le_mul_of_nonneg_left hRateB (by positivity : 0≤ε/48)
    nlinarith
  have hOmit : (r:ℝ)⁻¹≤ε/3 := by
    have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
    have hrk:(k:ℝ)≤r:=by exact_mod_cast (show k≤r by omega)
    rw [←one_div]
    apply (div_le_iff₀ hr0).mpr
    have hh := (div_le_iff₀ he).mp hK
    nlinarith [mul_le_mul_of_nonneg_right hrk he.le]
  linarith

end Erdos1189
