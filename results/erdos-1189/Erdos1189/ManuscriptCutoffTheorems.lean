module
public import Erdos1189.ManuscriptDensityProfile
public import Erdos1189.CutoffFinalTransfer
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology Asymptotics

/-- The coefficient of the actual recurrence polynomial has the fixed
density asymptotic in Theorem 9.1. -/
theorem cutoff_density_equivalent (k:ℕ→ℕ) (t:ℝ) (ht:0<t) (htc:t<1-Real.log 2)
    (hSize:Tendsto (fun x:ℕ=>(k x:ℝ)/(x:ℝ)) atTop (𝓝 t)) :
    (fun x:ℕ=>Real.log (cutoffPolynomial x (k x):ℝ)) ~[atTop]
      (fun x:ℕ=>(1-Real.log 2)*(x:ℝ)*binaryEntropy (t/(1-Real.log 2))) := by
  let c:=1-Real.log 2
  let E:=c*binaryEntropy (t/c)
  have hc:0<c:=density_constant_bounds.1
  have hE:0<E:=mul_pos hc (binaryEntropy_pos (div_pos ht hc) ((div_lt_iff₀ hc).mpr (by simpa only [one_mul] using htc)))
  have h:=cutoff_density_profile k t ht htc hSize
  have hne:∀ᶠ x:ℕ in atTop,(c*(x:ℝ)*binaryEntropy (t/c))≠0:=by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with x hx
    have hx0:0<(x:ℝ):=by exact_mod_cast hx
    exact mul_ne_zero (mul_ne_zero hc.ne' hx0.ne') (binaryEntropy_pos (div_pos ht hc) ((div_lt_iff₀ hc).mpr (by simpa only [one_mul] using htc))).ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr
  have h':=h.div_const E
  change Tendsto (fun x:ℕ=>Real.log (((cutoffRoster x).filter (fun S=>S.card=k x)).card:ℝ)/(x:ℝ)/E) atTop (𝓝 (E/E)) at h'
  rw [div_self hE.ne'] at h'
  apply h'.congr'
  filter_upwards [] with x
  change _=Real.log (cutoffPolynomial x (k x):ℝ)/(c*(x:ℝ)*binaryEntropy (t/c))
  rw [cutoffPolynomial_apply]
  rw [div_div]
  congr 1
  unfold E
  ring

theorem cutoff_density_high_equivalent (γ:ℝ) (hγ:0<γ) (k:ℕ→ℕ) (t:ℝ) (ht:0<t) (htc:t<1-Real.log 2)
    (hSize:Tendsto (fun x:ℕ=>(k x:ℝ)/(x:ℝ)) atTop (𝓝 t)) :
    (fun x:ℕ=>Real.log (((highCutoffRoster x γ).filter (fun S=>S.card=k x)).card:ℝ)) ~[atTop]
      (fun x:ℕ=>(1-Real.log 2)*(x:ℝ)*binaryEntropy (t/(1-Real.log 2))) := by
  let c:=1-Real.log 2
  let E:=c*binaryEntropy (t/c)
  have hc:0<c:=density_constant_bounds.1
  have hE:0<E:=mul_pos hc (binaryEntropy_pos (div_pos ht hc) ((div_lt_iff₀ hc).mpr (by simpa only [one_mul] using htc)))
  have h:=cutoff_density_high_profile γ hγ k t ht htc hSize
  have hne:∀ᶠ x:ℕ in atTop,(c*(x:ℝ)*binaryEntropy (t/c))≠0:=by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with x hx
    have hx0:0<(x:ℝ):=by exact_mod_cast hx
    exact mul_ne_zero (mul_ne_zero hc.ne' hx0.ne') (binaryEntropy_pos (div_pos ht hc) ((div_lt_iff₀ hc).mpr (by simpa only [one_mul] using htc))).ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr
  have h':=h.div_const E
  change Tendsto (fun x:ℕ=>Real.log (((highCutoffRoster x γ).filter (fun S=>S.card=k x)).card:ℝ)/(x:ℝ)/E) atTop (𝓝 (E/E)) at h'
  rw [div_self hE.ne'] at h'
  apply h'.congr'
  filter_upwards [] with x
  change _=Real.log (((highCutoffRoster x γ).filter (fun S=>S.card=k x)).card:ℝ)/(c*(x:ℝ)*binaryEntropy (t/c))
  rw [div_div]
  congr 1
  unfold E
  ring

/-- The actual cutoff polynomial and its high-weight restriction have
the full logarithmic partition limit and exponential concentration. -/
theorem cutoff_partition_polynomial (z:ℝ) (hz:0<z) :
    Tendsto (fun x:ℕ=>Real.log ((cutoffPolynomial x).sum (fun k a=>(a:ℝ)*z^k))/(x:ℝ))
      atTop (𝓝 ((1-Real.log 2)*Real.log (1+z))) := by
  simpa only [←cutoffPolynomial_eval] using full_cutoff_partition cutoff_density_profile z hz

theorem cutoff_partition_high (γ:ℝ) (hγ:0<γ) (z:ℝ) (hz:0<z) :
    Tendsto (fun x:ℕ=>Real.log (cutoffFamilyWeight (highCutoffRoster x γ) z)/(x:ℝ))
      atTop (𝓝 ((1-Real.log 2)*Real.log (1+z))) :=
  high_cutoff_partition γ (cutoff_density_high_profile γ hγ) z hz

theorem cutoff_concentration (z ε:ℝ) (hz:0<z) (he:0<ε) :
    ∃ δ:ℝ,0<δ∧∀ᶠ x:ℕ in atTop,
      cutoffTailProbability (cutoffRoster x) z ((cutoffRoster x).filter (fun S=>|(S.card:ℝ)/(x:ℝ)-(1-Real.log 2)*z/(1+z)| > ε))≤
        2*Real.exp (-δ*(x:ℝ)) :=
  full_cutoff_concentration cutoff_density_profile z ε hz he

theorem cutoff_concentration_high (γ:ℝ) (hγ:0<γ) (z ε:ℝ) (hz:0<z) (he:0<ε) :
    ∃ δ:ℝ,0<δ∧∀ᶠ x:ℕ in atTop,
      cutoffTailProbability (highCutoffRoster x γ) z ((highCutoffRoster x γ).filter (fun S=>|(S.card:ℝ)/(x:ℝ)-(1-Real.log 2)*z/(1+z)| > ε))≤
        2*Real.exp (-δ*(x:ℝ)) :=
  high_cutoff_concentration γ (cutoff_density_high_profile γ hγ) z ε hz he

theorem cutoff_variable_size_count :
    Tendsto (fun x:ℕ=>Real.log ((cutoffRoster x).card:ℝ)/((x:ℝ)*Real.log 2)) atTop
      (𝓝 (1-Real.log 2)) :=
  cutoff_variable_count_base_two cutoff_density_profile

end Erdos1189
