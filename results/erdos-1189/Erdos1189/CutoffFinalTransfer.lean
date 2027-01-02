module
public import Erdos1189.CutoffConcentration
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

theorem full_cutoff_partition (hD:CutoffDensityProfile cutoffRoster) (z:ℝ) (hz:0<z) :
    Tendsto (fun x:ℕ=>Real.log (cutoffFamilyWeight (cutoffRoster x) z)/(x:ℝ)) atTop
      (𝓝 ((1-Real.log 2)*Real.log (1+z))) :=
  cutoff_partition_limit cutoffRoster cutoff_roster_subset_available hD z hz

theorem high_cutoff_partition (γ:ℝ) (hD:CutoffDensityProfile (fun x=>highCutoffRoster x γ)) (z:ℝ) (hz:0<z) :
    Tendsto (fun x:ℕ=>Real.log (cutoffFamilyWeight (highCutoffRoster x γ) z)/(x:ℝ)) atTop
      (𝓝 ((1-Real.log 2)*Real.log (1+z))) :=
  cutoff_partition_limit (fun x=>highCutoffRoster x γ)
    (fun x S hS=>cutoff_roster_subset_available x S (Finset.mem_filter.mp hS).1) hD z hz

theorem full_cutoff_concentration (hD:CutoffDensityProfile cutoffRoster) (z ε:ℝ) (hz:0<z) (he:0<ε) :
    ∃ δ:ℝ,0<δ∧∀ᶠ x:ℕ in atTop,
      cutoffTailProbability (cutoffRoster x) z ((cutoffRoster x).filter (fun S=>|(S.card:ℝ)/(x:ℝ)-(1-Real.log 2)*z/(1+z)| > ε))≤
        2*Real.exp (-δ*(x:ℝ)) :=
  cutoff_exponential_concentration cutoffRoster cutoff_roster_subset_available hD z ε hz he

theorem high_cutoff_concentration (γ:ℝ) (hD:CutoffDensityProfile (fun x=>highCutoffRoster x γ))
    (z ε:ℝ) (hz:0<z) (he:0<ε) :
    ∃ δ:ℝ,0<δ∧∀ᶠ x:ℕ in atTop,
      cutoffTailProbability (highCutoffRoster x γ) z ((highCutoffRoster x γ).filter (fun S=>|(S.card:ℝ)/(x:ℝ)-(1-Real.log 2)*z/(1+z)| > ε))≤
        2*Real.exp (-δ*(x:ℝ)) :=
  cutoff_exponential_concentration (fun x=>highCutoffRoster x γ)
    (fun x S hS=>cutoff_roster_subset_available x S (Finset.mem_filter.mp hS).1) hD z ε hz he

theorem cutoff_variable_count (hD:CutoffDensityProfile cutoffRoster) :
    Tendsto (fun x:ℕ=>Real.log ((cutoffRoster x).card:ℝ)/(x:ℝ)) atTop
      (𝓝 ((1-Real.log 2)*Real.log 2)) := by
  have h:=full_cutoff_partition hD 1 (by norm_num)
  simpa [cutoffFamilyWeight,show (1:ℝ)+1=2 by norm_num] using h

theorem cutoff_variable_count_base_two (hD:CutoffDensityProfile cutoffRoster) :
    Tendsto (fun x:ℕ=>Real.log ((cutoffRoster x).card:ℝ)/((x:ℝ)*Real.log 2)) atTop
      (𝓝 (1-Real.log 2)) := by
  have h2:0<Real.log 2:=Real.log_pos (by norm_num)
  have h:= (cutoff_variable_count hD).div_const (Real.log 2)
  rw [mul_div_cancel_right₀ _ h2.ne'] at h
  simpa only [div_div] using h

end Erdos1189
