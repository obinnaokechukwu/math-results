module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped Topology

namespace TuranConvex

public theorem manuscript_boaskac_actual_delta_squared_perturbation_leaves_energy_limit
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (J S : ℕ → ℂ) (hJ : Tendsto J atTop (𝓝 1))
    (W : ℝ) (hS : Tendsto S atTop (𝓝 (W : ℂ)))
    (energy : ℕ → ℝ)
    (hEnergy : ∀ m, energy m = ‖J m‖^2 * ((S m).re + (δ m)^2)) :
    Tendsto energy atTop (𝓝 W) := by
  have J₂ : Tendsto (fun m => ‖J m‖^2) atTop (𝓝 (1 : ℝ)) := by
    have H := (Complex.continuous_normSq.continuousAt (x := (1 : ℂ))).tendsto.comp hJ
    change Tendsto (fun m => Complex.normSq (J m)) atTop (𝓝 (Complex.normSq 1)) at H
    rw [Complex.normSq_one] at H
    exact H.congr (fun m => Complex.normSq_eq_norm_sq (J m))
  have reS : Tendsto (fun m => (S m).re) atTop (𝓝 W) := by
    have H := (Complex.continuous_re.continuousAt (x := (W : ℂ))).tendsto.comp hS
    change Tendsto (fun m => (S m).re) atTop (𝓝 ((W : ℂ).re)) at H
    rw [Complex.ofReal_re] at H
    exact H
  have D₂ : Tendsto (fun m => (δ m)^2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hδ.pow 2
  have B : Tendsto (fun m => (S m).re+(δ m)^2) atTop (𝓝 W) := by
    simpa only [add_zero] using reS.add D₂
  have C : Tendsto (fun m => ‖J m‖^2 * ((S m).re+(δ m)^2)) atTop (𝓝 W) := by
    simpa only [one_mul] using J₂.mul B
  exact C.congr (fun m => (hEnergy m).symm)

end TuranConvex
