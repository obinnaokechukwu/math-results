module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_radial_weighted_energy_transfer
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (n : ℕ) (hdim : Module.finrank ℝ E = n + 1) (R : ℝ → ℝ)
    (hR : Integrable (fun t : ℝ => |t| ^ n * R t)) :
    Integrable (fun x : E => R ‖x‖) μ ∧
      (∫ x : E, R ‖x‖ ∂μ) =
        ((↑(n + 1) : ℝ) * μ.real (closedBall (0 : E) 1)) *
          ∫ t in Ioi (0 : ℝ), t ^ n * R t := by
  have hdim' : Module.finrank ℝ E - 1 = n := by rw [hdim, Nat.add_sub_cancel]
  have hr : IntegrableOn (fun t : ℝ => t ^ n * R t) (Ioi 0) := by
    apply hR.integrableOn.congr_fun _ measurableSet_Ioi
    intro t ht
    change |t| ^ n * R t = t ^ n * R t
    rw [abs_of_pos (mem_Ioi.mp ht)]
  constructor
  · apply (integrable_fun_norm_addHaar μ (f := R)).2
    rw [hdim']
    exact hr
  · rw [integral_fun_norm_addHaar μ R, hdim', hdim,
      μ.addHaar_real_closedBall_eq_addHaar_real_ball]
    simp only [nsmul_eq_mul, smul_eq_mul, mul_assoc]

end TuranConvex
