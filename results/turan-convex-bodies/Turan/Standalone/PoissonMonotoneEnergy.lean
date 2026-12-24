module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TuranLiteralPoisson

public theorem integrable_nonnegative_limit_of_integrals
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℕ → X → ℝ} {G : X → ℝ} {I : ℝ}
    (hg : ∀ n, Integrable (g n) μ) (hG : AEStronglyMeasurable G μ)
    (hn : ∀ n x, 0 ≤ g n x) (hN : ∀ x, 0 ≤ G x)
    (hm : ∀ x, Monotone fun n => g n x)
    (hl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x)))
    (hi : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 I)) :
    Integrable G μ ∧ (∫ x, G x ∂μ) = I := by
  have hEN : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (G x) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hg n).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun x n m hnm => ENNReal.ofReal_le_ofReal (hm x hnm))
      (ae_of_all _ fun x => (ENNReal.continuous_ofReal.tendsto _).comp (hl x))
  have hEI : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop
      (𝓝 (ENNReal.ofReal I)) := by
    have hparts (n : ℕ) : (∫⁻ x, ENNReal.ofReal (g n x) ∂μ) =
        ENNReal.ofReal (∫ x, g n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hg n) (ae_of_all _ (hn n))).symm
    simp_rw [hparts]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hi
  have hEq := tendsto_nhds_unique hEN hEI
  have hInt : Integrable G μ := by
    refine ⟨hG, (hasFiniteIntegral_iff_norm G).2 ?_⟩
    simp_rw [Real.norm_of_nonneg (hN _), hEq]
    exact ENNReal.ofReal_lt_top
  have hI : 0 ≤ I :=
    ge_of_tendsto' hi fun n => integral_nonneg (hn n)
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hN) hG, hEq, ENNReal.toReal_ofReal hI]
end TuranLiteralPoisson
