module

public import TuranConvex.ManuscriptPolynomialProfileDecayEnvelope
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory Filter
open scoped Topology

namespace TuranConvex

/-- Claim 2's dominated-convergence step, in the actual ambient
radial realization of the weighted H norm. One fixed integrable
decay envelope works for every parameter. Pointwise continuity
and ordinary measurability suffice; H continuity is a conclusion. -/
public theorem manuscript_tay_profile_strong_continuity_of_decay
    {Θ : Type*} [PseudoMetricSpace Θ]
    (d : ℕ) (κ C : ℝ) (P : Θ → ℝ → ℂ)
    (hM : ∀ θ, Measurable (P θ))
    (hCont : ∀ t, Continuous (fun θ => P θ t))
    (hDecay : ∀ θ (t : ℝ), 0≤t →
      ‖P θ t‖≤C*Real.sqrt (((1+t)^(d+2))⁻¹))
    (θ₀ : Θ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    Tendsto (fun θ => Real.sqrt (κ*∫ ξ : E,
      ‖P θ ‖ξ‖-P θ₀ ‖ξ‖‖^2)) (𝓝 θ₀) (𝓝 0) := by
  intro E
  let e := fun ξ : E => ((1+‖ξ‖)^(d+2))⁻¹
  let B := fun ξ : E => (2*C)^2*e ξ
  let G := fun (θ : Θ) (ξ : E) => ‖P θ ‖ξ‖-P θ₀ ‖ξ‖‖^2
  have he : Integrable e := manuscript_polynomial_profile_decay_envelope d
  have hB : Integrable B := he.const_mul _
  have he0 (ξ : E) : 0≤e ξ := by dsimp only [e]; positivity
  have hG (θ : Θ) : Measurable (G θ) :=
    (((hM θ).comp continuous_norm.measurable).sub
      ((hM θ₀).comp continuous_norm.measurable)).norm.pow_const 2
  have hDom (θ : Θ) (ξ : E) : ‖G θ ξ‖≤B ξ := by
    have hh := (norm_sub_le (P θ ‖ξ‖) (P θ₀ ‖ξ‖)).trans
      (add_le_add (hDecay θ ‖ξ‖ (norm_nonneg _))
        (hDecay θ₀ ‖ξ‖ (norm_nonneg _)))
    have hN : ‖P θ ‖ξ‖-P θ₀ ‖ξ‖‖≤(2*C)*Real.sqrt (e ξ) := by
      refine hh.trans_eq ?_
      change C*Real.sqrt (e ξ)+C*Real.sqrt (e ξ)=(2*C)*Real.sqrt (e ξ)
      ring
    have hp := pow_le_pow_left₀ (norm_nonneg _) hN 2
    rw [mul_pow,Real.sq_sqrt (he0 ξ)] at hp
    change ‖G θ ξ‖≤B ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hp
  have hLim : ∀ᵐ ξ : E, Tendsto (fun θ => G θ ξ) (𝓝 θ₀) (𝓝 (0:ℝ)) := by
    apply ae_of_all
    intro ξ
    have hC : Continuous (fun θ => G θ ξ) :=
      (((hCont ‖ξ‖).sub continuous_const).norm.pow 2)
    have H : Tendsto (fun θ => G θ ξ) (𝓝 θ₀) (𝓝 (G θ₀ ξ)) :=
      hC.continuousAt.tendsto
    have hZero : G θ₀ ξ=0 := by simp [G]
    rw [hZero] at H
    exact H
  have hI := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun θ => (hG θ).aestronglyMeasurable)
    (Eventually.of_forall fun θ => ae_of_all _ (hDom θ))
    hB hLim
  have hI₀ : Tendsto (fun θ => ∫ ξ : E,G θ ξ) (𝓝 θ₀) (𝓝 (0:ℝ)) := by
    simpa only [integral_zero] using hI
  have hScale : Tendsto (fun θ => κ*∫ ξ : E,G θ ξ) (𝓝 θ₀) (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hI₀
  simpa only [Function.comp_def,Real.sqrt_zero,G] using Real.continuous_sqrt.continuousAt.tendsto.comp hScale

end TuranConvex
