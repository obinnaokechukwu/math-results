module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_scaled_real_part_supported_representative
    {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℂ) (c : ℝ)
    (hSupp : tsupport g ⊆ Metric.closedBall 0 1) (h₁ : Integrable g)
    (h₂ : MemLp g 2 volume)
    (hRot : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (g ∘ L) =ᵐ[volume] g) :
    let u := fun x => ((c * (g x).re : ℝ) : ℂ)
    tsupport u ⊆ Metric.closedBall 0 1 ∧ Integrable u ∧ MemLp u 2 volume ∧
      (∀ x, (u x).im = 0) ∧
      ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (u ∘ L) =ᵐ[volume] u := by
  intro u
  let r : EuclideanSpace ℝ (Fin d) → ℂ := fun x => ((g x).re : ℂ)
  have hrM : AEStronglyMeasurable r volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Complex.continuous_re.comp_aestronglyMeasurable h₁.aestronglyMeasurable)
  have hrB : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ‖r x‖ ≤ ‖g x‖ :=
    ae_of_all _ fun x => by
      change ‖((g x).re : ℂ)‖ ≤ ‖g x‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
  have hr₁ : Integrable r := h₁.norm.mono' hrM hrB
  have hr₂ : MemLp r 2 volume := h₂.of_le hrM hrB
  have hu : u = fun x => (c : ℂ) * r x := by
    funext x
    exact Complex.ofReal_mul _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    apply hSupp (subset_closure ?_)
    apply Function.mem_support.mpr
    intro hz
    have hu0 : u x = 0 := by
      change ((c * (g x).re : ℝ) : ℂ) = 0
      rw [hz, Complex.zero_re, mul_zero, Complex.ofReal_zero]
    exact (Function.mem_support.mp hx) hu0
  · rw [hu]
    exact hr₁.const_mul _
  · rw [hu]
    exact hr₂.const_mul _
  · intro x
    exact Complex.ofReal_im _
  · intro L
    filter_upwards [hRot L] with x hx
    change g (L x) = g x at hx
    change ((c * (g (L x)).re : ℝ) : ℂ) = ((c * (g x).re : ℝ) : ℂ)
    rw [hx]

end TuranConvex
