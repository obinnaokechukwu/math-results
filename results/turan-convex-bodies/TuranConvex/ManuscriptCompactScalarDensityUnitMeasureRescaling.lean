module
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_compact_scalar_density_unit_measure_rescaling
    (f : ℝ → ℂ) (q : ℝ) (hq : 0 < q) (hf : Integrable f)
    (hS : Function.support f ⊆ Icc (-q) q) :
    ∃ μ : Measure ℝ, ∃ ρ : ℝ → ℂ, Integrable ρ μ ∧
      (∀ᵐ x ∂μ, |x| ≤ 1) ∧
      (∫ x, ‖ρ x‖ ∂μ) = (∫ x : ℝ, ‖f x‖) ∧
      ∀ t : ℝ, manuscript_scalar_negative_fourier f t =
        ∫ x, ρ x * Complex.exp (((-(x : ℂ)) * Complex.I) * ((q*t : ℝ) : ℂ)) ∂μ := by
  let S := Icc (-q) q
  let μ₀ := (volume : Measure ℝ).restrict S
  let L : ℝ ≃ᵐ ℝ :=
    { toFun := fun x => x/q
      invFun := fun x => q*x
      left_inv := by
        intro x
        change q*(x/q)=x
        rw [mul_comm, div_mul_cancel₀ _ hq.ne']
      right_inv := by
        intro x
        change (q*x)/q=x
        rw [mul_comm, mul_div_cancel_right₀ _ hq.ne']
      measurable_toFun := measurable_id.div_const _
      measurable_invFun := measurable_id.const_mul _ }
  let μ := μ₀.map L
  let ρ := fun x => f (q*x)
  have hρ (x : ℝ) : ρ (L x) = f x := by
    change f (q*(x/q)) = f x
    congr 1
    rw [mul_comm, div_mul_cancel₀ _ hq.ne']
  have hρ₁ : Integrable ρ μ := (integrable_map_equiv L ρ).mpr
    (hf.integrableOn.congr (ae_of_all _ fun x => (hρ x).symm))
  have hUnit : ∀ᵐ x ∂μ, |x| ≤ 1 := by
    have hm : MeasurableSet {x : ℝ | |x| ≤ 1} :=
      measurableSet_le continuous_abs.measurable measurable_const
    apply (ae_map_iff L.measurable.aemeasurable hm).2
    apply (ae_restrict_iff' measurableSet_Icc).2
    refine ae_of_all _ fun x hx => ?_
    change |x/q| ≤ 1
    rw [abs_div, abs_of_pos hq]
    exact (div_le_iff₀ hq).mpr (by rw [one_mul]; exact abs_le.mpr hx)
  have hOutside (x : ℝ) (hx : x ∉ S) : f x = 0 := by
    by_contra hn
    exact hx (hS hn)
  have hNorm : (∫ x, ‖ρ x‖ ∂μ) = ∫ x : ℝ, ‖f x‖ := by
    calc
      _ = ∫ x, ‖ρ (L x)‖ ∂μ₀ := integral_map_equiv L _
      _ = ∫ x in S, ‖f x‖ := integral_congr_ae (ae_of_all _ fun x => congrArg (fun z : ℂ => ‖z‖) (hρ x))
      _ = ∫ x : ℝ, ‖f x‖ := by
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          change (0 : ℝ) = ‖f x‖
          rw [hOutside x hx,norm_zero]
  refine ⟨μ,ρ,hρ₁,hUnit,hNorm,?_⟩
  intro t
  calc
    manuscript_scalar_negative_fourier f t =
        (∫ x in S, f x * Complex.exp ((-(x*t) : ℝ) * Complex.I)) := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        change f x * Complex.exp ((-(x*t) : ℝ) * Complex.I) = 0
        rw [hOutside x hx,zero_mul]
    _ = ∫ x, ρ (L x) * Complex.exp (((-((L x) : ℂ)) * Complex.I) * ((q*t : ℝ) : ℂ)) ∂μ₀ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hPhase : (((-(x*t) : ℝ) : ℂ) * Complex.I) =
          (-(((L x) : ℝ) : ℂ) * Complex.I) * ((q*t : ℝ) : ℂ) := by
        change (((-(x*t) : ℝ) : ℂ) * Complex.I) =
          (-(((x/q : ℝ) : ℂ)) * Complex.I) * ((q*t : ℝ) : ℂ)
        simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_div]
        have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
        calc
          -((x : ℂ) * (t : ℂ)) * Complex.I = -(↑x * Complex.I) * (t : ℂ) := by ring
          _ = -((↑x/(q : ℂ)) * q * Complex.I) * (t : ℂ) := by rw [div_mul_cancel₀ _ hq']
          _ = -(↑x / (q : ℂ)) * Complex.I * (↑q * ↑t) := by ring
      change f x * Complex.exp ((-(x*t) : ℝ) * Complex.I) =
        ρ (L x) * Complex.exp ((-((L x) : ℂ) * Complex.I) * ((q*t : ℝ) : ℂ))
      rw [hρ,hPhase]
    _ = _ := (integral_map_equiv (μ := μ₀) L
      (fun x : ℝ => ρ x * Complex.exp (((-(x : ℂ)) * Complex.I) * ((q*t : ℝ) : ℂ)))).symm

end TuranConvex
