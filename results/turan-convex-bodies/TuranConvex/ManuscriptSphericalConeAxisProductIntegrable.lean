module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptSphericalAxisTangentHaar
import TuranConvex.ManuscriptSphericalConeTestIntegrable

open Set Metric MeasureTheory

namespace TuranConvex

/-- A continuous ambient test in the literal spherical cone yields an
integrable function on the actual physical axial/transverse Haar product. -/
public theorem manuscript_spherical_cone_axis_product_integrable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (θ : E) (hθ : ‖θ‖ = 1) (f : E → ℂ) (hf : Continuous f) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let U : Set (ℝ × W) := {z | z.1^2+‖z.2‖^2 < 1}
    let L := fun z : ℝ × W => z.1 • θ+(z.2:E)
    Integrable (U.indicator (fun z => f (‖L z‖⁻¹ • L z)))
      ((volume : Measure ℝ).prod (volume : Measure W)) := by
  intro W U L
  let μ : Measure E := volume
  let ρ : Measure (ℝ × W) := volume.prod volume
  let B := ball (0:E) 1
  let G := B.indicator (fun x : E => f (‖x‖⁻¹ • x))
  have hG : Integrable G μ := manuscript_spherical_cone_test_integrable μ f hf
  obtain ⟨_,e,he,_,hE⟩ := manuscript_spherical_axis_tangent_haar θ hθ
  let ep : ℝ × W ≃ᵐ E := (MeasurableEquiv.toLp 2 (ℝ × W)).trans e.toMeasurableEquiv
  have hProd : MeasurePreserving ep ρ μ := hE
  have heL (z : ℝ × W) : ep z = L z := he z.1 z.2
  have hNorm (z : ℝ × W) : ‖L z‖^2 = z.1^2+‖z.2‖^2 := by
    calc
      _ = ‖WithLp.toLp 2 z‖^2 := by
        rw [← heL z]
        exact congrArg (fun t : ℝ => t^2) (e.norm_map _)
      _ = _ := by simpa only [WithLp.toLp_fst,WithLp.toLp_snd,Real.norm_eq_abs,sq_abs]
        using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 z)
  have hB (z : ℝ × W) : L z ∈ B ↔ z ∈ U := by
    change L z ∈ ball (0:E) 1 ↔ z.1^2+‖z.2‖^2 < 1
    rw [mem_ball_zero_iff,← hNorm]
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg (L z)) zero_le_one).symm
  have hEq : G ∘ ep = U.indicator (fun z => f (‖L z‖⁻¹ • L z)) := by
    funext z
    change G (ep z) = U.indicator (fun z => f (‖L z‖⁻¹ • L z)) z
    rw [heL z]
    change B.indicator (fun x : E => f (‖x‖⁻¹ • x)) (L z) = _
    by_cases hz : z ∈ U
    · rw [indicator_of_mem ((hB z).mpr hz),indicator_of_mem hz]
    · rw [indicator_of_notMem (fun h => hz ((hB z).mp h)),indicator_of_notMem hz]
  rw [← hEq]
  exact hProd.integrable_comp_of_integrable hG

end TuranConvex
