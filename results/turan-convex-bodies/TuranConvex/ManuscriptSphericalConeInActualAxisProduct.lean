module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptSphericalConeAverageFromHaar
import TuranConvex.ManuscriptSphericalAxisTangentHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Sqrt

open Set Metric MeasureTheory

namespace TuranConvex

/-- Integrate the actual sphere measure through the exact physical axial
and tangent Haar product. The cutoff is the literal Euclidean unit disk
in the axial coordinate and transverse norm. No auxiliary sphere density
or arbitrary rotation is assumed. -/
public theorem manuscript_spherical_cone_in_actual_axis_product
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (θ : E) (hθ : ‖θ‖ = 1) (f : E → ℂ) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let U : Set (ℝ × W) := {z | z.1^2+‖z.2‖^2 < 1}
    let L := fun z : ℝ × W => z.1 • θ + (z.2:E)
    (∫ ω : sphere (0:E) 1, f (ω:E) ∂(volume : Measure E).toSphere) =
      ((Module.finrank ℝ E : ℕ):ℂ) *
        ∫ z in U, f (‖L z‖⁻¹ • L z) ∂((volume : Measure ℝ).prod (volume : Measure W)) := by
  intro W U L
  let ν : Measure E := volume
  let ρ : Measure (ℝ × W) := volume.prod volume
  let B := ball (0:E) 1
  let F := B.indicator (fun x : E => f (‖x‖⁻¹ • x))
  obtain ⟨_,e,he,_,hE⟩ := manuscript_spherical_axis_tangent_haar θ hθ
  let ep : ℝ × W ≃ᵐ E := (MeasurableEquiv.toLp 2 (ℝ × W)).trans e.toMeasurableEquiv
  have hprod : MeasurePreserving ep ρ ν := hE
  have heL (z : ℝ × W) : ep z = L z := he z.1 z.2
  have hNc (z : ℝ × W) : ‖L z‖^2 = z.1^2+‖z.2‖^2 := by
    calc
      _ = ‖WithLp.toLp 2 z‖^2 := by rw [← heL z]; exact congrArg (fun t : ℝ => t^2) (e.norm_map _)
      _ = _ := by simpa only [WithLp.toLp_fst,WithLp.toLp_snd,Real.norm_eq_abs,sq_abs]
        using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 z)
  have hB (z : ℝ × W) : L z ∈ B ↔ z ∈ U := by
    change L z ∈ ball (0:E) 1 ↔ z.1^2+‖z.2‖^2 < 1
    rw [mem_ball_zero_iff,← hNc]
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg (L z)) zero_le_one).symm
  have hUm : MeasurableSet U := (isOpen_lt
    (continuous_fst.pow 2 |>.add (continuous_snd.norm.pow 2)) continuous_const).measurableSet
  have hProd : (∫ x in B, f (‖x‖⁻¹ • x) ∂ν) =
      ∫ z in U, f (‖L z‖⁻¹ • L z) ∂ρ := by
    calc
      _ = ∫ x : E, F x ∂ν := (integral_indicator isOpen_ball.measurableSet).symm
      _ = ∫ z : ℝ × W, F (ep z) ∂ρ := (hprod.integral_comp' F).symm
      _ = ∫ z : ℝ × W, U.indicator (fun y => f (‖L y‖⁻¹ • L y)) z ∂ρ := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun z => ?_
        change F (ep z) = U.indicator (fun y => f (‖L y‖⁻¹ • L y)) z
        rw [heL z]
        change B.indicator (fun x : E => f (‖x‖⁻¹ • x)) (L z) = _
        by_cases hz : z ∈ U
        · rw [indicator_of_mem (hB z |>.mpr hz),indicator_of_mem hz]
        · rw [indicator_of_notMem (fun h => hz ((hB z).mp h)),indicator_of_notMem hz]
      _ = _ := integral_indicator hUm
  let N : ℂ := ((Module.finrank ℝ E:ℕ):ℂ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos.ne' : Module.finrank ℝ E ≠ 0)
  have hI := manuscript_spherical_cone_average_from_haar ν f
  have hC : (∫ x in B, f (‖x‖⁻¹ • x) ∂ν) =
      (∫ ω : sphere (0:E) 1, f (ω:E) ∂ν.toSphere) / N := by
    rw [div_eq_mul_inv]
    exact hI
  have hF := (eq_div_iff hN).mp hC
  rw [hProd,mul_comm] at hF
  exact hF.symm

end TuranConvex
