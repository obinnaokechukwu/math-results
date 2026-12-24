module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptSphericalConeInActualAxisProduct
import TuranConvex.ManuscriptSphericalConeAxisProductIntegrable
import TuranConvex.ManuscriptSphericalAxisTangentHaar
import TuranConvex.ManuscriptTransversePolarProductReassociated
import TuranConvex.ManuscriptTransverseWeightedPlaneUnitSector
import Mathlib.MeasureTheory.Integral.Prod

open Set Metric MeasureTheory

namespace TuranConvex

/-- Genuine physical sphere integral reduced to actual transverse
spherical directions and their original weighted two-dimensional sector.
The true integrable cone test pays the change of order. -/
public theorem manuscript_spherical_cone_transverse_weighted_sector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (hDim : 2 ≤ Module.finrank ℝ E) (θ : E) (hθ : ‖θ‖ = 1)
    (f : E → ℂ) (hf : Continuous f) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let S := sphere (0:W) 1
    let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
    let m := Module.finrank ℝ W-1
    let X := fun (ω : S) (z : ℝ × ℝ) => z.1 • θ+z.2 • (ω.val:E)
    (∫ e : sphere (0:E) 1, f (e:E) ∂(volume : Measure E).toSphere) =
      ((Module.finrank ℝ E : ℕ):ℂ) *
        ∫ ω : S, (∫ z in V, z.2^m • f (‖X ω z‖⁻¹ • X ω z))
          ∂(volume : Measure W).toSphere := by
  intro W S V m X
  let μ : Measure W := volume
  let _ : μ.IsAddHaarMeasure := by dsimp [μ]; infer_instance
  let σ := μ.toSphere
  let ν : Measure ℝ := volume
  let U : Set (ℝ × W) := {z | z.1^2+‖z.2‖^2 < 1}
  let L := fun z : ℝ × W => z.1 • θ+(z.2:E)
  let D := fun z : ℝ × W => f (‖L z‖⁻¹ • L z)
  let G := U.indicator D
  have hRank : Module.finrank ℝ W+1 = Module.finrank ℝ E :=
    (manuscript_spherical_axis_tangent_haar θ hθ).1
  have hn : 0 < Module.finrank ℝ W :=
    Nat.pos_of_ne_zero (fun h => by rw [h,zero_add] at hRank; omega)
  let _ : Nontrivial W := Module.finrank_pos_iff.mp hn
  have hG : Integrable G (ν.prod μ) :=
    manuscript_spherical_cone_axis_product_integrable θ hθ f hf
  let R := Ioi (0:ℝ)
  let ρ := Measure.volumeIoiPow m
  let H := fun z : S × (ℝ × R) => G (z.2.1,z.2.2.val • z.1.val)
  obtain ⟨hH,hEq⟩ := manuscript_transverse_polar_product_reassociated μ G hG
  have hPhysical : (∫ z, G z ∂(ν.prod μ)) =
      ∫ ω : S, (∫ z : ℝ × R, G (z.1,z.2.val • ω.val) ∂(ν.prod ρ)) ∂σ := by
    refine hEq.symm.trans ?_
    exact integral_prod H hH
  let P : Set (ℝ × ℝ) := {z | z.1^2+z.2^2 < 1}
  let F := fun (ω : S) (z : ℝ × ℝ) => f (‖X ω z‖⁻¹ • X ω z)
  have hRow (ω : S) :
      (∫ z : ℝ × R, G (z.1,z.2.val • ω.val) ∂(ν.prod ρ)) =
        ∫ z in V, z.2^m • F ω z := by
    have hN : ‖ω.val‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
    have hRowPoint (z : ℝ × R) :
        G (z.1,z.2.val • ω.val) = P.indicator (F ω) (z.1,z.2.val) := by
      have hnz : ‖z.2.val • ω.val‖ = z.2.val := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos z.2.property.out,hN,mul_one]
      have hCut : (z.1,z.2.val • ω.val) ∈ U ↔ (z.1,z.2.val) ∈ P := by
        change z.1^2+‖z.2.val • ω.val‖^2 < 1 ↔ z.1^2+z.2.val^2 < 1
        rw [hnz]
      have hXL : L (z.1,z.2.val • ω.val) = X ω (z.1,z.2.val) := by
        change z.1 • θ+((z.2.val • ω.val:W):E) = z.1 • θ+z.2.val • (ω.val:E)
        rw [Submodule.coe_smul]
      change U.indicator D (z.1,z.2.val • ω.val) = _
      by_cases hz : (z.1,z.2.val) ∈ P
      · rw [indicator_of_mem (hCut.mpr hz),indicator_of_mem hz]
        change f (‖L (z.1,z.2.val • ω.val)‖⁻¹ • L (z.1,z.2.val • ω.val)) =
          f (‖X ω (z.1,z.2.val)‖⁻¹ • X ω (z.1,z.2.val))
        rw [hXL]
      · rw [indicator_of_notMem (fun h => hz (hCut.mp h)),indicator_of_notMem hz]
    calc
      _ = ∫ z : ℝ × R, P.indicator (F ω) (z.1,z.2.val) ∂(ν.prod ρ) :=
        integral_congr_ae (Filter.Eventually.of_forall hRowPoint)
      _ = _ := manuscript_transverse_weighted_plane_unit_sector m (F ω)
  have hUm : MeasurableSet U := (isOpen_lt
    (continuous_fst.pow 2 |>.add (continuous_snd.norm.pow 2)) continuous_const).measurableSet
  calc
    _ = ((Module.finrank ℝ E : ℕ):ℂ) * ∫ z in U, D z ∂(ν.prod μ) :=
      manuscript_spherical_cone_in_actual_axis_product θ hθ f
    _ = ((Module.finrank ℝ E : ℕ):ℂ) * ∫ z, G z ∂(ν.prod μ) := by
      rw [show (∫ z, G z ∂(ν.prod μ)) = ∫ z in U,D z ∂(ν.prod μ) from integral_indicator hUm]
    _ = _ := by
      rw [hPhysical]
      exact congrArg (fun c : ℂ => ((Module.finrank ℝ E : ℕ):ℂ)*c)
        (integral_congr_ae (Filter.Eventually.of_forall hRow))

end TuranConvex
