module
public import TuranConvex.CompareShapeVariationManuscriptEuclideanSphereIsometry
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.CompareShapeVariationUnitSphereIsometryTransitive

public section
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace TuranConvex

theorem compareShapeVariation_manuscriptEuclideanAngularEvenMoment_radialize
    (d : ℕ) (hd : 0 < d) (j : ℕ)
    (v : sphere (0:EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    (∫ θ : sphere (0:E) 1, (inner ℝ x (θ:E))^(2*j) ∂σ) =
      (∫ θ : sphere (0:E) 1, (inner ℝ (v:E) (θ:E))^(2*j) ∂σ) * ‖x‖^(2*j) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let F := fun (z : E) (θ : sphere (0:E) 1) => (inner ℝ z (θ:E))^(2*j)
  change (∫ θ, F x θ ∂σ) = (∫ θ, F (v:E) θ ∂σ) * ‖x‖^(2*j)
  by_cases hj : j=0
  · simp only [F,hj,Nat.mul_zero,pow_zero,mul_one]
  by_cases hx : x=0
  · have hdeg : 2*j ≠ 0 := Nat.mul_ne_zero (by decide) hj
    simp only [F,hx,inner_zero_left,norm_zero,zero_pow hdeg,integral_zero,mul_zero]
  let r := ‖x‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hx
  let z : sphere (0:E) 1 := ⟨r⁻¹ • x,by
    rw [mem_sphere,dist_eq_norm,sub_zero,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    exact inv_mul_cancel₀ hr⟩
  have hback : r • (z:E) = x := by
    change r • (r⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
  obtain ⟨Q,hQ⟩ := compareShapeVariation_unitSphere_isometryTransitive v z
  let q := compareShapeVariation_sphereIsometry Q
  have hMp : MeasurePreserving q σ σ := compareShapeVariation_manuscriptEuclideanSphere_isometry d hd Q
  have hCont : Continuous (F (z:E)) :=
    (continuous_const.inner continuous_subtypeVal).pow _
  have hh := integral_map hMp.measurable.aemeasurable
    (hCont.measurable.aestronglyMeasurable (μ := Measure.map q σ))
  rw [hMp.map_eq] at hh
  have hRot : (∫ θ, F (z:E) θ ∂σ) = ∫ θ, F (v:E) θ ∂σ := by
    refine hh.trans (integral_congr_ae (Eventually.of_forall fun θ => ?_))
    change (inner ℝ (z:E) (Q (θ:E)))^(2*j) = (inner ℝ (v:E) (θ:E))^(2*j)
    rw [← hQ,Q.inner_map_map]
  have hScale (θ : sphere (0:E) 1) : F x θ = F (z:E) θ * r^(2*j) := by
    change (inner ℝ x (θ:E))^(2*j) = (inner ℝ (z:E) (θ:E))^(2*j) * r^(2*j)
    rw [← hback,real_inner_smul_left,mul_pow,mul_comm (r^(2*j))]
  calc
    _ = ∫ θ, F (z:E) θ * r^(2*j) ∂σ := integral_congr_ae (Eventually.of_forall hScale)
    _ = _ := by rw [integral_mul_const,hRot]

end TuranConvex
