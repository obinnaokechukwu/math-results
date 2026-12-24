module
public import TuranConvex.CompareShapeVariationManuscriptZonalKernelOrbitDerivative

public section
open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

/-- ABI adapter for the actual geometric orbit output. The measured action
and the ambient action use the identical parameterized isometry Q. -/
theorem compareShapeVariation_manuscriptZonalKernel_ambientOrbitDerivative
    (d : ℕ) (hd : 0 < d)
    (Q : ℝ → (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (f df : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (hf : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f y = F y)
    (U : ℝ → C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (hU : ∀ (t : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1), U t y = F (Q t y))
    (hD : HasDerivAt U df 0)
    (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let K (x y : S) := ((1 + inner ℝ (x:E) (y:E))/2)^n
    let A (v : C(S,ℝ)) (z : S) := (∫ y, K z y*v y ∂σ)/(∫ y, K z y ∂σ)
    HasDerivAt (fun t => A f (compareShapeVariation_sphereIsometry (Q t) x))
      (A df x) 0 := by
  have hCompat (t : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      U t y = f (compareShapeVariation_sphereIsometry (Q t) y) :=
    (hU t y).trans (hf (compareShapeVariation_sphereIsometry (Q t) y)).symm
  exact compareShapeVariation_manuscriptZonalKernel_orbitDerivative d hd Q f df U hCompat hD n x

end TuranConvex
