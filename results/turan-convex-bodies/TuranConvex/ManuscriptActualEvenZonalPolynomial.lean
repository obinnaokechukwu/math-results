module
public import TuranConvex.CompareShapeVariationManuscriptEuclideanZonalKernelPolynomial
public import TuranConvex.CompareShapeVariationEvenizeAmbientPolynomial
import TuranConvex.CompareShapeVariationNormalizedWeightTransport
import TuranConvex.CompareShapeVariationManuscriptEuclideanSphereIsometry
import Mathlib.Tactic.Ring

public section
open MeasureTheory Metric Set
open scoped ENNReal
namespace TuranConvex

/-- For an even genuine input, the exactly normalized Haar zonal
approximation is represented by a globally even ambient polynomial.
The same approximation, not merely its values on a finite set, is retained. -/
theorem compareShapeVariation_actualEvenZonalPolynomial
    (d : ℕ) (hd : 0 < d) (n : ℕ)
    (x₀ : sphere (0:EuclideanSpace ℝ (Fin d)) 1)
    (f : C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (hf : ∀ y, f (compareShapeVariation_sphereIsometry (LinearIsometryEquiv.neg ℝ) y) = f y) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let K (x y : sphere (0:E) 1) := ((1+inner ℝ (x:E) (y:E))/2)^n
    ∃ P : MvPolynomial (Fin d) ℝ,
      (∀ z : Fin d → ℝ, MvPolynomial.eval (fun i => -z i) P = MvPolynomial.eval z P) ∧
      (∀ x : sphere (0:E) 1, MvPolynomial.eval (fun i => (x:E) i) P =
        (∫ y, K x y*f y ∂σ)/(∫ y, K x y ∂σ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := sphere (0:E) 1
  let μ : Measure E := volume
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let Q : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let q : S → S := compareShapeVariation_sphereIsometry Q
  let K (x : S) : C(S,ℝ) :=
    ⟨fun y => ((1+inner ℝ (x:E) (y:E))/2)^n,
      ((continuous_const.add (continuous_const.inner continuous_subtypeVal)).div_const _).pow _⟩
  let A (x : S) := (∫ y, K x y*f y ∂σ)/(∫ y, K x y ∂σ)
  have hQ := compareShapeVariation_manuscriptEuclideanSphere_isometry d hd Q
  have hA (x : S) : A (q x) = A x := by
    have hK (y : S) : K (q x) (q y) = K x y := by
      change ((1+inner ℝ (Q (x:E)) (Q (y:E)))/2)^n = ((1+inner ℝ (x:E) (y:E))/2)^n
      rw [Q.inner_map_map]
    have h := compareShapeVariation_normalizedWeight_transport σ q hQ (K x) (K (q x)) f hK
    change A (q x) = (∫ y, K x y*f (q y) ∂σ)/(∫ y, K x y ∂σ) at h
    have hEq : (∫ y, K x y*f (q y) ∂σ) = ∫ y, K x y*f y ∂σ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => congrArg (K x y * ·) (show f (q y) = f y from hf y))
    rw [hEq] at h
    exact h
  obtain ⟨P,hP⟩ := compareShapeVariation_manuscriptEuclideanZonalKernel_isPolynomial d hd n x₀ f
  refine ⟨compareShapeVariation_evenizeAmbientPolynomial P, ?_, ?_⟩
  · intro z
    rw [compareShapeVariation_evenizeAmbientPolynomial_eval, compareShapeVariation_evenizeAmbientPolynomial_eval]
    simp only [neg_neg]
    ring
  · intro x
    change MvPolynomial.eval (fun i => (x:E) i) (compareShapeVariation_evenizeAmbientPolynomial P) = A x
    rw [compareShapeVariation_evenizeAmbientPolynomial_eval]
    have hNeg : (fun i => -(x:E) i) = (fun i => ((q x):E) i) := by
      funext i
      rfl
    rw [hNeg]
    have hPx : MvPolynomial.eval (fun i => (x:E) i) P = A x := hP x
    have hPqx : MvPolynomial.eval (fun i => ((q x):E) i) P = A (q x) := hP (q x)
    rw [hPx,hPqx,hA]
    ring

end TuranConvex
