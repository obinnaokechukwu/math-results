module
public import TuranConvex.CompareShapeVariationRationalPlaneEuclideanIsometry
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TuranConvex.CompareShapeVariationRationalPlaneAmbientOrbit

public section
namespace TuranConvex

/-- One actual orbit, with the exact rational coordinates and all-time
physical velocity, before introducing any sphere measure. -/
theorem compareShapeVariation_rationalPlaneChosenOrbitDerivative
    (d : ℕ) (i j : Fin d) (hij : i ≠ j) :
    let E := EuclideanSpace ℝ (Fin d)
    ∃ Q : ℝ → (E ≃ₗᵢ[ℝ] E),
      (∀ (t : ℝ) (x : E) (k : Fin d),
        let a := (4 - t ^ 2) / (4 + t ^ 2)
        let b := (t * 4) / (4 + t ^ 2)
        Q t x k = if k = i then a * x i + b * x j else
          if k = j then a * x j - b * x i else x k) ∧
      (∀ (t : ℝ) (x : E),
        let D := 4 + t ^ 2
        let a := (((-(2 * t)) * D - (4 - t ^ 2) * (2 * t)) / D ^ 2)
        let b := ((4 * D - (t * 4) * (2 * t)) / D ^ 2)
        let V (k : Fin d) :=
          if k = i then a * x i + b * x j else
            if k = j then a * x j - b * x i else 0
        HasDerivAt (fun s => Q s x) (WithLp.toLp 2 V) t) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Q := fun t : ℝ =>
    Classical.choose (compareShapeVariation_rationalPlaneEuclideanIsometry d i j hij t)
  have hcoord (s : ℝ) (x : E) (k : Fin d) :=
    Classical.choose_spec
      (compareShapeVariation_rationalPlaneEuclideanIsometry d i j hij s) x k
  refine ⟨Q, hcoord, ?_⟩
  intro t x
  let R (s : ℝ) (k : Fin d) :=
    let a := (4 - s ^ 2) / (4 + s ^ 2)
    let b := (s * 4) / (4 + s ^ 2)
    if k = i then a * x i + b * x j else
      if k = j then a * x j - b * x i else x k
  have hEq : (fun s => (WithLp.toLp 2 (R s) : E)) = (fun s => Q s x) := by
    funext s
    apply PiLp.ext
    intro k
    exact (hcoord s x k).symm
  have hD : HasDerivAt (fun s => (WithLp.toLp 2 (R s) : E)) _ t :=
    compareShapeVariation_rationalPlaneAmbientOrbit d i j t x
  rw [hEq] at hD
  exact hD

end TuranConvex
