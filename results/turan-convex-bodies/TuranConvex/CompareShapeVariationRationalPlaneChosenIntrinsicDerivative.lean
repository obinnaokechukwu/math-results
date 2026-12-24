module
public import TuranConvex.CompareShapeVariationRationalPlaneChosenOrbitDerivative
public import TuranConvex.CompareShapeVariationUnitSphereCurveIntrinsicChain

public section
open Metric Set

namespace TuranConvex

theorem compareShapeVariation_rationalPlaneChosenIntrinsicDerivative
    (d : ℕ) (i j : Fin d) (hij : i ≠ j)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    ∀ (G : S → E)
      (P : ∀ y : S, E →L[ℝ] LinearMap.ker ((innerSL ℝ (y:E)).toLinearMap)),
    (∀ y : S, inner ℝ (G y) (y:E) = 0) →
    (∀ (y : S) (w : E), (P y w : E) = w - inner ℝ (y:E) w • (y:E)) →
    (∀ y : S, HasFDerivAt
      (fun z : LinearMap.ker ((innerSL ℝ (y:E)).toLinearMap) =>
        F ((z:E) + Real.sqrt (1-‖(z:E)‖^2) • (y:E)))
      ((innerSL ℝ (G y)).comp (LinearMap.ker ((innerSL ℝ (y:E)).toLinearMap)).subtypeL) 0) →
    ∃ Q : ℝ → (E ≃ₗᵢ[ℝ] E),
      (∀ (t : ℝ) (x : E) (k : Fin d),
        let a := (4 - t ^ 2) / (4 + t ^ 2)
        let b := (t * 4) / (4 + t ^ 2)
        Q t x k = if k = i then a * x i + b * x j else
          if k = j then a * x j - b * x i else x k) ∧
      (∀ (t : ℝ) (x : S),
        let D := 4 + t ^ 2
        let a := (((-(2 * t)) * D - (4 - t ^ 2) * (2 * t)) / D ^ 2)
        let b := ((4 * D - (t * 4) * (2 * t)) / D ^ 2)
        let V (k : Fin d) :=
          if k = i then a * (x:E) i + b * (x:E) j else
            if k = j then a * (x:E) j - b * (x:E) i else 0
        let y : S := ⟨Q t (x:E), by
          have hx : (x:E) ∈ sphere (0:E) 1 := x.property
          have hxnorm : ‖(x:E)‖ = 1 := by
            simpa only [mem_sphere, dist_eq_norm, sub_zero] using hx
          change Q t (x:E) ∈ sphere (0:E) 1
          rw [mem_sphere, dist_eq_norm, sub_zero, (Q t).norm_map]
          exact hxnorm⟩
        HasDerivAt (fun s => F (Q s (x:E)))
          (inner ℝ (G y)
            (WithLp.toLp 2 V : E)) t) := by
  let E := EuclideanSpace ℝ (Fin d)
  dsimp only
  intro G P hg hP hF
  obtain ⟨Q,hcoord,hD⟩ := compareShapeVariation_rationalPlaneChosenOrbitDerivative d i j hij
  refine ⟨Q,hcoord,?_⟩
  intro t x
  have hx : (x:E) ∈ sphere (0:E) 1 := x.property
  have hunit (s : ℝ) : ‖Q s (x:E)‖ = 1 := by
    rw [(Q s).norm_map]
    simpa only [mem_sphere, dist_eq_norm, sub_zero] using hx
  let y : sphere (0:E) 1 := ⟨Q t (x:E), by
    simpa only [mem_sphere,dist_eq_norm,sub_zero] using hunit t⟩
  exact compareShapeVariation_unitSphereCurve_intrinsicChain
    (fun s => Q s (x:E)) t _ (G y) F (hD t (x:E)) hunit
    (hg y) (P y) (hP y) (hF y)

end TuranConvex
