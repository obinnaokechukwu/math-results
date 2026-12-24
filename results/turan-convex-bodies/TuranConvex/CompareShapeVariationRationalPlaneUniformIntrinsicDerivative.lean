module
public import TuranConvex.CompareShapeVariationRationalPlaneIntrinsicFieldJointContinuous
public import TuranConvex.CompareShapeVariationUniformOrbitDerivativeOfScalar
import TuranConvex.CompareShapeVariationRationalPlaneChosenIntrinsicDerivative

public section
open Metric Set

namespace TuranConvex

theorem compareShapeVariation_rationalPlaneUniformIntrinsicDerivative
    (d : ℕ) (i j : Fin d) (hij : i ≠ j)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    ∀ (G : S → E)
      (P : ∀ y : S, E →L[ℝ] LinearMap.ker ((innerSL ℝ (y:E)).toLinearMap)),
    Continuous (fun y : S => F (y:E)) →
    Continuous G →
    (∀ y : S, inner ℝ (G y) (y:E) = 0) →
    (∀ (y : S) (w : E), (P y w : E) = w - inner ℝ (y:E) w • (y:E)) →
    (∀ y : S, HasFDerivAt
      (fun z : LinearMap.ker ((innerSL ℝ (y:E)).toLinearMap) =>
        F ((z:E) + Real.sqrt (1-‖(z:E)‖^2) • (y:E)))
      ((innerSL ℝ (G y)).comp (LinearMap.ker ((innerSL ℝ (y:E)).toLinearMap)).subtypeL) 0) →
    ∃ (Q : ℝ → (E ≃ₗᵢ[ℝ] E)) (U W : ℝ → C(S,ℝ)),
      (∀ (t : ℝ) (x : E) (k : Fin d),
        let a := (4 - t ^ 2) / (4 + t ^ 2)
        let b := (t * 4) / (4 + t ^ 2)
        Q t x k = if k = i then a * x i + b * x j else
          if k = j then a * x j - b * x i else x k) ∧
      (∀ (t : ℝ) (x : S), U t x = F (Q t (x:E))) ∧
      (∀ (t : ℝ) (x : S),
        let D := 4 + t ^ 2
        let a := (((-(2 * t)) * D - (4 - t ^ 2) * (2 * t)) / D ^ 2)
        let b := ((4 * D - (t * 4) * (2 * t)) / D ^ 2)
        let V (k : Fin d) :=
          if k = i then a * (x:E) i + b * (x:E) j else
            if k = j then a * (x:E) j - b * (x:E) i else 0
        W t x = inner ℝ (G (compareShapeVariation_measureFreeSphereAction (Q t) x))
          (WithLp.toLp 2 V : E)) ∧
      HasDerivAt U (W 0) 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := sphere (0:E) 1
  dsimp only
  intro G P hFc hGc hg hP hF
  obtain ⟨Q,hQ,hD⟩ := compareShapeVariation_rationalPlaneChosenIntrinsicDerivative
    d i j hij F G P hg hP hF
  have hJoint := compareShapeVariation_rationalPlaneIntrinsicField_jointContinuous
    d i j Q hQ G hGc
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  let φ : C(ℝ × S,ℝ) :=
    ⟨fun p => F ((compareShapeVariation_measureFreeSphereAction (Q p.1) p.2 : S) : E),
      hFc.comp hJoint.1⟩
  let H (p : ℝ × S) : ℝ :=
    let D := 4 + p.1 ^ 2
    let a := (((-(2 * p.1)) * D - (4 - p.1 ^ 2) * (2 * p.1)) / D ^ 2)
    let b := ((4 * D - (p.1 * 4) * (2 * p.1)) / D ^ 2)
    let V (k : Fin d) :=
      if k = i then a * (p.2:E) i + b * (p.2:E) j else
        if k = j then a * (p.2:E) j - b * (p.2:E) i else 0
    inner ℝ (G (compareShapeVariation_measureFreeSphereAction (Q p.1) p.2))
      (WithLp.toLp 2 V : E)
  let ψ : C(ℝ × S,ℝ) := ⟨H,hJoint.2⟩
  have hScalar (t : ℝ) (x : S) :
      HasDerivAt (fun s => φ (s,x)) (ψ (t,x)) t := hD t x
  refine ⟨Q, (fun t => φ.curry t), (fun t => ψ.curry t), hQ, ?_, ?_, ?_⟩
  · intro t x
    rfl
  · intro t x
    rfl
  · exact compareShapeVariation_compactCurry_derivativeOfScalar φ ψ hScalar

end TuranConvex
