module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Continuous
import TuranConvex.CompareShapeVariationRationalPlaneActionJointContinuous
import TuranConvex.CompareShapeVariationRationalPlaneVelocityJointContinuous

public section
open Metric Set

namespace TuranConvex

/-- The literal unit-sphere action, with no measure import. -/
@[expose] def compareShapeVariation_measureFreeSphereAction
    {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨Q (x : EuclideanSpace ℝ (Fin d)), by
    have hx := x.property
    rw [mem_sphere, dist_eq_norm, sub_zero, Q.norm_map]
    simpa only [mem_sphere, dist_eq_norm, sub_zero] using hx⟩

/-- The actual physical scalar orbit derivative field is jointly continuous
for a continuous intrinsic gradient. -/
theorem compareShapeVariation_rationalPlaneIntrinsicField_jointContinuous
    (d : ℕ) (i j : Fin d)
    (Q : ℝ → (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hQ : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d),
      let a := (4 - t ^ 2) / (4 + t ^ 2)
      let b := (t * 4) / (4 + t ^ 2)
      Q t x k = if k = i then a * x i + b * x j else
        if k = j then a * x j - b * x i else x k)
    (G : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (hG : Continuous G) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let D (t : ℝ) := 4 + t ^ 2
    let a (t : ℝ) := (((-(2 * t)) * D t - (4 - t ^ 2) * (2 * t)) / (D t) ^ 2)
    let b (t : ℝ) := ((4 * D t - (t * 4) * (2 * t)) / (D t) ^ 2)
    let V (p : ℝ × E) : E := WithLp.toLp 2 (fun k : Fin d =>
      if k = i then a p.1 * p.2 i + b p.1 * p.2 j else
        if k = j then a p.1 * p.2 j - b p.1 * p.2 i else 0)
    Continuous (fun p : ℝ × S => compareShapeVariation_measureFreeSphereAction (Q p.1) p.2) ∧
    Continuous (fun p : ℝ × S =>
      inner ℝ (G (compareShapeVariation_measureFreeSphereAction (Q p.1) p.2))
        (V (p.1,(p.2:E)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := sphere (0:E) 1
  let R (p : ℝ × E) : E :=
    WithLp.toLp 2 (fun k : Fin d =>
      let a := (4 - p.1 ^ 2) / (4 + p.1 ^ 2)
      let b := (p.1 * 4) / (4 + p.1 ^ 2)
      if k = i then a * p.2 i + b * p.2 j else
        if k = j then a * p.2 j - b * p.2 i else p.2 k)
  have hR : Continuous R := compareShapeVariation_rationalPlaneAction_jointContinuous d i j
  have hEq : R = (fun p : ℝ × E => Q p.1 p.2) := by
    funext p
    apply PiLp.ext
    intro k
    exact (hQ p.1 p.2 k).symm
  have hRQ : Continuous (fun p : ℝ × E => Q p.1 p.2) := hEq ▸ hR
  have hLift : Continuous (fun p : ℝ × S => (p.1,(p.2:E))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hAction : Continuous (fun p : ℝ × S =>
      compareShapeVariation_measureFreeSphereAction (Q p.1) p.2) :=
    (hRQ.comp hLift).subtype_mk _
  refine ⟨hAction, ?_⟩
  have hV := (compareShapeVariation_rationalPlaneVelocity_jointContinuous d i j).comp hLift
  exact (hG.comp hAction).inner hV

end TuranConvex
