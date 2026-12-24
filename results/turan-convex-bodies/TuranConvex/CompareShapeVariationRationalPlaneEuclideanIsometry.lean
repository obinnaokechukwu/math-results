module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TuranConvex.CompareShapeVariationRationalPlaneFiniteInner
import Mathlib.Tactic.Ring

public section
open scoped BigOperators

namespace TuranConvex

/-- The rational coordinate-plane rotation is an actual linear isometric
equivalence of the manuscript's ambient Euclidean space. -/
theorem compareShapeVariation_rationalPlaneEuclideanIsometry
    (d : ℕ) (i j : Fin d) (hij : i ≠ j) (t : ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let a := (4 - t ^ 2) / (4 + t ^ 2)
    let b := (t * 4) / (4 + t ^ 2)
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ (x : E) (k : Fin d),
      Q x k = if k = i then a * x i + b * x j else
        if k = j then a * x j - b * x i else x k := by
  let E := EuclideanSpace ℝ (Fin d)
  let a : ℝ := (4 - t ^ 2) / (4 + t ^ 2)
  let b : ℝ := (t * 4) / (4 + t ^ 2)
  let R (x : Fin d → ℝ) (k : Fin d) :=
    if k = i then a * x i + b * x j else
      if k = j then a * x j - b * x i else x k
  let L : E →ₗ[ℝ] E :=
    { toFun := fun x => WithLp.toLp 2 (R x.ofLp)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro k
        change R (fun l => x l + y l) k = R x.ofLp k + R y.ofLp k
        dsimp only [R]
        split_ifs
        all_goals ring
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro k
        change R (fun l => c * x l) k = c * R x.ofLp k
        dsimp only [R]
        split_ifs
        all_goals ring }
  have hInner (x y : E) : inner ℝ (L x) (L y) = inner ℝ x y := by
    calc
      inner ℝ (L x) (L y) = ∑ k : Fin d, inner ℝ (L x k) (L y k) :=
        PiLp.inner_apply (L x) (L y)
      _ = ∑ k : Fin d, inner ℝ (x k) (y k) := by
        simp only [Real.inner_apply]
        exact compareShapeVariation_rationalPlaneFiniteInner i j hij t x.ofLp y.ofLp
      _ = inner ℝ x y := (PiLp.inner_apply x y).symm
  let I : E →ₗᵢ[ℝ] E := L.isometryOfInner hInner
  have hsurj : Function.Surjective I :=
    LinearMap.injective_iff_surjective.mp (show Function.Injective L from I.injective)
  refine ⟨LinearIsometryEquiv.ofSurjective I hsurj, ?_⟩
  intro x k
  rw [LinearIsometryEquiv.coe_ofSurjective]
  rfl

end TuranConvex
