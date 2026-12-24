module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

open scoped Matrix

namespace TuranConvex

public theorem manuscript_original_euclidean_frequency_equiv_exists
    {d : ℕ} (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    ∃ T : E ≃L[ℝ] E, (∀ x ξ : E, inner ℝ (L x) ξ = inner ℝ x (T ξ)) ∧
      LinearMap.det (T : E →ₗ[ℝ] E) = LinearMap.det (L : E →ₗ[ℝ] E) := by
  intro E
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let A : E →ₗ[ℝ] E := L
  let M := LinearMap.toMatrix b b A
  let B : E →ₗ[ℝ] E := Mᵀ.toLin b b
  have hM : LinearMap.toMatrix b b B = Mᵀ := LinearMap.toMatrix_toLin b b Mᵀ
  have hDet : LinearMap.det B = LinearMap.det A := by
    calc
      _ = Matrix.det (LinearMap.toMatrix b b B) := (LinearMap.det_toMatrix b B).symm
      _ = Matrix.det M := by rw [hM,Matrix.det_transpose]
      _ = _ := LinearMap.det_toMatrix b A
  have hNeA : LinearMap.det A ≠ 0 := (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hNeB : LinearMap.det B ≠ 0 := hDet.symm ▸ hNeA
  let T : E ≃L[ℝ] E := (B.equivOfDetNeZero hNeB).toContinuousLinearEquiv
  have hInner (u v : E) :
      inner ℝ u v = (b.repr u : Fin d → ℝ) ⬝ᵥ (b.repr v : Fin d → ℝ) := by
    rw [PiLp.inner_apply]
    simp only [dotProduct,Real.inner_apply,b,OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
  refine ⟨T,?_,hDet⟩
  intro x ξ
  change inner ℝ (A x) ξ = inner ℝ x (B ξ)
  have hAx : (b.repr (A x) : Fin d → ℝ) = M *ᵥ (b.repr x : Fin d → ℝ) :=
    (LinearMap.toMatrix_mulVec_repr b b A x).symm
  have hBξ : (b.repr (B ξ) : Fin d → ℝ) = Mᵀ *ᵥ (b.repr ξ : Fin d → ℝ) :=
    Matrix.repr_toLin b b Mᵀ ξ
  rw [hInner,hInner,hAx,hBξ]
  calc
    _ = (b.repr ξ : Fin d → ℝ) ⬝ᵥ (M *ᵥ (b.repr x : Fin d → ℝ)) := dotProduct_comm _ _
    _ = _ := (Matrix.dotProduct_transpose_mulVec M _ _).symm

end TuranConvex
