module
public import Mathlib.LinearAlgebra.Determinant

namespace TuranConvex

/-- Exact determinant of the block triangular derivative in the radial versus
tangential decomposition. The normal derivative may have a tangential part,
which is retained rather than assumed to vanish. -/
public theorem manuscript_radial_tangent_block_det
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a : K) (g : K →ₗ[K] V) (k : V →ₗ[K] V) :
    LinearMap.det
      (LinearMap.coprod ((LinearMap.mulLeft K a).prod g)
        ((0 : V →ₗ[K] K).prod k)) = a * k.det := by
  classical
  let U := Module.Basis.singleton Unit K
  let W := Module.Free.chooseBasis K V
  let A : K →ₗ[K] K := LinearMap.mulLeft K a
  let T : (K × V) →ₗ[K] (K × V) :=
    LinearMap.coprod (A.prod g) ((0 : V →ₗ[K] K).prod k)
  change T.det = a * k.det
  have hA : (LinearMap.fst K K V).comp (T.comp (LinearMap.inl K K V)) = A := by
    ext
    simp [T]
  have hB : (LinearMap.fst K K V).comp (T.comp (LinearMap.inr K K V)) = 0 := by
    ext v
    simp [T]
  have hC : (LinearMap.snd K K V).comp (T.comp (LinearMap.inl K K V)) = g := by
    ext
    simp [T]
  have hD : (LinearMap.snd K K V).comp (T.comp (LinearMap.inr K K V)) = k := by
    ext v
    simp [T]
  have hM : LinearMap.toMatrix (U.prod W) (U.prod W) T =
      Matrix.fromBlocks (LinearMap.toMatrix U U A) 0
        (LinearMap.toMatrix U W g) (LinearMap.toMatrix W W k) := by
    rw [LinearMap.toMatrix_prod_eq_fromBlocks]
    simp only [hA, hB, hC, hD, map_zero]
  rw [← LinearMap.det_toMatrix (U.prod W), hM, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]
  exact congrArg (fun c : K => c * k.det) (LinearMap.det_mulLeft a)

end TuranConvex
