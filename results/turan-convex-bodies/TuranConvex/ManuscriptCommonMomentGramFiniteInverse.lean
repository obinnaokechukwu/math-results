module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_common_moment_Gram_finite_inverse
    {I : Type*} [Fintype I] (M : I → I → ℝ)
    (hPos : ∀ c : I → ℝ, c ≠ 0 → 0 < ∑ i, c i * (∑ j, M i j * c j)) :
    ∃ L : (I → ℝ) →ₗ[ℝ] (I → ℝ), ∀ t : I → ℝ, ∀ i, (∑ j, M i j * L t j) = t i := by
  let A : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun c i => ∑ j, M i j * c j
      map_add' := fun c d => by
        ext i
        simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext i
        change (∑ j, M i j * (r * c j)) = r * ∑ j, M i j * c j
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  have hA : Function.Injective A := by
    intro c d hcd
    by_contra hn
    have hp := hPos (c-d) (sub_ne_zero.mpr hn)
    have hc : A (c-d) = 0 := by rw [map_sub,hcd,sub_self]
    have hzero (i : I) : (∑ j, M i j * (c-d) j) = 0 := congrFun hc i
    simp only [hzero,mul_zero,Finset.sum_const_zero,lt_self_iff_false] at hp
  have hAS : Function.Surjective A := LinearMap.surjective_of_injective hA
  let e := LinearEquiv.ofBijective A ⟨hA,hAS⟩
  refine ⟨e.symm.toLinearMap,?_⟩
  intro t i
  exact congrFun (e.apply_symm_apply t) i

end TuranConvex
