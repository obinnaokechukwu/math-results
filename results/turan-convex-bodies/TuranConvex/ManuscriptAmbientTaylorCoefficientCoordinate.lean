module
public import TuranConvex.ManuscriptAmbientTaylorWeightedRayMax
import all TuranConvex.ManuscriptAmbientTaylorWeightedRayMax

open scoped BigOperators

namespace TuranConvex

/-- The single homogeneous degree selected by the actual coordinate. The
proof unfolds only the exact defining weighted core, not a new vector. -/
public theorem manuscript_ambient_taylor_coefficient_at_degree {d N n : ℕ}
    (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin (d+1))) ℂ)
    (hn : n ≤ N) (α : ManuscriptTaylorBox (d+1) N)
    (hD : manuscriptTaylorDegree α = n) :
    (manuscriptAmbientTaylorCoefficientVector p N).ofLp α =
      manuscriptTaylorHomCoeff (p n) hn α := by
  classical
  let j : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  let L := EuclideanSpace.proj (𝕜 := ℝ) α
  let v := fun k : Fin (N+1) =>
    WithLp.toLp 2 (manuscriptTaylorHomCoeff (p k.val) (Nat.le_of_lt_succ k.isLt))
  unfold manuscriptAmbientTaylorCoefficientVector
  change L (∑ k : Fin (N+1), v k) = _
  rw [map_sum,Finset.sum_eq_single j]
  · rfl
  · intro k _ hk
    change manuscriptTaylorHomCoeff (p k.val) (Nat.le_of_lt_succ k.isLt) α = 0
    apply manuscript_taylor_hom_coeff_zero_off_degree
    intro he
    exact hk (Fin.ext (he.symm.trans hD))
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Every per-degree coefficient, including those off that degree, is
bounded by the Euclidean norm of the one actual ambient Taylor vector. -/
public theorem manuscript_ambient_taylor_coefficient_le_vector_norm {d N n : ℕ}
    (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin (d+1))) ℂ)
    (hn : n ≤ N) (α : ManuscriptTaylorBox (d+1) N) :
    ‖manuscriptTaylorHomCoeff (p n) hn α‖ ≤
      ‖manuscriptAmbientTaylorCoefficientVector p N‖ := by
  by_cases hD : manuscriptTaylorDegree α = n
  · rw [← manuscript_ambient_taylor_coefficient_at_degree p hn α hD]
    exact PiLp.norm_apply_le (manuscriptAmbientTaylorCoefficientVector p N) α
  · rw [manuscript_taylor_hom_coeff_zero_off_degree (p n) hn α hD,norm_zero]
    exact norm_nonneg _

end TuranConvex
