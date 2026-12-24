module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Fin
import TuranConvex.ManuscriptBoxMonomialsIndependent
import TuranConvex.ManuscriptEuclideanInnerBallContainsOpenBox
import Mathlib.Tactic.NormNum

open Set Metric
open scoped BigOperators

namespace TuranConvex

public abbrev ManuscriptEvenMultiIndex (d N : ℕ) :=
  {α : Fin d → Fin (N+1) //
    (∑ i : Fin d, (α i : ℕ)) ≤ N ∧ (∑ i : Fin d, (α i : ℕ)) % 2 = 0}

@[expose] public noncomputable def manuscript_even_coordinate_monomial
    {d N : ℕ} (α : ManuscriptEvenMultiIndex d N)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, (x.ofLp i)^((α.val i : Fin (N+1)) : ℕ)

public theorem manuscript_even_monomial_nonzero_on_inner_ball
    {d N : ℕ} (c : ManuscriptEvenMultiIndex d N → ℝ) (hc : c ≠ 0) :
    ∃ x : EuclideanSpace ℝ (Fin d), x ∈ closedBall 0 (1/8) ∧
      (∑ α, c α * manuscript_even_coordinate_monomial α x) ≠ 0 := by
  obtain ⟨ε,hε,hbox⟩ := manuscript_euclidean_inner_ball_contains_open_box d (1/8)
    (by norm_num)
  let p : (Fin d → Fin (N+1)) → Prop :=
    fun α => (∑ i : Fin d, (α i : ℕ)) ≤ N ∧ (∑ i : Fin d, (α i : ℕ)) % 2 = 0
  let C : (Fin d → Fin (N+1)) → ℝ := fun α => if ha : p α then c ⟨α,ha⟩ else 0
  by_contra hNever
  have hC : C = 0 := by
    apply manuscript_box_monomials_independent C ε hε
    intro x hx
    let T := fun α : Fin d → Fin (N+1) =>
      C α * ∏ i : Fin d, (x i)^((α i : Fin (N+1)) : ℕ)
    have hEval :
        (∑ α, T α) =
          ∑ α : ManuscriptEvenMultiIndex d N,
            c α * manuscript_even_coordinate_monomial α (WithLp.toLp 2 x) := by
      calc
        _ = ∑ α ∈ Finset.univ.filter p, T α := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro α _ hα
          have hn : ¬p α := by
            intro hp
            exact hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
          change C α * _ = 0
          simp only [C,dite_eq_right hn,zero_mul]
        _ = ∑ α : Subtype p, T α.val := Finset.sum_subtype _ (by simp [p]) _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro α _
          change C α.val * (∏ i : Fin d, (x i)^(α.val i : ℕ)) =
            c α * (∏ i : Fin d, (x i)^(α.val i : ℕ))
          rw [show C α.val = c α from dite_eq_left α.property]
    change (∑ α, T α) = 0
    rw [hEval]
    by_contra hn
    exact hNever ⟨WithLp.toLp 2 x,hbox x hx,hn⟩
  apply hc
  funext α
  have Ha := congrFun hC α.val
  change C α.val = 0 at Ha
  exact (show C α.val = c α from dite_eq_left α.property).symm.trans Ha

end TuranConvex
