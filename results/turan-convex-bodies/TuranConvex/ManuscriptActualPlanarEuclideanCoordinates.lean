module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory

namespace TuranConvex

/-- Coordinate flattening used for the literal planar certificate:
standard Euclidean Haar volume maps to the literal product Lebesgue measure. -/
@[expose] public noncomputable def manuscriptPlanarEuclideanCoords
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (x.ofLp 0,x.ofLp 1)

public theorem manuscript_actual_planar_euclidean_coordinates :
    MeasurePreserving manuscriptPlanarEuclideanCoords ∧
    Function.Surjective manuscriptPlanarEuclideanCoords ∧
    (∀ x y : EuclideanSpace ℝ (Fin 2),
      inner ℝ x y = (manuscriptPlanarEuclideanCoords x).1*(manuscriptPlanarEuclideanCoords y).1+
        (manuscriptPlanarEuclideanCoords x).2*(manuscriptPlanarEuclideanCoords y).2) ∧
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      manuscriptPlanarEuclideanCoords (t • x) = t • manuscriptPlanarEuclideanCoords x) := by
  refine ⟨?_,?_,?_,?_⟩
  · have h := (volume_preserving_finTwoArrow ℝ).comp
      (PiLp.volume_preserving_ofLp (ι := Fin 2))
    exact h
  · intro z
    refine ⟨WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then z.1 else z.2),?_⟩
    apply Prod.ext
    · rfl
    · change (if (1:Fin 2) = 0 then z.1 else z.2) = z.2
      exact ite_eq_right (t := z.1) (by decide : (1:Fin 2) ≠ 0)
  · intro x y
    rw [PiLp.inner_apply,Fin.sum_univ_two]
    simp only [RCLike.inner_apply,manuscriptPlanarEuclideanCoords,RCLike.conj_to_real]
    ring
  · intro t x
    rfl

end TuranConvex
