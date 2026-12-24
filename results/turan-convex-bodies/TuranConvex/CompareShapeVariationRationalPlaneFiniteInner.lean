module
public import TuranConvex.CompareShapeVariationRationalPlanePairInner
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section
open scoped BigOperators

namespace TuranConvex

/-- The same rational rotation on two distinct actual finite coordinates
preserves the entire coordinate dot product, including every fixed term. -/
theorem compareShapeVariation_rationalPlaneFiniteInner
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (hij : i ≠ j) (t : ℝ) (x y : ι → ℝ) :
    let a := (4 - t ^ 2) / (4 + t ^ 2)
    let b := (t * 4) / (4 + t ^ 2)
    let R (z : ι → ℝ) (k : ι) :=
      if k = i then a * z i + b * z j else
        if k = j then a * z j - b * z i else z k
    (∑ k, R x k * R y k) = ∑ k, x k * y k := by
  let a : ℝ := (4 - t ^ 2) / (4 + t ^ 2)
  let b : ℝ := (t * 4) / (4 + t ^ 2)
  let R (z : ι → ℝ) (k : ι) :=
    if k = i then a * z i + b * z j else
      if k = j then a * z j - b * z i else z k
  change (∑ k, R x k * R y k) = ∑ k, x k * y k
  let T : Finset ι := Finset.univ.erase i
  have hj : j ∈ T := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hsplit (g : ι → ℝ) :
      (∑ k, g k) = (∑ k ∈ T.erase j, g k) + (g i + g j) := by
    calc
      _ = (∑ k ∈ T, g k) + g i :=
        (Finset.sum_erase_add Finset.univ g (Finset.mem_univ i)).symm
      _ = ((∑ k ∈ T.erase j, g k) + g j) + g i := by
        rw [Finset.sum_erase_add T g hj]
      _ = _ := by rw [add_assoc, add_comm (g j) (g i)]
  have hfix : (∑ k ∈ T.erase j, R x k * R y k) =
      ∑ k ∈ T.erase j, x k * y k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp only [R, ite_eq_right hki, ite_eq_right hkj]
  have hp : R x i * R y i + R x j * R y j = x i * y i + x j * y j := by
    simp only [R, ite_eq_left rfl, ite_eq_right (Ne.symm hij)]
    exact compareShapeVariation_rationalPlanePairInner t (x i) (x j) (y i) (y j)
  rw [hsplit (fun k => R x k * R y k), hsplit (fun k => x k * y k), hfix, hp]

end TuranConvex
