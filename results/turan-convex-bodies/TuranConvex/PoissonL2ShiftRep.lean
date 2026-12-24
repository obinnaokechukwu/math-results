module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory

namespace TuranConvex

@[expose] public noncomputable def poissonL2Shift
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : MemLp f 2 volume)
    (t : EuclideanSpace ℝ (Fin d)) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.compMeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) => x + t)
    (measurePreserving_add_right volume t) (hf.toLp f)

public theorem poissonL2Shift_rep
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : MemLp f 2 volume)
    (t : EuclideanSpace ℝ (Fin d)) :
    poissonL2Shift f hf t =ᵐ[volume] fun x => f (x + t) := by
  let E := EuclideanSpace ℝ (Fin d)
  let p := hf.toLp f
  let A (x : E) := x + t
  have hA : MeasurePreserving A (volume : Measure E) volume := measurePreserving_add_right volume t
  have h₁ : poissonL2Shift f hf t =ᵐ[volume] p ∘ A :=
    Lp.coeFn_compMeasurePreserving p hA
  have h₂ : p ∘ A =ᵐ[volume] f ∘ A :=
    hA.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  exact h₁.trans h₂
end TuranConvex
