module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory

namespace TuranConvex

public theorem manuscript_independent_fin_coordinates_pair
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (n : ℕ) (i j : Fin (n+1)) (hij : i ≠ j) :
    MeasurePreserving (fun x : Fin (n+1) → X => (x i,x j))
      (Measure.pi (fun _ : Fin (n+1) => μ)) (μ.prod μ) := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  let A := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i
  have hA : MeasurePreserving A (Measure.pi (fun _ : Fin (n+1) => μ))
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  let g := fun x : Fin n → X => x k
  have hg : MeasurePreserving g (Measure.pi (fun _ : Fin n => μ)) μ :=
    measurePreserving_eval (fun _ : Fin n => μ) k
  have hB : MeasurePreserving (Prod.map (id : X → X) g)
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) (μ.prod μ) := by
    refine ⟨measurable_id.prodMap hg.measurable,?_⟩
    rw [← Measure.map_prod_map_of_aemeasurable _ _ measurable_id.aemeasurable hg.measurable.aemeasurable,
      Measure.map_id,hg.map_eq]
  have hComp :
      (Prod.map (id : X → X) g) ∘ A = (fun x : Fin (n+1) → X => (x i,x j)) := by
    funext x
    change (x i,x (i.succAbove k)) = (x i,x j)
    rw [hk]
  rw [← hComp]
  exact hB.comp hA

end TuranConvex
