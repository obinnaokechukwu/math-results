module

public import TuranConvex.CompareShapeVariationLpCompositionContinuity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure

public section

open MeasureTheory

namespace TuranConvex

/-- Strong L² continuity of actual Euclidean translations on the literal
density's L² representative. No Fourier or Gaussian import. -/
theorem compareShapeVariation_euclideanL2Translate_continuous
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : MemLp f 2 volume) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let P := hf.toLp f
    let trans (t : E) : C(E,E) := ⟨fun x => x+t, continuous_id.add continuous_const⟩
    let tr (t : E) : MeasurePreserving (trans t) μ μ :=
      measurePreserving_add_right μ t
    Continuous (fun t => Lp.compMeasurePreserving (trans t) (tr t) P) := by
  intro E μ P trans tr
  have htrans : Continuous trans :=
    ContinuousMap.continuous_of_continuous_uncurry trans (continuous_snd.add continuous_fst)
  let lift (t : E) : {g : C(E,E) // MeasurePreserving g μ μ} := ⟨trans t,tr t⟩
  have hlift : Continuous lift := htrans.subtype_mk _
  have hmain := Lp.compareShapeVariation_compMeasurePreserving_continuous
    μ μ ℂ (p := 2) (by simp)
  exact hmain.comp (continuous_const.prodMk hlift)

end TuranConvex
