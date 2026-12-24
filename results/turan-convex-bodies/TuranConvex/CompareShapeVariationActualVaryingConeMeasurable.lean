module
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Prod

public section
open MeasureTheory Set Metric

namespace TuranConvex

theorem compareShapeVariation_actualVaryingCone_measurable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (S : Set (sphere (0:E) 1)) (hS : MeasurableSet S)
    (R : sphere (0:E) 1 → ℝ) (hR : Measurable R) :
    MeasurableSet {x : E | ∃ θ ∈ S, ∃ r : ℝ, 0 < r ∧ r ≤ R θ ∧ x = r • (θ:E)} := by
  let e := homeomorphUnitSphereProd E
  let P : Set (sphere (0:E) 1 × Ioi (0:ℝ)) :=
    {p | p.1 ∈ S ∧ (p.2:ℝ) ≤ R p.1}
  let j : (sphere (0:E) 1 × Ioi (0:ℝ)) → E :=
    Subtype.val ∘ e.symm
  have he : MeasurableEmbedding j :=
    (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0:E)).compl).comp
      (Homeomorph.measurableEmbedding e.symm)
  have hP : MeasurableSet P :=
    (measurable_fst hS).inter
      (measurableSet_le (measurable_subtypeVal.comp measurable_snd) (hR.comp measurable_fst))
  have hj (p : sphere (0:E) 1 × Ioi (0:ℝ)) : j p = p.2.val • p.1.val :=
    by simp only [j,e,Function.comp_apply,homeomorphUnitSphereProd_symm_apply_coe]
  have hImage : j '' P =
      {x : E | ∃ θ ∈ S, ∃ r : ℝ, 0 < r ∧ r ≤ R θ ∧ x = r • (θ:E)} := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.1,hp.1,p.2.val,p.2.property,hp.2,hj p⟩
    · rintro ⟨θ,hθ,r,hr,hrR,rfl⟩
      exact ⟨(θ,⟨r,hr⟩),⟨hθ,hrR⟩,hj _⟩
  rw [← hImage]
  exact he.measurableSet_image.mpr hP

end TuranConvex
