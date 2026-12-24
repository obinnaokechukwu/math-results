module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public section
open MeasureTheory Set Metric Filter
open scoped Pointwise

namespace TuranConvex

theorem compareShapeVariation_fixedUnitCone_closed_eq_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : Set (sphere (0:E) 1)) :
    μ {x : E | ∃ θ ∈ S, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ x = r • (θ:E)} =
      μ (Ioo (0:ℝ) 1 • ((↑) '' S : Set E)) := by
  have hnull : μ (sphere (0:E) 1) = 0 :=
    Measure.addHaar_sphere_of_ne_zero μ (0:E) one_ne_zero
  have hae : ∀ᵐ x ∂μ, x ∉ sphere (0:E) 1 := by
    have hset : {x : E | x ∈ sphere (0:E) 1} = sphere (0:E) 1 :=
      Set.ext (fun _ => Iff.rfl)
    simpa only [ae_iff, not_not, hset] using hnull
  apply measure_congr
  filter_upwards [hae] with x hx
  constructor
  · rintro ⟨θ,hθ,r,hr,hr₁,hrx⟩
    have hlt : r < 1 := by
      refine lt_of_le_of_ne hr₁ ?_
      intro he
      apply hx
      have hxθ : x = (θ:E) := by simpa only [he,one_smul] using hrx
      rw [hxθ]
      exact θ.property
    exact ⟨r,⟨hr,hlt⟩,(θ:E),⟨θ,hθ,rfl⟩,hrx.symm⟩
  · rintro ⟨r,hr,y,⟨θ,hθ,rfl⟩,rfl⟩
    exact ⟨θ,hθ,r,hr.1,hr.2.le,rfl⟩

end TuranConvex
