module
public import TuranConvex.Interface
public import TuranConvex.LocalCriterion
public import TuranConvex.ConcreteStar
public section
open MeasureTheory
open scoped Pointwise
namespace TuranConvex

/-- The specific two-dimensional body in the paper strictly beats its volume. -/
theorem planarStarBody_strict_turan :
    (volume planarStarBody).toReal < turanConstant ((2 : ℝ) • planarStarBody) := by
  obtain ⟨K,hK⟩ := planarStarBody_symmetricBody
  obtain ⟨hsep,hmix,hshort⟩ := planarStarFrequencies_clearance
  obtain ⟨hp,ha,he⟩ := planarStarFrequencies_boundary_data
  rw [← hK] at hp hmix hshort
  have hw := planarStar_boundedWindow
  rw [← hK] at hw
  have H := planar_local_asymptotic_criterion K planarStarFrequencies planarStarAmplitudes
    (fun _ ↦ 0) 0 1 (by decide) hp ha hsep hmix hshort (planarPoint 0 1) he 2 (by norm_num) hw
  simpa only [hK] using H
end TuranConvex
