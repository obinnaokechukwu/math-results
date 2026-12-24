module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptTransverseWeightedPlane
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory

namespace TuranConvex

/-- Exact reduction of the genuine transverse weighted Haar radius to
the physical open unit half-disk, retaining the original power density. -/
public theorem manuscript_transverse_weighted_plane_unit_sector (m : ℕ) (f : ℝ × ℝ → ℂ) :
    let R := Ioi (0:ℝ)
    let ρ := (volume : Measure ℝ).prod (Measure.volumeIoiPow m)
    let D : Set (ℝ × ℝ) := {z | z.1^2+z.2^2 < 1}
    let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
    (∫ z : ℝ × R, D.indicator f (z.1,z.2.val) ∂ρ) =
      ∫ z in V, z.2^m • f z := by
  intro R ρ D V
  let U := (univ : Set ℝ) ×ˢ R
  let J := fun z : ℝ × ℝ => z.2^m • f z
  have hD : MeasurableSet D := (isOpen_lt
    (continuous_fst.pow 2 |>.add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hEq : (fun z : ℝ × ℝ => z.2^m • D.indicator f z) = D.indicator J := by
    funext z
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz,indicator_of_mem hz]
    · rw [indicator_of_notMem hz,indicator_of_notMem hz,smul_zero]
  have hV : U ∩ D = V := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1.2,hz.2⟩
    · exact fun hz => ⟨⟨mem_univ _,hz.1⟩,hz.2⟩
  have h := (manuscript_transverse_weighted_plane m (D.indicator f)).2
  change (∫ z : ℝ × R, D.indicator f (z.1,z.2.val) ∂ρ) =
    ∫ z in U, (fun z : ℝ × ℝ => z.2^m • D.indicator f z) z at h
  rw [hEq,setIntegral_indicator hD,hV] at h
  exact h

end TuranConvex
