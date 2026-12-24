module

public import TuranConvex.SamplingParseval
public import TuranConvex.SymmetricVPolytope
import all TuranConvex.SymmetricVPolytope
import TuranConvex.SamplingElementaryAtom
import TuranConvex.SamplingAtomBound
import TuranConvex.BodyAutocorrelation

public section

open MeasureTheory
open scoped ENNReal Pointwise

namespace TuranConvex

/-- A saturated atom of an actual exact sampler forces the original
closed-body Turán value to equal the ordinary volume of K. -/
theorem turanConstant_eq_volume_of_sampling_atom {d : ℕ} (K : SymmetricBody d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (ω : Ambient d)
    (hω : μ ({ω} : Set (Ambient d)) =
      ENNReal.ofReal (((volume (K.1 : Set (Ambient d))).toReal)⁻¹)) :
    turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d))) =
      (volume (K.1 : Set (Ambient d))).toReal := by
  let V := (volume (K.1 : Set (Ambient d))).toReal
  let T := turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d)))
  have hV : 0 < V := (bodyAutocorrelation_identities K).1
  have hVT : V ≤ T := (turanConstant_volume_bounds K).1
  have hT : 0 < T := hV.trans_le hVT
  have hWeak := exactSampling_atom_le_inv_turanConstant K μ hμ ω
  rw [hω] at hWeak
  change ENNReal.ofReal V⁻¹ ≤ ENNReal.ofReal T⁻¹ at hWeak
  have hInv := ENNReal.toReal_mono ENNReal.ofReal_ne_top hWeak
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hV.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le)] at hInv
  exact le_antisymm ((inv_le_inv₀ hV hT).1 hInv) hVT

/-- On the paper's actual strict-failure locus, every atom has strictly
less than the reciprocal body volume, including arbitrary singular μ. -/
theorem exactSampling_atom_lt_inv_volume_of_mem_turanStrictLocus {d : ℕ}
    (K : SymmetricBody d) (hK : K ∈ turanStrictLocus d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (ω : Ambient d) :
    μ ({ω} : Set (Ambient d)) <
      ENNReal.ofReal (((volume (K.1 : Set (Ambient d))).toReal)⁻¹) := by
  refine lt_of_le_of_ne (exactSampling_atom_le_inv_bodyVolume K μ hμ ω) ?_
  intro hω
  have heq := turanConstant_eq_volume_of_sampling_atom K μ hμ ω hω
  change (volume (K.1 : Set (Ambient d))).toReal <
    turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d))) at hK
  exact hK.ne' heq

end TuranConvex
