module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.SamplingSaturation
import all TuranConvex.Interface
import all TuranConvex.SamplingParseval
import all TuranConvex.SymmetricVPolytope

public section

namespace TuranPublished
open MeasureTheory
open scoped ENNReal Pointwise
theorem exactSampling_atom_lt_inv_volume_of_mem_turanStrictLocus {d : ℕ}
    (K : SymmetricBody d) (hK : K ∈ turanStrictLocus d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (ω : Ambient d) :
    μ ({ω} : Set (Ambient d)) <
      ENNReal.ofReal (((volume (K.1 : Set (Ambient d))).toReal)⁻¹) := by
  exact TuranConvex.exactSampling_atom_lt_inv_volume_of_mem_turanStrictLocus K hK μ hμ ω
end TuranPublished
