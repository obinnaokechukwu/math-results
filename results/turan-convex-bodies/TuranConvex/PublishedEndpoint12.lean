module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.SamplingAtomBound
import all TuranConvex.Interface
import all TuranConvex.SamplingParseval

public section

namespace TuranPublished
open MeasureTheory Filter
open scoped BigOperators ComplexOrder ENNReal Pointwise RealInnerProductSpace Topology
theorem exactSampling_atom_le_inv_turanConstant {d : ℕ} (K : SymmetricBody d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (ω : Ambient d) :
    μ ({ω} : Set (Ambient d)) ≤
      ENNReal.ofReal ((turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d))))⁻¹) := by
  exact TuranConvex.exactSampling_atom_le_inv_turanConstant K μ hμ ω
end TuranPublished
