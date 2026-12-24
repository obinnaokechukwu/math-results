module
public import TuranConvex.ManuscriptActualOriginalC2SequenceGainOfC1Rate
import TuranConvex.ManuscriptUniformQuadraticRateOfSubsequence
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped Topology
namespace TuranConvex

/-- The manuscript's full uniform near-ball quadratic little-oh
quantifier, once its actual C¹ gain theorem is established. The
sequence used in the contradiction consists of original bodies,
their intrinsic support fields and true positive C² upper scales.
Absolute gain is controlled, not just one sign. -/
public theorem manuscript_actual_original_C2_uniform_gain_of_C1_rate
    {d : ℕ} (hPath : ManuscriptActualOriginalC1GainRate d) :
    ∀ ε > 0, ∃ δ > 0, ∀ X : ManuscriptActualC2SupportData d,
      X.scale < δ → |manuscriptActualBodyGain X.body| ≤ ε*X.scale^2 := by
  have h := manuscript_uniform_quadratic_rate_of_subsequence
    (fun X : ManuscriptActualC2SupportData d => X.scale)
    (fun X : ManuscriptActualC2SupportData d => |manuscriptActualBodyGain X.body|)
    (by
      intro X hX
      have hLim : Tendsto (fun n => (X n).scale) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          (fun n => (hX n).1.le) (fun n => (hX n).2.le)
      exact manuscript_actual_original_C2_sequence_gain_of_C1_rate hPath X hLim)
  intro ε hε
  obtain ⟨δ,hδ,hResult⟩ := h ε hε
  exact ⟨δ,hδ,fun X hSmall => hResult X X.scale_pos hSmall⟩

end TuranConvex
