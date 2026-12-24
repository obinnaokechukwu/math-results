module
public import TuranConvex.PublishedStatementSurface
import all TuranConvex.Interface
import all TuranConvex.SpectralSampling

public section

namespace TuranPublished
open MeasureTheory Filter
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace
theorem turanConstant_eq_volume_of_angularSpectrum {d : ℕ} (K : SymmetricBody d)
    (freqs : Set (Ambient d)) (hfreqs : IsAngularSpectrumFor K freqs) :
    turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d))) =
      (volume (K.1 : Set (Ambient d))).toReal := by
  exact TuranConvex.turanConstant_eq_volume_of_angularSpectrum K freqs hfreqs
end TuranPublished
