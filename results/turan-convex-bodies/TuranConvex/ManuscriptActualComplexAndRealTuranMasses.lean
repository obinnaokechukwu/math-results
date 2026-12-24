module
public import TuranConvex.ManuscriptRealTuranAdmissible
public import TuranConvex.ManuscriptComplexPDRealPart
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import all TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
import TuranConvex.ManuscriptActualOddImaginaryIntegralReal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set
open scoped Pointwise

namespace TuranConvex

@[expose] public def ManuscriptComplexTuranAdmissible {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  Continuous f ∧ ManuscriptComplexPositiveDefinite f ∧ f 0 = 1 ∧
    Function.support f ⊆ (2 : ℝ) • K

@[expose] public noncomputable def manuscriptComplexTuranMasses {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {I | ∃ f, ManuscriptComplexTuranAdmissible K f ∧ (∫ x, f x) = (I : ℂ)}

@[expose] public noncomputable def manuscriptComplexTuranValue {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup (manuscriptComplexTuranMasses K)

public theorem manuscript_actual_complex_and_real_turan_masses_eq
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    manuscriptComplexTuranMasses K = manuscriptRealTuranMasses K := by
  let E := EuclideanSpace ℝ (Fin d)
  ext I
  constructor
  · rintro ⟨f, ⟨hC,hPD,h0,hSupp⟩, hI⟩
    have hK₂ : IsCompact ((2 : ℝ) • K) := hK.image (continuous_const_smul (2 : ℝ))
    have hcS : HasCompactSupport f :=
      hK₂.of_isClosed_subset isClosed_closure (closure_minimal hSupp hK₂.isClosed)
    have hF := manuscript_actual_odd_imaginary_integral_real f
      (hC.integrable_of_hasCompactSupport hcS) (manuscript_complex_PD_im_odd f hPD h0)
    refine ⟨fun x : E => (f x).re, ⟨Complex.continuous_re.comp hC,
      manuscript_complex_PD_real_part f hPD, ?_, ?_⟩, ?_⟩
    · change (f 0).re = 1
      rw [h0,Complex.one_re]
    · intro x hx
      apply hSupp
      exact fun he => hx (by
        change (f x).re = 0
        rw [he,Complex.zero_re])
    · have H := congrArg Complex.re (hF.symm.trans hI)
      exact (by simpa only [Complex.ofReal_re] using H)
  · rintro ⟨f, ⟨hC,hPD,h0,hSupp⟩, hI⟩
    refine ⟨fun x : E => (f x : ℂ), ⟨Complex.continuous_ofReal.comp hC, ?_, ?_, ?_⟩, ?_⟩
    · unfold ManuscriptComplexPositiveDefinite
      unfold ManuscriptRealPositiveDefinite at hPD
      exact hPD
    · change (f 0 : ℂ) = 1
      rw [h0,Complex.ofReal_one]
    · intro x hx
      apply hSupp
      exact fun he => hx (by
        change (f x : ℂ) = 0
        rw [he,Complex.ofReal_zero])
    · rw [integral_complex_ofReal,hI]

public theorem manuscript_actual_complex_and_real_turan_value_eq
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    manuscriptComplexTuranValue K = manuscriptRealTuranValue K :=
  congrArg sSup (manuscript_actual_complex_and_real_turan_masses_eq K hK)

end TuranConvex
