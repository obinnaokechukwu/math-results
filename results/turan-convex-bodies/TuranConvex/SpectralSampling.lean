module

public import TuranConvex.SamplingParseval
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import all TuranConvex.SamplingParseval
import all TuranConvex.Interface
import all TuranConvex.SamplingElementaryAtom
import TuranConvex.SamplingSaturation
import TuranConvex.BodyAutocorrelation
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

public section

open MeasureTheory Filter
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace

namespace TuranConvex

/-- Positive-frequency angular exponential with unit L²(K) normalization;
its conjugate is the kernel printed in the manuscript. -/
noncomputable def angularSpectrumCharacter {d : ℕ} (K : SymmetricBody d)
    (ξ x : Ambient d) : ℂ :=
  ((Real.sqrt ((volume (K.1 : Set (Ambient d))).toReal))⁻¹ : ℝ) *
    Complex.exp (Complex.I * (inner ℝ x ξ : ℂ))

/-- Spectral means an actual complete orthonormal family of the indicated
exponentials in restricted Haar L², not a hypothesis about Fourier sampling. -/
def IsAngularSpectrumFor {d : ℕ} (K : SymmetricBody d) (freqs : Set (Ambient d)) : Prop :=
  freqs.Countable ∧
    ∃ b : HilbertBasis freqs ℂ (Lp ℂ 2 (volume.restrict (K.1 : Set (Ambient d)))),
      ∀ i : freqs, (b i : Ambient d → ℂ) =ᵐ[volume.restrict (K.1 : Set (Ambient d))]
        angularSpectrumCharacter K (i : Ambient d)

/-- The actual countable weighted sum of Dirac measures on the frequency space. -/
noncomputable def angularSpectrumMeasure {d : ℕ} (K : SymmetricBody d) (freqs : Set (Ambient d)) :
    Measure (Ambient d) :=
  Measure.sum (fun i : freqs ↦ ENNReal.ofReal (((volume (K.1 : Set (Ambient d))).toReal)⁻¹) •
    Measure.dirac (i : Ambient d))

private theorem angularSpectrumCharacter_conj {d : ℕ} (K : SymmetricBody d)
    (ξ x : Ambient d) :
    star (angularSpectrumCharacter K ξ x) =
      ((Real.sqrt ((volume (K.1 : Set (Ambient d))).toReal))⁻¹ : ℝ) *
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) := by
  unfold angularSpectrumCharacter
  rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal]

/-- Atomic mass at a frequency in the spectrum: there is exactly one index,
because indexing is by a subtype of actual frequencies. -/
theorem angularSpectrumMeasure_singleton {d : ℕ} (K : SymmetricBody d)
    (freqs : Set (Ambient d)) (i : freqs) :
    angularSpectrumMeasure K freqs ({(i : Ambient d)} : Set (Ambient d)) =
      ENNReal.ofReal (((volume (K.1 : Set (Ambient d))).toReal)⁻¹) := by
  classical
  unfold angularSpectrumMeasure
  rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single i]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · intro j hj
    have hji : (j : Ambient d) ≠ (i : Ambient d) := fun he ↦ hj (Subtype.ext he)
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hji]

/-- Exact angular Parseval from a genuine complete normalized exponential
basis; no Parseval premise is part of the spectrum definition. -/
theorem exactSampling_angularSpectrumMeasure {d : ℕ} (K : SymmetricBody d)
    (freqs : Set (Ambient d)) (hfreqs : IsAngularSpectrumFor K freqs) :
    ExactSampling K (angularSpectrumMeasure K freqs) := by
  obtain ⟨_,b,hb⟩ := hfreqs
  intro g hg
  let S := (K.1 : Set (Ambient d))
  let ν := (volume : Measure (Ambient d)).restrict S
  let V := (volume S).toReal
  let c := (Real.sqrt V)⁻¹
  have hV : 0 < V := (bodyAutocorrelation_identities K).1
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg V)
  have hc2 : c ^ (2 : ℕ) = V⁻¹ := by rw [show c = (Real.sqrt V)⁻¹ from rfl, inv_pow, Real.sq_sqrt hV.le]
  have hgV : MemLp g 2 ν := (samplingL2On_memLp K g hg).mono_measure Measure.restrict_le_self
  let G := hgV.toLp g
  have hS : MeasurableSet S := K.1.isCompact.measurableSet
  have hG0 : G =ᵐ[ν] g := MemLp.coeFn_toLp hgV
  have hCoef (i : freqs) : inner ℂ (b i) G = (c : ℂ) * angularFourier g (i : Ambient d) := by
    rw [L2.inner_def]
    let φ := fun x : Ambient d ↦
      Complex.exp (-Complex.I * (inner ℝ x (i : Ambient d) : ℂ)) * g x
    have hXi : (∫ x, φ x ∂ν) = angularFourier g (i : Ambient d) := by
      change (∫ x in S, φ x) = ∫ x, φ x
      rw [← integral_indicator hS]
      apply integral_congr_ae
      have hg0 := hg
      unfold SamplingL2On at hg0
      filter_upwards [hg0.2] with x hx
      by_cases h : x ∈ S
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]
        change 0 = Complex.exp (-Complex.I * (inner ℝ x (i : Ambient d) : ℂ)) * g x
        rw [hx h,mul_zero]
    calc
      _ = ∫ x, (c : ℂ) * φ x ∂ν := by
        apply integral_congr_ae
        filter_upwards [hb i,hG0] with x hx hxg
        rw [RCLike.inner_apply',hx,hxg]
        change star (angularSpectrumCharacter K (i : Ambient d) x) * g x = (c : ℂ) * φ x
        rw [angularSpectrumCharacter_conj]
        exact mul_assoc _ _ _
      _ = _ := by rw [integral_const_mul,hXi]
  have hCoefSq (i : freqs) : ‖inner ℂ (b i) G‖ ^ (2 : ℕ) =
      V⁻¹ * ‖angularFourier g (i : Ambient d)‖ ^ (2 : ℕ) := by
    rw [hCoef, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hc, hc2]
  have hRight : (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ (2 : ℕ)) ∂ν) =
      ENNReal.ofReal (‖G‖ ^ (2 : ℕ)) := by
    rw [sampling_energy_sq ν g hgV.aestronglyMeasurable, pow_two, pow_two,
      ENNReal.ofReal_mul (norm_nonneg G), ofReal_norm, Lp.eNorm_toLp]
  change (∫⁻ ξ, ENNReal.ofReal (‖angularFourier g ξ‖ ^ (2 : ℕ)) ∂angularSpectrumMeasure K freqs) = _
  rw [hRight, ← b.tsum_norm_inner_sq G,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (b.summable_norm_inner_sq G)]
  unfold angularSpectrumMeasure
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro i
  rw [lintegral_smul_measure,lintegral_dirac,hCoefSq]
  exact (ENNReal.ofReal_mul (inv_nonneg.mpr hV.le)).symm

/-- The actual equality for a spectral body, from the complete basis and its
nonempty frequency set, not from an assumed volume-saturating atom. -/
theorem turanConstant_eq_volume_of_angularSpectrum {d : ℕ} (K : SymmetricBody d)
    (freqs : Set (Ambient d)) (hfreqs : IsAngularSpectrumFor K freqs) :
    turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d))) =
      (volume (K.1 : Set (Ambient d))).toReal := by
  have hSamp := exactSampling_angularSpectrumMeasure K freqs hfreqs
  have hfreqsne : freqs.Nonempty := by
    by_contra he
    let : IsEmpty freqs := ⟨fun i ↦ he ⟨i,i.property⟩⟩
    let S := (K.1 : Set (Ambient d))
    have hB := hSamp (bodyIndicator S) (sampling_bodyIndicator_memLp K)
    have hz : angularSpectrumMeasure K freqs = 0 := Measure.sum_of_isEmpty _
    rw [hz,lintegral_zero_measure] at hB
    have hv : (∫⁻ x in S, ENNReal.ofReal (‖bodyIndicator S x‖ ^ (2 : ℕ))) = volume S := by
      calc
        _ = ∫⁻ x in S, (1 : ℝ≥0∞) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem K.1.isCompact.measurableSet (μ := volume)] with x hx
          change ENNReal.ofReal (‖S.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ (2 : ℕ)) = 1
          rw [Set.indicator_of_mem hx]
          simp
        _ = _ := by simp
    have hv0 : volume S ≠ 0 := by
      intro hh
      have hh' : 0 < (volume S).toReal := (bodyAutocorrelation_identities K).1
      simp [hh] at hh'
    exact hv0 (hB.trans hv).symm
  obtain ⟨ω,hω⟩ := hfreqsne
  exact turanConstant_eq_volume_of_sampling_atom K (angularSpectrumMeasure K freqs) hSamp ω
    (angularSpectrumMeasure_singleton K freqs ⟨ω,hω⟩)

end TuranConvex
