module

public import TuranConvex.Interface
import all TuranConvex.Interface
import TuranConvex.PlancherelCompatibility
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic.NormNum
import TuranConvex.SpectralPositivity
import Mathlib.MeasureTheory.Function.L2Space

/-! # Section 7: exact angular Parseval on actual zero-extended L²(K) -/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace TuranConvex

/-- The ordinary volume L² functions that vanish almost everywhere off
the literal carrier of K. This models exactly zero extension from L²(K),
not topological support or a weakened signed condition. -/
def SamplingL2On {d : ℕ} (K : SymmetricBody d) (g : Ambient d → ℂ) : Prop :=
  MemLp g 2 volume ∧
    ∀ᵐ x ∂(volume : Measure (Ambient d)), x ∉ (K.1 : Set (Ambient d)) → g x = 0

/-- Read the Haar ℒ² membership of the zero-extended function. -/
theorem samplingL2On_memLp {d : ℕ} (K : SymmetricBody d) (g : Ambient d → ℂ)
    (hg : SamplingL2On K g) : MemLp g 2 volume := by
  unfold SamplingL2On at hg
  exact hg.1

/-- Manuscript (parseval), in angular frequency and ordinary Haar volume.
The nonnegative integrals are extended-real so divergent energies cannot
silently satisfy a Bochner equality. Any Borel measure is admitted;
no probability, finiteness, or prior dual witness is imposed. -/
def ExactSampling {d : ℕ} (K : SymmetricBody d) (μ : Measure (Ambient d)) : Prop :=
  ∀ g : Ambient d → ℂ, SamplingL2On K g →
    (∫⁻ ξ, ENNReal.ofReal (‖angularFourier g ξ‖ ^ (2 : ℕ)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ (2 : ℕ)) ∂(volume.restrict (K.1 : Set (Ambient d)))

/-- Replacing a Haar L² representative does not change any actual
pointwise angular Fourier value, even for singular sampling measures. -/
theorem angularFourier_eq_of_volume_aeEq {d : ℕ} (f g : Ambient d → ℂ)
    (hfg : f =ᵐ[volume] g) :
    angularFourier f = angularFourier g := by
  funext ξ
  unfold angularFourier
  apply integral_congr_ae
  filter_upwards [hfg] with x hx
  rw [hx]

/-- Literal zero extension identifies restricted L²(K) with the stated
ordinary Haar L² domain. The restricted function need not be measurable
off K. -/
theorem samplingL2On_indicator_iff {d : ℕ} (K : SymmetricBody d) (g : Ambient d → ℂ) :
    SamplingL2On K ((K.1 : Set (Ambient d)).indicator g) ↔
      MemLp g 2 (volume.restrict (K.1 : Set (Ambient d))) := by
  classical
  let S := (K.1 : Set (Ambient d))
  have hS := K.1.isCompact.measurableSet
  change (MemLp (S.indicator g) 2 volume ∧
    ∀ᵐ x ∂(volume : Measure (Ambient d)), x ∉ S → S.indicator g x = 0) ↔
    MemLp g 2 (volume.restrict S)
  rw [memLp_indicator_iff_restrict hS.nullMeasurableSet]
  exact and_iff_left (Filter.Eventually.of_forall fun x hx ↦ Set.indicator_of_notMem hx _)

private theorem sampling_ae_eq_indicator {d : ℕ} (K : SymmetricBody d)
    (g : Ambient d → ℂ) (hg : SamplingL2On K g) :
    g =ᵐ[volume] (K.1 : Set (Ambient d)).indicator g := by
  classical
  unfold SamplingL2On at hg
  filter_upwards [hg.2] with x hx
  by_cases h : x ∈ (K.1 : Set (Ambient d))
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, hx h]

private theorem sampling_whole_energy {d : ℕ} (K : SymmetricBody d)
    (g : Ambient d → ℂ) (hg : SamplingL2On K g) :
    (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ (2 : ℕ)) ∂(volume : Measure (Ambient d))) =
      ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ (2 : ℕ)) ∂(volume.restrict (K.1 : Set (Ambient d))) := by
  classical
  let S := (K.1 : Set (Ambient d))
  rw [← lintegral_indicator K.1.isCompact.measurableSet]
  apply lintegral_congr_ae
  unfold SamplingL2On at hg
  filter_upwards [hg.2] with x hx
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, hx h]
    simp

/-- The actual angular integral is defined by genuine L¹ on each
bounded-body L² input. -/
theorem samplingL2On_integrable {d : ℕ} (K : SymmetricBody d) (g : Ambient d → ℂ)
    (hg : SamplingL2On K g) : Integrable g volume := by
  let S := (K.1 : Set (Ambient d))
  have hSm : MeasurableSet S := K.1.isCompact.measurableSet
  have hSfin : (volume : Measure (Ambient d)) S < ∞ := K.1.isCompact.measure_lt_top
  let : IsFiniteMeasure ((volume : Measure (Ambient d)).restrict S) :=
    isFiniteMeasure_restrict.mpr hSfin.ne
  have hEq := sampling_ae_eq_indicator K g hg
  have hInd : MemLp (S.indicator g) 2 volume :=
    (memLp_congr_ae hEq).1 (samplingL2On_memLp K g hg)
  have hR : MemLp g 2 (volume.restrict S) :=
    (memLp_indicator_iff_restrict hSm.nullMeasurableSet).1 hInd
  have hInd1 : Integrable (S.indicator g) volume := (integrable_indicator_iff hSm).2
    (MemLp.integrable (by norm_num) hR)
  exact hInd1.congr hEq.symm

/-- Parseval may equivalently be stated on restricted L² representatives
and their literal pointwise indicator extensions, as in the manuscript. -/
theorem exactSampling_iff_zero_extension_parseval {d : ℕ} (K : SymmetricBody d)
    (μ : Measure (Ambient d)) :
    ExactSampling K μ ↔
      ∀ g : Ambient d → ℂ, MemLp g 2 (volume.restrict (K.1 : Set (Ambient d))) →
        (∫⁻ ξ, ENNReal.ofReal
            (‖angularFourier ((K.1 : Set (Ambient d)).indicator g) ξ‖ ^ (2 : ℕ)) ∂μ) =
          ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ (2 : ℕ)) ∂(volume.restrict (K.1 : Set (Ambient d))) := by
  constructor
  · intro H g hg
    let S := (K.1 : Set (Ambient d))
    have hi := H (S.indicator g) ((samplingL2On_indicator_iff K g).2 hg)
    refine hi.trans (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_mem K.1.isCompact.measurableSet (μ := volume)] with x hx
    rw [Set.indicator_of_mem hx]
  · intro H g hg
    let S := (K.1 : Set (Ambient d))
    have hEq := sampling_ae_eq_indicator K g hg
    have hR : MemLp g 2 (volume.restrict S) :=
      (memLp_indicator_iff_restrict K.1.isCompact.measurableSet.nullMeasurableSet).1
        ((memLp_congr_ae hEq).1 (samplingL2On_memLp K g hg))
    rw [angularFourier_eq_of_volume_aeEq g (S.indicator g) hEq]
    exact H g hR

private theorem sampling_angular_continuous {d : ℕ} (g : Ambient d → ℂ)
    (hg : Integrable g volume) : Continuous (angularFourier g) := by
  let a := 2 * Real.pi
  have ha : a ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  have hF : Continuous (𝓕 g : Ambient d → ℂ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg
  have hEq : angularFourier g = fun ξ : Ambient d ↦ (𝓕 g) (a⁻¹ • ξ) := by
    funext ξ
    have hMul : a • (a⁻¹ • ξ) = ξ := by rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
    exact (congrArg (angularFourier g) hMul.symm).trans
      (angularFourier_two_pi g (a⁻¹ • ξ))
  rw [hEq]
  exact hF.comp (continuous_const_smul a⁻¹)

private theorem sampling_sq_ennreal_eq {z : ℂ} :
    ENNReal.ofReal (‖z‖ ^ (2 : ℕ)) = ‖z‖ₑ ^ (2 : ℝ) := by
  rw [ENNReal.rpow_two, pow_two, pow_two, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

private theorem sampling_energy_sq {d : ℕ} (μ : Measure (Ambient d)) (g : Ambient d → ℂ)
    (hg : AEStronglyMeasurable g μ) :
    (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ (2 : ℕ)) ∂μ) = eLpNorm g 2 μ ^ (2 : ℕ) := by
  simp_rw [sampling_sq_ennreal_eq]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hg
  norm_num [ENNReal.rpow_two] at h ⊢
  exact h.symm

/-- Exact sampling gives a genuine frequency-space L² vector with exactly
the norm of the actual zero-extended volume L² vector. -/
theorem exactSampling_spectrum_L2_norm {d : ℕ} (K : SymmetricBody d) (μ : Measure (Ambient d))
    (hμ : ExactSampling K μ) (g : Ambient d → ℂ) (hg : SamplingL2On K g) :
    ∃ hF : MemLp (angularFourier g) 2 μ,
      ‖hF.toLp (angularFourier g)‖ = ‖(samplingL2On_memLp K g hg).toLp g‖ := by
  let hG := samplingL2On_memLp K g hg
  have hF : AEStronglyMeasurable (angularFourier g) μ :=
    (sampling_angular_continuous g (samplingL2On_integrable K g hg)).aestronglyMeasurable
  have hEnergy := (hμ g hg).trans (sampling_whole_energy K g hg).symm
  have hE := hEnergy
  rw [sampling_energy_sq μ (angularFourier g) hF,
    sampling_energy_sq volume g hG.aestronglyMeasurable] at hE
  have hFin : eLpNorm (angularFourier g) 2 μ < ∞ := by
    by_contra h
    have hTop : eLpNorm (angularFourier g) 2 μ = ∞ := top_unique (le_of_not_gt h)
    rw [hTop, pow_two, ENNReal.top_mul_top] at hE
    exact ((ENNReal.mul_lt_top hG.eLpNorm_lt_top hG.eLpNorm_lt_top).ne)
      (by simpa only [pow_two] using hE.symm)
  have hFM : MemLp (angularFourier g) 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2 hFin
  refine ⟨hFM, ?_⟩
  have hReal := congrArg ENNReal.toReal hE
  simp only [ENNReal.toReal_pow] at hReal
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact (pow_left_inj₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (by norm_num : (2 : ℕ) ≠ 0)).1 hReal

/-- Ordinary Haar gives the exact continuous Parseval example only
after the literal (2π)^(-d) angular normalization. -/
theorem exactSampling_angular_haar {d : ℕ} (K : SymmetricBody d) :
    ExactSampling K
      (ENNReal.ofReal ((((2 * Real.pi) ^ d : ℝ))⁻¹) •
        (volume : Measure (Ambient d))) := by
  intro g hg
  let a := 2 * Real.pi
  have ha : 0 < a := mul_pos (by norm_num) Real.pi_pos
  let V := (volume : Measure (Ambient d))
  have hG := samplingL2On_memLp K g hg
  have hF := sampling_angular_continuous g (samplingL2On_integrable K g hg)
  have hMap : Measure.map (fun x : Ambient d ↦ a • x) V =
      ENNReal.ofReal ((a ^ d)⁻¹) • V := by
    rw [Measure.map_addHaar_smul V ha.ne', finrank_euclideanSpace_fin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _))]
  have h1 : Measurable fun ξ : Ambient d ↦ ENNReal.ofReal (‖angularFourier g ξ‖ ^ (2 : ℕ)) :=
    (hF.norm.pow 2).measurable.ennreal_ofReal
  have h2 : Measurable fun x : Ambient d ↦ a • x := (continuous_const_smul a).measurable
  change (∫⁻ ξ, ENNReal.ofReal (‖angularFourier g ξ‖ ^ (2 : ℕ)) ∂
      (ENNReal.ofReal ((a ^ d)⁻¹) • V)) = _
  rw [← hMap, lintegral_map h1 h2]
  change (∫⁻ ξ, ENNReal.ofReal (‖angularFourier g ((2 * Real.pi) • ξ)‖ ^ (2 : ℕ)) ∂V) = _
  simp_rw [angularFourier_two_pi]
  have hEq := (fourier_integrals_eq_L2_ae g (samplingL2On_integrable K g hg) hG).1
  let F : Lp ℂ 2 V := 𝓕 (hG.toLp g)
  have hFNorm : ‖F‖ₑ = ‖hG.toLp g‖ₑ := by
    simpa only [ofReal_norm] using congrArg ENNReal.ofReal (Lp.norm_fourier_eq (hG.toLp g))
  rw [← sampling_whole_energy K g hg]
  calc
    (∫⁻ x, ENNReal.ofReal (‖(𝓕 g) x‖ ^ (2 : ℕ)) ∂V) =
        ∫⁻ x, ENNReal.ofReal (‖F x‖ ^ (2 : ℕ)) ∂V := by
          apply lintegral_congr_ae
          filter_upwards [hEq] with x hx
          change ENNReal.ofReal (‖(𝓕 g) x‖ ^ (2 : ℕ)) =
            ENNReal.ofReal (‖(𝓕 (hG.toLp g) : Lp ℂ 2 V) x‖ ^ (2 : ℕ))
          rw [hx]
    _ = ‖F‖ₑ ^ (2 : ℕ) := by
      rw [sampling_energy_sq V F (Lp.aestronglyMeasurable F), Lp.eNorm_def]
    _ = ‖hG.toLp g‖ₑ ^ (2 : ℕ) := by rw [hFNorm]
    _ = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ (2 : ℕ)) ∂V := by
      rw [sampling_energy_sq V g hG.aestronglyMeasurable, Lp.eNorm_toLp]

end TuranConvex
