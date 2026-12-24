module

public import TuranConvex.SamplingParseval
import all TuranConvex.SamplingParseval
import all TuranConvex.Interface
import TuranConvex.BodyAutocorrelation
import TuranConvex.ShiftedCorrection
import Mathlib.Tactic.NormNum

public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace TuranConvex

private noncomputable def sampling_maskEnergy {d : ℕ} (K : SymmetricBody d) (ω ξ : Ambient d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖angularFourier (bodyIndicator (K.1 : Set (Ambient d))) (ξ - ω)‖ ^ (2 : ℕ))

private theorem sampling_bodyIndicator_memLp {d : ℕ} (K : SymmetricBody d) :
    SamplingL2On K (bodyIndicator (K.1 : Set (Ambient d))) := by
  unfold SamplingL2On bodyIndicator
  refine ⟨memLp_indicator_const 2 K.1.isCompact.measurableSet.nullMeasurableSet 1
    (Or.inr K.1.isCompact.measure_ne_top), ?_⟩
  exact Filter.Eventually.of_forall fun _ hx ↦ Set.indicator_of_notMem hx _

private theorem sampling_maskEnergy_measurable {d : ℕ} (K : SymmetricBody d) (ω : Ambient d) :
    Measurable (sampling_maskEnergy K ω) := by
  have hF := sampling_angular_continuous _ (samplingL2On_integrable K _ (sampling_bodyIndicator_memLp K))
  unfold sampling_maskEnergy
  exact ((hF.comp (continuous_id.sub continuous_const)).norm.pow 2).measurable.ennreal_ofReal

private theorem sampling_maskEnergy_full {d : ℕ} (K : SymmetricBody d) (μ : Measure (Ambient d))
    (hμ : ExactSampling K μ) (ω : Ambient d) :
    (∫⁻ ξ, sampling_maskEnergy K ω ξ ∂μ) = volume (K.1 : Set (Ambient d)) := by
  let S := (K.1 : Set (Ambient d))
  let b := bodyIndicator S
  let c := fun x : Ambient d ↦ Complex.exp (Complex.I * (inner ℝ x ω : ℂ))
  let q := fun x : Ambient d ↦ c x * b x
  have hc (x : Ambient d) : ‖c x‖ = 1 := by
    simpa only [c, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I (inner ℝ x ω)
  have hqN (x : Ambient d) : ‖q x‖ = ‖b x‖ := by
    change ‖c x * b x‖ = _
    rw [norm_mul, hc, one_mul]
  have hB := sampling_bodyIndicator_memLp K
  unfold SamplingL2On at hB
  have hci : Continuous c := by dsimp only [c]; fun_prop
  have hq : SamplingL2On K q := by
    unfold SamplingL2On
    refine ⟨hB.1.congr_norm (hci.aestronglyMeasurable.mul hB.1.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ (hqN x).symm), ?_⟩
    filter_upwards [hB.2] with x hx h
    change c x * bodyIndicator (K.1 : Set (Ambient d)) x = 0
    rw [hx h, mul_zero]
  have hPoint (ξ : Ambient d) : sampling_maskEnergy K ω ξ =
      ENNReal.ofReal (‖angularFourier q ξ‖ ^ (2 : ℕ)) := by
    unfold sampling_maskEnergy
    rw [show angularFourier q ξ = angularFourier b (ξ - ω) from angularFourier_modulation b ω ξ]
  simp_rw [hPoint]
  refine (hμ q hq).trans ?_
  calc
    _ = ∫⁻ x, (1 : ℝ≥0∞) ∂volume.restrict S := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem K.1.isCompact.measurableSet (μ := volume)] with x hx
      rw [hqN]
      change ENNReal.ofReal (‖(K.1 : Set (Ambient d)).indicator (fun _ ↦ (1 : ℂ)) x‖ ^ (2 : ℕ)) = 1
      rw [Set.indicator_of_mem hx]
      simp
    _ = volume S := by simp

private theorem sampling_maskEnergy_at_atom {d : ℕ} (K : SymmetricBody d) (ω : Ambient d) :
    sampling_maskEnergy K ω ω = (volume (K.1 : Set (Ambient d))) ^ (2 : ℕ) := by
  let S := (K.1 : Set (Ambient d))
  have hn := K.1.isCompact.measure_ne_top (μ := volume)
  have h0 : angularFourier (bodyIndicator S) 0 = ((volume S).toReal : ℂ) := by
    simp only [angularFourier, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [bodyIndicator, integral_indicator_const _ K.1.isCompact.measurableSet]
    simp [Measure.real, Complex.real_smul, S]
  unfold sampling_maskEnergy
  rw [sub_self, h0, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    pow_two, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hn, pow_two]

/-- The easy single-modulated-indicator bound of §7, before using actual
admissible Turán tests. An arbitrary positive Borel sampling measure is allowed. -/
theorem exactSampling_atom_le_inv_bodyVolume {d : ℕ} (K : SymmetricBody d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (ω : Ambient d) :
    μ ({ω} : Set (Ambient d)) ≤
      ENNReal.ofReal (((volume (K.1 : Set (Ambient d))).toReal)⁻¹) := by
  let S := (K.1 : Set (Ambient d))
  let v := (volume : Measure (Ambient d)) S
  let a := μ ({ω} : Set (Ambient d))
  have hvf : v ≠ ∞ := K.1.isCompact.measure_ne_top
  have hvr : 0 < v.toReal := (bodyAutocorrelation_identities K).1
  have hv : v ≠ 0 := by intro he; simp [he] at hvr
  have hMass := setLIntegral_le_lintegral (μ := μ) ({ω} : Set (Ambient d)) (sampling_maskEnergy K ω)
  rw [lintegral_singleton, sampling_maskEnergy_at_atom, sampling_maskEnergy_full K μ hμ ω] at hMass
  change v ^ (2 : ℕ) * a ≤ v at hMass
  change a ≤ ENNReal.ofReal v.toReal⁻¹
  rw [ENNReal.ofReal_inv_of_pos hvr, ENNReal.ofReal_toReal hvf]
  apply (ENNReal.mul_le_mul_iff_right hv hvf).1
  rw [ENNReal.mul_inv_cancel hv hvf]
  apply (ENNReal.mul_le_mul_iff_right hv hvf).1
  simpa only [pow_two, one_mul, mul_left_comm, mul_comm, mul_assoc] using hMass

/-- A saturated volume atom leaves no remaining mass off the actual
shifted Fourier zero set. This is a measure support statement, not
absolute continuity or an extremal sampling existence theorem. -/
theorem exactSampling_saturated_volume_atom_zero_off {d : ℕ} (K : SymmetricBody d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (ω : Ambient d)
    (hω : μ ({ω} : Set (Ambient d)) =
      ENNReal.ofReal (((volume (K.1 : Set (Ambient d))).toReal)⁻¹)) :
    ∀ᵐ ξ ∂(μ.restrict (({ω} : Set (Ambient d))ᶜ)),
      angularFourier (bodyIndicator (K.1 : Set (Ambient d))) (ξ - ω) = 0 := by
  let S := (K.1 : Set (Ambient d))
  let v := (volume : Measure (Ambient d)) S
  let B := ({ω} : Set (Ambient d))
  have hvf : v ≠ ∞ := K.1.isCompact.measure_ne_top
  have hvr : 0 < v.toReal := (bodyAutocorrelation_identities K).1
  have hv : v ≠ 0 := by intro he; simp [he] at hvr
  have hMul : v ^ (2 : ℕ) * v⁻¹ = v := by
    rw [pow_two, mul_assoc, ENNReal.mul_inv_cancel hv hvf, mul_one]
  have hSat : (∫⁻ ξ, sampling_maskEnergy K ω ξ ∂μ.restrict B) = v := by
    change (∫⁻ ξ in ({ω} : Set (Ambient d)), sampling_maskEnergy K ω ξ ∂μ) = v
    rw [lintegral_singleton, sampling_maskEnergy_at_atom, hω]
    change v ^ (2 : ℕ) * ENNReal.ofReal v.toReal⁻¹ = v
    rw [ENNReal.ofReal_inv_of_pos hvr, ENNReal.ofReal_toReal hvf, hMul]
  have hSplit := lintegral_add_measure (sampling_maskEnergy K ω) (μ.restrict B) (μ.restrict Bᶜ)
  rw [Measure.restrict_add_restrict_compl (measurableSet_singleton ω),
    sampling_maskEnergy_full K μ hμ ω, hSat] at hSplit
  have hZero : (∫⁻ ξ, sampling_maskEnergy K ω ξ ∂μ.restrict Bᶜ) = 0 := by
    apply (ENNReal.add_left_inj hvf).1
    rw [zero_add, add_comm]
    exact hSplit.symm
  filter_upwards [(lintegral_eq_zero_iff (sampling_maskEnergy_measurable K ω)).1 hZero] with ξ hξ
  change ENNReal.ofReal (‖angularFourier (bodyIndicator S) (ξ - ω)‖ ^ (2 : ℕ)) = 0 at hξ
  have hh : ‖angularFourier (bodyIndicator S) (ξ - ω)‖ ^ (2 : ℕ) ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp hξ
  have he : ‖angularFourier (bodyIndicator S) (ξ - ω)‖ ^ (2 : ℕ) = (0 : ℝ) ^ (2 : ℕ) := by
    simpa using hh.antisymm (sq_nonneg _)
  exact norm_eq_zero.mp ((pow_left_inj₀ (norm_nonneg _) le_rfl (by norm_num : (2 : ℕ) ≠ 0)).1 he)

end TuranConvex
