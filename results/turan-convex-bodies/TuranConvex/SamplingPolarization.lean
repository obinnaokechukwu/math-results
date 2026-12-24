module

public import TuranConvex.SamplingParseval
import all TuranConvex.SamplingParseval
import all TuranConvex.Interface
import TuranConvex.ShiftedCorrection
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace TuranConvex

private theorem sampling_add {d : ℕ} (K : SymmetricBody d) (f g : Ambient d → ℂ)
    (hf : SamplingL2On K f) (hg : SamplingL2On K g) :
    SamplingL2On K (fun x ↦ f x + g x) := by
  unfold SamplingL2On at *
  refine ⟨hf.1.add hg.1, ?_⟩
  filter_upwards [hf.2,hg.2] with x hxf hxg hx
  rw [hxf hx, hxg hx, add_zero]

private theorem sampling_mul_const_left {d : ℕ} (K : SymmetricBody d) (f : Ambient d → ℂ)
    (hf : SamplingL2On K f) (c : ℂ) :
    SamplingL2On K (fun x ↦ c * f x) := by
  unfold SamplingL2On at *
  refine ⟨hf.1.const_mul c, ?_⟩
  filter_upwards [hf.2] with x hxf hx
  rw [hxf hx, mul_zero]

private theorem sampling_phase_norm {d : ℕ} (ω x : Ambient d) (b : ℝ) :
    ‖Complex.exp (((b * inner ℝ x ω : ℝ) : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem sampling_angular_integrand_L1 {d : ℕ} {f : Ambient d → ℂ}
    (hf : Integrable f volume) (ξ : Ambient d) :
    Integrable (fun x ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x) volume := by
  refine hf.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  apply Filter.Eventually.of_forall
  intro x
  simpa only [neg_one_mul, one_mul, Complex.ofReal_neg, neg_mul, mul_comm Complex.I] using
    (sampling_phase_norm ξ x (-1)).le

private theorem sampling_angularFourier_add {d : ℕ} {f g : Ambient d → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    angularFourier (fun x ↦ f x + g x) = fun ξ ↦ angularFourier f ξ + angularFourier g ξ := by
  funext ξ
  unfold angularFourier
  simp_rw [mul_add]
  exact integral_add (sampling_angular_integrand_L1 hf ξ) (sampling_angular_integrand_L1 hg ξ)

private theorem sampling_angularFourier_mul_const_left {d : ℕ}
    (f : Ambient d → ℂ) (c : ℂ) :
    angularFourier (fun x ↦ c * f x) = fun ξ ↦ c * angularFourier f ξ := by
  funext ξ
  unfold angularFourier
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private theorem sampling_cross_integrable {d : ℕ} (μ : Measure (Ambient d)) (f g : Ambient d → ℂ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * star (g x)) μ := by
  have hg' : MemLp (fun x ↦ star (g x)) 2 μ :=
    hg.congr_norm (hg.aestronglyMeasurable.star) (Filter.Eventually.of_forall fun x ↦
      (Complex.norm_conj (g x)).symm)
  exact hf.integrable_mul hg'

private theorem sampling_complex_energy {d : ℕ} (μ : Measure (Ambient d)) (f : Ambient d → ℂ)
    (hf : MemLp f 2 μ) :
    (∫ x, (↑(‖f x‖ ^ (2 : ℕ)) : ℂ) ∂μ) =
      ((∫⁻ x, ENNReal.ofReal (‖f x‖ ^ (2 : ℕ)) ∂μ).toReal : ℂ) := by
  rw [integral_complex_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm
      hf.aestronglyMeasurable).mp hf) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private theorem sampling_complex_energy_isometry {d : ℕ} (K : SymmetricBody d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (f : Ambient d → ℂ)
    (hf : SamplingL2On K f) :
    (∫ ξ, (↑(‖angularFourier f ξ‖ ^ (2 : ℕ)) : ℂ) ∂μ) =
      ∫ x, (↑(‖f x‖ ^ (2 : ℕ)) : ℂ) := by
  obtain ⟨hF, _⟩ := exactSampling_spectrum_L2_norm K μ hμ f hf
  rw [sampling_complex_energy μ _ hF, sampling_complex_energy volume f (samplingL2On_memLp K f hf)]
  exact congrArg (fun e : ℝ≥0∞ ↦ (e.toReal : ℂ))
    ((hμ f hf).trans (sampling_whole_energy K f hf).symm)

private theorem sampling_norm_polarization (a b : ℂ) :
    2 * (a * star b) =
      ((‖a + b‖ ^ (2 : ℕ) : ℝ) : ℂ) - ((‖a‖ ^ (2 : ℕ) : ℝ) : ℂ) -
        ((‖b‖ ^ (2 : ℕ) : ℝ) : ℂ) +
      Complex.I * (((‖a + Complex.I * b‖ ^ (2 : ℕ) : ℝ) : ℂ) -
        ((‖a‖ ^ (2 : ℕ) : ℝ) : ℂ) - ((‖b‖ ^ (2 : ℕ) : ℝ) : ℂ)) := by
  apply Complex.ext <;>
    simp [Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] <;> ring

private theorem sampling_cross_energy_formula {d : ℕ} (μ : Measure (Ambient d))
    (f g : Ambient d → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    2 * (∫ x, f x * star (g x) ∂μ) =
      (∫ x, ((‖f x + g x‖ ^ (2 : ℕ) : ℝ) : ℂ) ∂μ) -
        (∫ x, ((‖f x‖ ^ (2 : ℕ) : ℝ) : ℂ) ∂μ) -
        (∫ x, ((‖g x‖ ^ (2 : ℕ) : ℝ) : ℂ) ∂μ) +
      Complex.I * ((∫ x, ((‖f x + Complex.I * g x‖ ^ (2 : ℕ) : ℝ) : ℂ) ∂μ) -
        (∫ x, ((‖f x‖ ^ (2 : ℕ) : ℝ) : ℂ) ∂μ) -
        (∫ x, ((‖g x‖ ^ (2 : ℕ) : ℝ) : ℂ) ∂μ)) := by
  have energyInt (j : Ambient d → ℂ) (hj : MemLp j 2 μ) :
      Integrable (fun x ↦ ((‖j x‖ ^ (2 : ℕ) : ℝ) : ℂ)) μ :=
    ((memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj).ofReal
  have ha := energyInt f hf
  have hb := energyInt g hg
  have hab := energyInt (fun x ↦ f x + g x) (hf.add hg)
  have habi := energyInt (fun x ↦ f x + Complex.I * g x) (hf.add (hg.const_mul Complex.I))
  let A := fun x : Ambient d ↦ ((‖f x + g x‖ ^ (2 : ℕ) : ℝ) : ℂ)
  let B := fun x : Ambient d ↦ ((‖f x + Complex.I * g x‖ ^ (2 : ℕ) : ℝ) : ℂ)
  let C := fun x : Ambient d ↦ ((‖f x‖ ^ (2 : ℕ) : ℝ) : ℂ)
  let D := fun x : Ambient d ↦ ((‖g x‖ ^ (2 : ℕ) : ℝ) : ℂ)
  let P := fun x ↦ A x - C x - D x
  let Q := fun x ↦ B x - C x - D x
  have hP : Integrable P μ := (hab.sub ha).sub hb
  have hQ : Integrable Q μ := (habi.sub ha).sub hb
  have hp : (∫ x, P x ∂μ) = (∫ x, A x ∂μ) - (∫ x, C x ∂μ) - (∫ x, D x ∂μ) := by
    calc
      _ = (∫ x, A x - C x ∂μ) - (∫ x, D x ∂μ) := integral_sub (hab.sub ha) hb
      _ = _ := congrArg (fun z ↦ z - ∫ x, D x ∂μ) (integral_sub hab ha)
  have hq : (∫ x, Q x ∂μ) = (∫ x, B x ∂μ) - (∫ x, C x ∂μ) - (∫ x, D x ∂μ) := by
    calc
      _ = (∫ x, B x - C x ∂μ) - (∫ x, D x ∂μ) := integral_sub (habi.sub ha) hb
      _ = _ := congrArg (fun z ↦ z - ∫ x, D x ∂μ) (integral_sub habi ha)
  calc
    _ = ∫ x, (2 : ℂ) * (f x * star (g x)) ∂μ := (integral_const_mul _ _).symm
    _ = ∫ x, P x + Complex.I * Q x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ sampling_norm_polarization (f x) (g x))
    _ = (∫ x, P x ∂μ) + Complex.I * (∫ x, Q x ∂μ) := by
      rw [integral_add hP (hQ.const_mul Complex.I), integral_const_mul]
    _ = _ := by rw [hp,hq]

/-- Complex Parseval polarization for the actual Fourier integral, with
the manuscript's order f * conjugate(g). Both products are genuinely integrable. -/
theorem exactSampling_polarized {d : ℕ} (K : SymmetricBody d) (μ : Measure (Ambient d))
    (hμ : ExactSampling K μ) (f g : Ambient d → ℂ)
    (hf : SamplingL2On K f) (hg : SamplingL2On K g) :
    Integrable (fun ξ ↦ angularFourier f ξ * star (angularFourier g ξ)) μ ∧
    Integrable (fun x ↦ f x * star (g x)) volume ∧
    (∫ ξ, angularFourier f ξ * star (angularFourier g ξ) ∂μ) =
      ∫ x, f x * star (g x) := by
  obtain ⟨hF, _⟩ := exactSampling_spectrum_L2_norm K μ hμ f hf
  obtain ⟨hG, _⟩ := exactSampling_spectrum_L2_norm K μ hμ g hg
  have hl := samplingL2On_memLp K f hf
  have hr := samplingL2On_memLp K g hg
  refine ⟨sampling_cross_integrable μ _ _ hF hG,
    sampling_cross_integrable volume f g hl hr, ?_⟩
  have hfl := samplingL2On_integrable K f hf
  have hgl := samplingL2On_integrable K g hg
  have he := sampling_complex_energy_isometry K μ hμ f hf
  have he' := sampling_complex_energy_isometry K μ hμ g hg
  have hp := sampling_complex_energy_isometry K μ hμ _ (sampling_add K f g hf hg)
  have hi := sampling_complex_energy_isometry K μ hμ _
    (sampling_add K f _ hf (sampling_mul_const_left K g hg Complex.I))
  rw [sampling_angularFourier_add hfl hgl] at hp
  rw [sampling_angularFourier_add hfl (hgl.const_mul Complex.I),
    sampling_angularFourier_mul_const_left g Complex.I] at hi
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  rw [sampling_cross_energy_formula μ _ _ hF hG, sampling_cross_energy_formula volume f g hl hr,
    he, he', hp, hi]

/-- Push the frequency measure by ξ ↦ ξ−ω. Positive spatial modulation
gives this direction of shift, and moves the old atom at ω exactly to zero. -/
theorem exactSampling_shift_atom_to_zero {d : ℕ} (K : SymmetricBody d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (ω : Ambient d) :
    let ν := Measure.map (fun ξ : Ambient d ↦ ξ - ω) μ
    ExactSampling K ν ∧ ν ({0} : Set (Ambient d)) = μ ({ω} : Set (Ambient d)) := by
  dsimp only
  let shift := fun ξ : Ambient d ↦ ξ - ω
  have hs : Measurable shift := (continuous_id.sub continuous_const).measurable
  constructor
  · intro g hg
    let q := fun x : Ambient d ↦ Complex.exp (Complex.I * (inner ℝ x ω : ℂ)) * g x
    have hqNorm (x : Ambient d) : ‖q x‖ = ‖g x‖ := by
      rw [show q x = Complex.exp (Complex.I * (inner ℝ x ω : ℂ)) * g x from rfl, norm_mul]
      have he : ‖Complex.exp (Complex.I * (inner ℝ x ω : ℂ))‖ = 1 := by
        simpa only [one_mul, mul_comm Complex.I] using sampling_phase_norm ω x 1
      rw [he, one_mul]
    have hq : SamplingL2On K q := by
      unfold SamplingL2On at hg ⊢
      have hEx : Continuous fun x : Ambient d ↦ Complex.exp (Complex.I * (inner ℝ x ω : ℂ)) := by
        fun_prop
      refine ⟨hg.1.congr_norm (hEx.aestronglyMeasurable.mul hg.1.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ (hqNorm x).symm), ?_⟩
      filter_upwards [hg.2] with x hx hx'
      simp [q, hx hx']
    have hF := sampling_angular_continuous g (samplingL2On_integrable K g hg)
    have hMeas : Measurable fun ξ : Ambient d ↦ ENNReal.ofReal (‖angularFourier g ξ‖ ^ (2 : ℕ)) :=
      (hF.norm.pow 2).measurable.ennreal_ofReal
    change (∫⁻ ξ, ENNReal.ofReal (‖angularFourier g ξ‖ ^ (2 : ℕ)) ∂Measure.map shift μ) = _
    rw [lintegral_map hMeas hs]
    have hShift (ξ : Ambient d) : angularFourier g (shift ξ) = angularFourier q ξ :=
      (angularFourier_modulation g ω ξ).symm
    simp_rw [hShift]
    exact (hμ q hq).trans (lintegral_congr fun x ↦ by rw [hqNorm])
  · rw [Measure.map_apply hs (measurableSet_singleton 0)]
    congr 1
    ext ξ
    simp [shift, sub_eq_zero]

/-- A common spatial translation puts both tests in the actual body K;
its angular characters cancel exactly in the polarized expression.
The unshifted physical integral is over whole Haar volume. -/
theorem exactSampling_polarized_common_translation {d : ℕ} (K : SymmetricBody d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (f g : Ambient d → ℂ)
    (z : Ambient d)
    (hf : SamplingL2On K (fun x ↦ f (x - z)))
    (hg : SamplingL2On K (fun x ↦ g (x - z))) :
    Integrable (fun ξ ↦ angularFourier f ξ * star (angularFourier g ξ)) μ ∧
    Integrable (fun x ↦ f x * star (g x)) volume ∧
    (∫ ξ, angularFourier f ξ * star (angularFourier g ξ) ∂μ) =
      ∫ x, f x * star (g x) := by
  let F := fun x : Ambient d ↦ f (x - z)
  let G := fun x : Ambient d ↦ g (x - z)
  obtain ⟨hFi, hGi, hEq⟩ := exactSampling_polarized K μ hμ F G hf hg
  have hChar (ξ : Ambient d) :
      Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) *
        star (Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ))) = 1 := by
    have hn : ‖Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ))‖ = 1 := by
      simpa only [neg_one_mul, one_mul, Complex.ofReal_neg, neg_mul, mul_comm Complex.I] using
        sampling_phase_norm ξ z (-1)
    rw [Complex.star_def, Complex.mul_conj', hn]
    norm_num
  have hSpec (ξ : Ambient d) :
      angularFourier F ξ * star (angularFourier G ξ) =
        angularFourier f ξ * star (angularFourier g ξ) := by
    simp only [F,G,angularFourier_translation, star_mul]
    calc
      _ = (Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) *
          star (Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)))) *
            (angularFourier f ξ * star (angularFourier g ξ)) := by ring
      _ = _ := by rw [hChar, one_mul]
  have hWhole : Integrable (fun x ↦ f x * star (g x)) volume := by
    have ht := (measurePreserving_sub_right (volume : Measure (Ambient d)) (-z))
      |>.integrable_comp_of_integrable hGi
    simpa only [Function.comp_def, F, G, sub_neg_eq_add, add_sub_cancel_right] using ht
  refine ⟨hFi.congr (Filter.Eventually.of_forall hSpec), hWhole, ?_⟩
  calc
    _ = ∫ ξ, angularFourier F ξ * star (angularFourier G ξ) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ (hSpec ξ).symm)
    _ = ∫ x, F x * star (G x) := hEq
    _ = _ := integral_sub_right_eq_self (fun x ↦ f x * star (g x)) z

end TuranConvex
