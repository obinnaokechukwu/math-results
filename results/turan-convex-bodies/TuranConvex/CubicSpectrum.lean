module
public import TuranConvex.CubicWindow
public import TuranConvex.Interface
import all TuranConvex.Interface
public import TuranConvex.SpectralPositivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import all TuranConvex.CubicWindow
import all TuranConvex.SpectralPositivity
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
open MeasureTheory
open scoped ComplexOrder Laplacian FourierTransform Convolution RealInnerProductSpace Matrix

namespace TuranConvex

/-- The closed mass-one box has angular transform sinc, including zero. -/
theorem splineBox_angularFourierOne (h : ℝ) (hh : 0 < h) (u : ℝ) :
    splineAngularFourierOne (fun x ↦ (splineBox h x : ℂ)) u = (Real.sinc (h * u) : ℂ) := by
  unfold splineAngularFourierOne
  have hbox : (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (u : ℂ)) *
      (splineBox h x : ℂ)) =
      (Set.Icc (-h) h).indicator (fun x : ℝ ↦
        Complex.exp (-Complex.I * (x : ℂ) * (u : ℂ)) * (1 / ((2 : ℂ) * (h : ℂ)))) := by
    funext x
    by_cases hx : x ∈ Set.Icc (-h) h <;> simp [splineBox, hx]
  rw [hbox, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h), intervalIntegral.integral_mul_const]
  by_cases hu : u = 0
  · subst u
    simp [intervalIntegral.integral_const, Complex.real_smul]
    field_simp [ne_of_gt hh]
    ring
  · have hphase : (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (u : ℂ))) =
        fun x : ℝ ↦ Complex.exp (((x * -u : ℝ) : ℂ) * Complex.I) := by
      funext x
      congr 1
      push_cast
      ring
    rw [hphase, intervalIntegral.integral_comp_mul_right (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) (neg_ne_zero.mpr hu),
      show -h * -u = -(h * -u) by ring, integral_exp_mul_I_eq_sinc]
    rw [show h * -u = -(h * u) by ring, Real.sinc_neg]
    simp only [Complex.real_smul]
    push_cast
    field_simp [ne_of_gt hh, hu]

private theorem splineAngularFourierOne_eq_stock (f : ℝ → ℂ) (u : ℝ) :
    splineAngularFourierOne f u = 𝓕 f (u / (2 * Real.pi)) := by
  rw [splineAngularFourierOne, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext x
  rw [smul_eq_mul]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]

private noncomputable def splineComplexify (f : ℝ → ℝ) : ℝ → ℂ := fun x ↦ f x

private theorem splineComplexify_convolution (f g : ℝ → ℝ) :
    splineComplexify (splineConvolution f g) =
      splineComplexify g ⋆[ContinuousLinearMap.mul ℂ ℂ] splineComplexify f := by
  funext x
  unfold splineComplexify splineConvolution MeasureTheory.convolution
  rw [← integral_complex_ofReal]
  congr 1
  funext y
  simp [ContinuousLinearMap.mul_apply', mul_comm]

private theorem splineBox_integrable (h : ℝ) : Integrable (splineComplexify (splineBox h)) := by
  have heq : splineComplexify (splineBox h) =
      (Set.Icc (-h) h).indicator (fun _ : ℝ ↦ 1 / ((2 : ℂ) * (h : ℂ))) := by
    funext x
    by_cases hx : x ∈ Set.Icc (-h) h <;> simp [splineComplexify, splineBox, hx]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

/-- The actual scalar cubic convolution window has fourth-power sinc spectrum. -/
theorem splineWindowOne_angularFourier (h : ℝ) (hh : 0 < h) (u : ℝ) :
    splineAngularFourierOne (fun x ↦ (splineWindowOne h x : ℂ)) u =
      ((Real.sinc (h * u) ^ 4 : ℝ) : ℂ) := by
  let b := splineComplexify (splineBox h)
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hb : Integrable b := splineBox_integrable h
  have hb₂ : Integrable (b ⋆[L] b) := hb.integrable_convolution L hb
  have hb₃ : Integrable (b ⋆[L] (b ⋆[L] b)) := hb.integrable_convolution L hb₂
  have hscalar : 𝓕 b (u / (2 * Real.pi)) = (Real.sinc (h * u) : ℂ) := by
    rw [← splineAngularFourierOne_eq_stock]
    exact splineBox_angularFourierOne h hh u
  change splineAngularFourierOne (splineComplexify (splineWindowOne h)) u = _
  rw [splineWindowOne_eq_convolution h hh, splineComplexify_convolution,
    splineComplexify_convolution, splineComplexify_convolution]
  change splineAngularFourierOne (b ⋆[L] (b ⋆[L] (b ⋆[L] b))) u = _
  rw [splineAngularFourierOne_eq_stock, Real.fourier_mul_convolution_eq hb hb₃,
    Real.fourier_mul_convolution_eq hb hb₂, Real.fourier_mul_convolution_eq hb hb, hscalar,
    Complex.ofReal_pow]
  ring

private theorem angularFourier_plane_product (f g : ℝ → ℂ) (ξ : Ambient 2) :
    angularFourier (fun x : Ambient 2 ↦ f (x 0) * g (x 1)) ξ =
      splineAngularFourierOne f (ξ 0) * splineAngularFourierOne g (ξ 1) := by
  let e := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have hm : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin 2)
  let F (i : Fin 2) (x : ℝ) : ℂ :=
    Complex.exp (-Complex.I * (x : ℂ) * (ξ i : ℂ)) * (if i = 0 then f x else g x)
  unfold angularFourier
  rw [← hm.integral_comp']
  calc
    _ = ∫ x : Fin 2 → ℝ, ∏ i : Fin 2, F i (x i) := by
      congr 1
      funext x
      have hinner : inner ℝ (e x) ξ = x 0 * ξ 0 + x 1 * ξ 1 := by
        simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
      rw [hinner, Fin.prod_univ_two]
      simp only [F, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
      change Complex.exp (-Complex.I * ((x 0 * ξ 0 + x 1 * ξ 1 : ℝ) : ℂ)) *
        (f (x 0) * g (x 1)) = _
      push_cast
      rw [show -Complex.I * ((x 0 : ℂ) * (ξ 0 : ℂ) + (x 1 : ℂ) * (ξ 1 : ℂ)) =
        -Complex.I * (x 0 : ℂ) * (ξ 0 : ℂ) + -Complex.I * (x 1 : ℂ) * (ξ 1 : ℂ) by ring,
        Complex.exp_add]
      ring
    _ = ∏ i : Fin 2, ∫ x : ℝ, F i x := integral_fintype_prod_volume_eq_prod F
    _ = _ := by simp [F, Fin.prod_univ_two, splineAngularFourierOne]

/-- The exact planar tensor spectrum is the product of the two fourth powers. -/
theorem splineWindowPlane_angularFourier (h : ℝ) (hh : 0 < h) (ξ : Ambient 2) :
    angularFourier (fun x ↦ (splineWindowPlane h x : ℂ)) ξ =
      ((Real.sinc (h * ξ 0) ^ 4 * Real.sinc (h * ξ 1) ^ 4 : ℝ) : ℂ) := by
  simpa only [splineWindowPlane, Complex.ofReal_mul, splineWindowOne_angularFourier h hh] using
    angularFourier_plane_product (fun x ↦ (splineWindowOne h x : ℂ))
      (fun x ↦ (splineWindowOne h x : ℂ)) ξ

/-- The actual planar spectrum lies in the real segment [0,1]. -/
theorem splineWindowPlane_angularFourier_bounds (h : ℝ) (hh : 0 < h) (ξ : Ambient 2) :
    angularFourier (fun x ↦ (splineWindowPlane h x : ℂ)) ξ ∈ Set.Icc (0 : ℂ) 1 := by
  rw [splineWindowPlane_angularFourier h hh]
  have hpow (u : ℝ) : Real.sinc u ^ 4 ≤ 1 := by
    simpa [(show Even (4 : ℕ) by decide).pow_abs] using
      pow_le_pow_left₀ (abs_nonneg (Real.sinc u)) (Real.abs_sinc_le_one u) 4
  constructor
  · exact_mod_cast (show 0 ≤ Real.sinc (h * ξ 0) ^ 4 * Real.sinc (h * ξ 1) ^ 4 by positivity)
  · exact_mod_cast (show Real.sinc (h * ξ 0) ^ 4 * Real.sinc (h * ξ 1) ^ 4 ≤ 1 by
      calc
        _ ≤ (1 : ℝ) * 1 := mul_le_mul (hpow _) (hpow _) (by positivity) zero_le_one
        _ = 1 := one_mul _)

private theorem splineWindowOne_continuous_derivatives (h : ℝ) (hh : 0 < h) :
    Continuous (splineWindowOne h) ∧ Continuous (deriv (splineWindowOne h)) ∧
      Continuous (deriv (deriv (splineWindowOne h))) := by
  have hC2 := (splineWindowOne_properties h hh).1
  have hC1 : ContDiff ℝ 1 (deriv (splineWindowOne h)) :=
    (contDiff_succ_iff_deriv.mp hC2).2.2
  exact ⟨hC2.continuous, hC1.continuous, (contDiff_one_iff_deriv.mp hC1).2⟩

private theorem splineWindowOne_integrable_derivatives (h : ℝ) (hh : 0 < h) :
    Integrable (splineWindowOne h) ∧ Integrable (deriv (splineWindowOne h)) ∧
      Integrable (deriv (deriv (splineWindowOne h))) := by
  obtain ⟨hc0, hc1, hc2⟩ := splineWindowOne_continuous_derivatives h hh
  obtain ⟨_, hs0, hs2, _, _⟩ := splineWindowOne_properties h hh
  have hints {f : ℝ → ℝ} (hc : Continuous f)
      (hs : tsupport f ⊆ Set.Icc (-4 * h) (4 * h)) : Integrable f :=
    hc.integrable_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset isClosed_closure hs)
  exact ⟨hints hc0 hs0, hints hc1 (tsupport_deriv_subset.trans hs0), hints hc2 hs2⟩

private theorem splineComplexify_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (n : ℕ) (hn : n ≤ 2) :
    iteratedDeriv n (splineComplexify f) = splineComplexify (iteratedDeriv n f) := by
  funext x
  change iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ f) x (fun _ ↦ 1) =
    Complex.ofRealCLM (iteratedDeriv n f x)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt (by exact_mod_cast hn)]
  rfl

private theorem splineWindowOne_angularFourier_second (h : ℝ) (hh : 0 < h) (u : ℝ) :
    splineAngularFourierOne (splineComplexify (deriv (deriv (splineWindowOne h)))) u =
      -((u ^ 2 : ℝ) : ℂ) * splineAngularFourierOne (splineComplexify (splineWindowOne h)) u := by
  have hc := (splineWindowOne_properties h hh).1
  have hC : ContDiff ℝ 2 (splineComplexify (splineWindowOne h)) :=
    Complex.ofRealCLM.contDiff.comp hc
  obtain ⟨h0, h1, h2⟩ := splineWindowOne_integrable_derivatives h hh
  have hi (n : ℕ) (hn : (n : ℕ∞) ≤ 2) :
      Integrable (iteratedDeriv n (splineComplexify (splineWindowOne h))) := by
    have hn' : n ≤ 2 := by exact_mod_cast hn
    rw [splineComplexify_iteratedDeriv hc n hn']
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · rw [iteratedDeriv_zero]
      exact h0.ofReal
    · rw [iteratedDeriv_one]
      exact h1.ofReal
    · rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact h2.ofReal
  have hF := congrFun
    (Real.fourier_iteratedDeriv (N := 2) (n := 2) hC hi (by norm_num)) (u / (2 * Real.pi))
  rw [splineComplexify_iteratedDeriv hc 2 le_rfl] at hF
  simp only [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul] at hF
  rw [splineAngularFourierOne_eq_stock, splineAngularFourierOne_eq_stock, hF]
  have harg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((u / (2 * Real.pi) : ℝ) : ℂ) =
      Complex.I * (u : ℂ) := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [harg, mul_pow, Complex.I_sq, neg_one_mul]
  push_cast
  rfl

private theorem splineWindowSquare_isCompact (h : ℝ) : IsCompact (splineWindowSquare h) := by
  let S : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (-4 * h) (4 * h))
  have hS : IsCompact S := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have he : splineWindowSquare h = (WithLp.toLp 2) '' S := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.ofLp x, ?_, by simp⟩
      exact Set.mem_pi.mpr (fun i _ ↦ hx i)
    · rintro ⟨y, hy, rfl⟩
      exact fun i ↦ Set.mem_pi.mp hy i (Set.mem_univ _)
  rw [he]
  exact hS.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))

private theorem splineProduct_integrable (h : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hs : tsupport f ⊆ Set.Icc (-4 * h) (4 * h))
    (ht : tsupport g ⊆ Set.Icc (-4 * h) (4 * h)) :
    Integrable (fun x : Ambient 2 ↦ (f (x 0) : ℂ) * (g (x 1) : ℂ)) := by
  have hc : Continuous (fun x : Ambient 2 ↦ f (x 0) * g (x 1)) :=
    (hf.comp (EuclideanSpace.proj (0 : Fin 2) : Ambient 2 →L[ℝ] ℝ).continuous).mul
      (hg.comp (EuclideanSpace.proj (1 : Fin 2) : Ambient 2 →L[ℝ] ℝ).continuous)
  have hbig : tsupport (fun x : Ambient 2 ↦ f (x 0) * g (x 1)) ⊆ splineWindowSquare h := by
    apply closure_minimal _ (splineWindowSquare_isCompact h).isClosed
    intro x hx
    have hprod : f (x 0) * g (x 1) ≠ 0 := Function.mem_support.mp hx
    have hf0 : f (x 0) ≠ 0 := fun he ↦ hprod (by simp [he])
    have hg1 : g (x 1) ≠ 0 := fun he ↦ hprod (by simp [he])
    intro i
    fin_cases i
    · change x 0 ∈ _
      exact hs (subset_closure (Function.mem_support.mpr hf0))
    · change x 1 ∈ _
      exact ht (subset_closure (Function.mem_support.mpr hg1))
  have hi : Integrable (fun x : Ambient 2 ↦ f (x 0) * g (x 1)) := hc.integrable_of_hasCompactSupport
    ((splineWindowSquare_isCompact h).of_isClosed_subset isClosed_closure hbig)
  have hiC : Integrable (fun x : Ambient 2 ↦ ((f (x 0) * g (x 1) : ℝ) : ℂ)) := hi.ofReal
  simpa only [Complex.ofReal_mul] using hiC

private theorem angularFourier_phase_integrable {f : Ambient 2 → ℂ}
    (hf : Integrable f) (ξ : Ambient 2) :
    Integrable (fun x : Ambient 2 ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) := by
  apply hf.bdd_mul (c := 1)
  · apply Continuous.aestronglyMeasurable
    fun_prop
  · apply Filter.Eventually.of_forall
    intro x
    rw [show -Complex.I * (inner ℝ x ξ : ℂ) =
      ((-(inner ℝ x ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le

/-- The true planar Laplacian has the angular multiplier minus the squared Euclidean norm. -/
theorem splineWindowPlane_angularFourier_laplacian (h : ℝ) (hh : 0 < h) (ξ : Ambient 2) :
    angularFourier (fun x ↦ ((Δ (splineWindowPlane h)) x : ℂ)) ξ =
      -((‖ξ‖ ^ 2 : ℝ) : ℂ) * angularFourier (fun x ↦ (splineWindowPlane h x : ℂ)) ξ := by
  obtain ⟨hc0, _, hc2⟩ := splineWindowOne_continuous_derivatives h hh
  obtain ⟨_, hs0, hs2, _, _⟩ := splineWindowOne_properties h hh
  have hi1 : Integrable (fun x : Ambient 2 ↦
      splineComplexify (deriv (deriv (splineWindowOne h))) (x 0) *
        splineComplexify (splineWindowOne h) (x 1)) := splineProduct_integrable h _ _ hc2 hc0 hs2 hs0
  have hi2 : Integrable (fun x : Ambient 2 ↦
      splineComplexify (splineWindowOne h) (x 0) *
        splineComplexify (deriv (deriv (splineWindowOne h))) (x 1)) :=
    splineProduct_integrable h _ _ hc0 hc2 hs0 hs2
  have he : (fun x : Ambient 2 ↦ ((Δ (splineWindowPlane h)) x : ℂ)) =
      fun x ↦ (splineComplexify (deriv (deriv (splineWindowOne h))) (x 0) *
        splineComplexify (splineWindowOne h) (x 1)) +
      (splineComplexify (splineWindowOne h) (x 0) *
        splineComplexify (deriv (deriv (splineWindowOne h))) (x 1)) := by
    funext x
    rw [splineWindowPlane_laplacian, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    rfl
  rw [he]
  unfold angularFourier
  simp_rw [mul_add]
  rw [integral_add (angularFourier_phase_integrable hi1 ξ) (angularFourier_phase_integrable hi2 ξ)]
  change angularFourier (fun x ↦ splineComplexify (deriv (deriv (splineWindowOne h))) (x 0) *
      splineComplexify (splineWindowOne h) (x 1)) ξ +
    angularFourier (fun x ↦ splineComplexify (splineWindowOne h) (x 0) *
      splineComplexify (deriv (deriv (splineWindowOne h))) (x 1)) ξ =
    -((‖ξ‖ ^ 2 : ℝ) : ℂ) * angularFourier (fun x ↦ (splineWindowPlane h x : ℂ)) ξ
  rw [angularFourier_plane_product, angularFourier_plane_product,
    splineWindowOne_angularFourier_second h hh, splineWindowOne_angularFourier_second h hh]
  have hp : angularFourier (fun x ↦ (splineWindowPlane h x : ℂ)) ξ =
      splineAngularFourierOne (splineComplexify (splineWindowOne h)) (ξ 0) *
        splineAngularFourierOne (splineComplexify (splineWindowOne h)) (ξ 1) := by
    simpa [splineWindowPlane, splineComplexify] using
      angularFourier_plane_product (splineComplexify (splineWindowOne h))
        (splineComplexify (splineWindowOne h)) ξ
  have hn : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) ξ]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [hp, hn]
  push_cast
  ring

/-- The actual unshifted correction window ψ−Δψ multiplies the spectrum by 1+‖ξ‖². -/
theorem splineWindowPlane_angularFourier_sub_laplacian (h : ℝ) (hh : 0 < h) (ξ : Ambient 2) :
    angularFourier (fun x ↦ ((splineWindowPlane h x - (Δ (splineWindowPlane h)) x : ℝ) : ℂ)) ξ =
      ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * angularFourier (fun x ↦ (splineWindowPlane h x : ℂ)) ξ := by
  obtain ⟨hc, hcΔ, hs, hsΔ, _, _⟩ := splineWindowPlane_properties h hh
  have hK := splineWindowSquare_isCompact h
  have hi : Integrable (splineWindowPlane h) := hc.continuous.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset isClosed_closure hs)
  have hiΔ : Integrable (Δ (splineWindowPlane h)) := hcΔ.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset isClosed_closure hsΔ)
  have he : angularFourier (fun x ↦ ((splineWindowPlane h x - (Δ (splineWindowPlane h)) x : ℝ) : ℂ)) ξ =
      angularFourier (fun x ↦ (splineWindowPlane h x : ℂ)) ξ -
        angularFourier (fun x ↦ ((Δ (splineWindowPlane h)) x : ℂ)) ξ := by
    unfold angularFourier
    simp_rw [Complex.ofReal_sub, mul_sub]
    exact integral_sub (angularFourier_phase_integrable hi.ofReal ξ)
      (angularFourier_phase_integrable hiΔ.ofReal ξ)
  rw [he, splineWindowPlane_angularFourier_laplacian h hh]
  push_cast
  ring

end TuranConvex
