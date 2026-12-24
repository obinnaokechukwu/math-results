module
public import TuranConvex.CubicSpectrum
public import TuranConvex.Interface
import all TuranConvex.Interface
public import Mathlib.Data.Finsupp.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import all TuranConvex.SpectralPositivity
import all TuranConvex.CubicWindow
import Mathlib.Tactic.Ring

public section
open MeasureTheory
open scoped Laplacian RealInnerProductSpace

namespace TuranConvex

/-- Multiplying by the positive angular character shifts ξ to ξ−ω. -/
theorem angularFourier_modulation {d : ℕ} (f : Ambient d → ℂ) (ω ξ : Ambient d) :
    angularFourier (fun x ↦ Complex.exp (Complex.I * (inner ℝ x ω : ℂ)) * f x) ξ =
      angularFourier f (ξ - ω) := by
  unfold angularFourier
  congr 1
  funext x
  rw [← mul_assoc, ← Complex.exp_add, inner_sub_right]
  push_cast
  congr 2
  ring

/-- Translating by v multiplies by the negative angular character at ξ. -/
theorem angularFourier_translation {d : ℕ} (f : Ambient d → ℂ) (v ξ : Ambient d) :
    angularFourier (fun x ↦ f (x - v)) ξ =
      Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ)) * angularFourier f ξ := by
  unfold angularFourier
  let F : Ambient d → ℂ := fun x ↦
    Complex.exp (-Complex.I * (inner ℝ (x + v) ξ : ℂ)) * f x
  calc
    _ = ∫ x, F (x - v) := by simp only [F, sub_add_cancel]
    _ = ∫ x, F x := integral_sub_right_eq_self F v
    _ = _ := by
      simp only [F, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
      rw [← integral_const_mul]
      congr 1
      funext x
      ring

private theorem correction_square_compact (h : ℝ) : IsCompact (splineWindowSquare h) := by
  let S : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (-4 * h) (4 * h))
  have hS : IsCompact S := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have he : splineWindowSquare h = (WithLp.toLp 2) '' S := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, Set.mem_pi.mpr (fun i _ ↦ hx i), by simp⟩
    · rintro ⟨y, hy, rfl⟩
      exact fun i ↦ Set.mem_pi.mp hy i (Set.mem_univ _)
  rw [he]
  exact hS.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))

private theorem correction_window_inputs (h : ℝ) (hh : 0 < h) :
    Continuous (fun x ↦ (splineWindowPlane h x : ℂ)) ∧
    Continuous (fun x ↦ ((splineWindowPlane h x - (Δ (splineWindowPlane h)) x : ℝ) : ℂ)) ∧
    Integrable (fun x ↦ (splineWindowPlane h x : ℂ)) ∧
    Integrable (fun x ↦ ((splineWindowPlane h x - (Δ (splineWindowPlane h)) x : ℝ) : ℂ)) := by
  obtain ⟨hc, hcΔ, hs, hsΔ, _, _⟩ := splineWindowPlane_properties h hh
  have hK := correction_square_compact h
  have hi : Integrable (splineWindowPlane h) := hc.continuous.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset isClosed_closure hs)
  have hiΔ : Integrable (Δ (splineWindowPlane h)) := hcΔ.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset isClosed_closure hsΔ)
  exact ⟨Complex.continuous_ofReal.comp hc.continuous,
    Complex.continuous_ofReal.comp (hc.continuous.sub hcΔ), hi.ofReal, (hi.sub hiΔ).ofReal⟩

private theorem correction_phase_integrable {d : ℕ} {f : Ambient d → ℂ}
    (hf : Integrable f) (b : ℝ) (ξ : Ambient d) :
    Integrable (fun x : Ambient d ↦
      Complex.exp (((b * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) * f x) :=
  hf.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall (fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le))

private theorem correction_phase_pos_integrable {d : ℕ} {f : Ambient d → ℂ}
    (hf : Integrable f) (ξ : Ambient d) :
    Integrable (fun x : Ambient d ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * f x) := by
  simpa only [one_mul, mul_comm Complex.I] using correction_phase_integrable hf 1 ξ

private theorem correction_phase_neg_integrable {d : ℕ} {f : Ambient d → ℂ}
    (hf : Integrable f) (ξ : Ambient d) :
    Integrable (fun x : Ambient d ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) := by
  simpa only [neg_one_mul, one_mul, Complex.ofReal_neg, neg_mul, mul_comm Complex.I] using
    correction_phase_integrable hf (-1) ξ

private theorem correction_translated_integrable {d : ℕ} {f : Ambient d → ℂ}
    (hf : Integrable f) (ω v : Ambient d) (b : ℂ) :
    Integrable (fun x : Ambient d ↦
      b * Complex.exp (Complex.I * (inner ℝ (x - v) ω : ℂ)) * f (x - v)) := by
  have hi := (measurePreserving_sub_right (volume : Measure (Ambient d)) v)
    |>.integrable_comp_of_integrable ((correction_phase_pos_integrable hf ω).const_mul b)
  simpa only [Function.comp_def, mul_assoc] using hi

private theorem correction_fourier_const_mul {d : ℕ} (f : Ambient d → ℂ)
    (b : ℂ) (ξ : Ambient d) :
    angularFourier (fun x ↦ b * f x) ξ = b * angularFourier f ξ := by
  unfold angularFourier
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private theorem correction_fourier_sub {d : ℕ} {f g : Ambient d → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ξ : Ambient d) :
    angularFourier (fun x ↦ f x - g x) ξ =
      angularFourier f ξ - angularFourier g ξ := by
  unfold angularFourier
  simp_rw [mul_sub]
  exact integral_sub (correction_phase_neg_integrable hf ξ) (correction_phase_neg_integrable hg ξ)

private theorem correction_fourier_sum {d : ℕ} {ι : Type*} {f : ι → Ambient d → ℂ}
    (S : Finset ι) (hf : ∀ j ∈ S, Integrable (f j)) (ξ : Ambient d) :
    angularFourier (fun x ↦ ∑ j ∈ S, f j x) ξ = ∑ j ∈ S, angularFourier (f j) ξ := by
  unfold angularFourier
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum S (fun j hj ↦ correction_phase_neg_integrable (hf j hj) ξ)

/-- The exact physical correction is continuous and Lebesgue integrable. -/
theorem planarShiftedCorrection_continuous_integrable (h δ : ℝ) (hh : 0 < h)
    (ω : Ambient 2) (q : Ambient 2 →₀ ℂ) :
    Continuous (planarShiftedCorrection h δ ω q) ∧
      Integrable (planarShiftedCorrection h δ ω q) := by
  obtain ⟨hc, hcΔ, hi, hiΔ⟩ := correction_window_inputs h hh
  unfold planarShiftedCorrection Finsupp.sum
  constructor
  · apply Continuous.sub
    · exact continuous_const.mul ((by fun_prop : Continuous
          (fun x : Ambient 2 ↦ Complex.exp (Complex.I * (inner ℝ x ω : ℂ))))) |>.mul hcΔ
    · exact continuous_finsetSum _ (fun v _ ↦
        (continuous_const.mul ((by fun_prop : Continuous
          (fun x : Ambient 2 ↦ Complex.exp (Complex.I * (inner ℝ (x - v) ω : ℂ)))))).mul
            (hc.comp (continuous_id.sub continuous_const)))
  · apply Integrable.sub
    · simpa only [mul_assoc] using (correction_phase_pos_integrable hiΔ ω).const_mul (δ : ℂ)
    · exact integrable_finsetSum _ (fun v _ ↦ correction_translated_integrable hi ω v (q v))

/-- The actual shifted correction has the manuscript's exact pointwise spectrum. -/
theorem planarShiftedCorrection_angularFourier (h δ : ℝ) (hh : 0 < h)
    (ω : Ambient 2) (q : Ambient 2 →₀ ℂ) (ξ : Ambient 2) :
    angularFourier (planarShiftedCorrection h δ ω q) ξ =
      planarShiftedCorrectionSpectrum h δ ω q ξ := by
  obtain ⟨_, _, hi, hiΔ⟩ := correction_window_inputs h hh
  let f : Ambient 2 → ℂ := fun x ↦ splineWindowPlane h x
  let k : Ambient 2 → ℂ :=
    fun x ↦ ((splineWindowPlane h x - (Δ (splineWindowPlane h)) x : ℝ) : ℂ)
  let m : Ambient 2 → ℂ := fun x ↦ Complex.exp (Complex.I * (inner ℝ x ω : ℂ)) * f x
  let a : Ambient 2 → ℂ := fun x ↦ (δ : ℂ) *
    (Complex.exp (Complex.I * (inner ℝ x ω : ℂ)) * k x)
  let b (v : Ambient 2) (x : Ambient 2) : ℂ := q v * m (x - v)
  have ha : Integrable a := (correction_phase_pos_integrable hiΔ ω).const_mul _
  have hb (v : Ambient 2) : Integrable (b v) := by
    simpa only [b, m, f, mul_assoc] using correction_translated_integrable hi ω v (q v)
  have hdecomp : planarShiftedCorrection h δ ω q =
      fun x ↦ a x - ∑ v ∈ q.support, b v x := by
    funext x
    simp only [planarShiftedCorrection, Finsupp.sum, a, b, m, f, k, mul_assoc]
  rw [hdecomp, correction_fourier_sub ha (integrable_finsetSum _ (fun v _ ↦ hb v)),
    correction_fourier_sum _ (fun v _ ↦ hb v)]
  change angularFourier (fun x ↦ (δ : ℂ) *
      (Complex.exp (Complex.I * (inner ℝ x ω : ℂ)) * k x)) ξ -
        ∑ v ∈ q.support, angularFourier (fun x ↦ q v * m (x - v)) ξ = _
  simp_rw [correction_fourier_const_mul, angularFourier_translation]
  change (δ : ℂ) * angularFourier
      (fun x ↦ Complex.exp (Complex.I * (inner ℝ x ω : ℂ)) * k x) ξ -
      (∑ v ∈ q.support, q v * (Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ)) *
        angularFourier (fun x ↦ Complex.exp (Complex.I * (inner ℝ x ω : ℂ)) * f x) ξ)) = _
  simp_rw [angularFourier_modulation]
  change (δ : ℂ) * angularFourier
      (fun x ↦ ((splineWindowPlane h x - (Δ (splineWindowPlane h)) x : ℝ) : ℂ)) (ξ - ω) -
      (∑ v ∈ q.support, q v * (Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ)) *
        angularFourier (fun x ↦ (splineWindowPlane h x : ℂ)) (ξ - ω))) = _
  rw [splineWindowPlane_angularFourier_sub_laplacian h hh]
  simp_rw [splineWindowPlane_angularFourier h hh, ← mul_assoc]
  rw [← Finset.sum_mul]
  unfold planarShiftedCorrectionSpectrum planarCorrectionMinorant Finsupp.sum
  push_cast
  ring

end TuranConvex
