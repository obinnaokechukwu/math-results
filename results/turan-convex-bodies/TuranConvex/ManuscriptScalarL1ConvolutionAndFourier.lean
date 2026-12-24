module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

open MeasureTheory

namespace TuranConvex

@[expose] public noncomputable def manuscript_scalar_negative_fourier
    (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, f s * Complex.exp ((-(s*t) : ℝ) * Complex.I)

@[expose] public noncomputable def manuscript_scalar_L1_convolution (f g : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ y : ℝ, f (s-y) * g y

public theorem manuscript_scalar_L1_convolution_literal_fourier
    (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    Integrable (manuscript_scalar_L1_convolution f g) ∧
      ∀ t, manuscript_scalar_negative_fourier (manuscript_scalar_L1_convolution f g) t =
        manuscript_scalar_negative_fourier f t * manuscript_scalar_negative_fourier g t := by
  let μ : Measure ℝ := volume
  let S : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p => (p.1-p.2,p.2)
      invFun := fun p => (p.1+p.2,p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
  have hS : MeasurePreserving S (μ.prod μ) (μ.prod μ) :=
    measurePreserving_sub_prod μ μ
  have hPlain : Integrable (fun p : ℝ × ℝ => f (p.1-p.2) * g p.2) (μ.prod μ) := by
    exact hS.integrable_comp_of_integrable (hf.mul_prod hg)
  refine ⟨hPlain.integral_prod_left,?_⟩
  intro t
  let P (s : ℝ) := Complex.exp ((-(s*t) : ℝ)*Complex.I)
  have hpC : Continuous P := by unfold P; fun_prop
  have hpN (s : ℝ) : ‖P s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hMult (u : ℝ → ℂ) (hu : Integrable u) :
      Integrable (fun s => u s * P s) := by
    refine hu.norm.mono' (hu.aestronglyMeasurable.mul hpC.aestronglyMeasurable) ?_
    exact ae_of_all _ fun s => by rw [norm_mul,hpN,mul_one]
  let H (p : ℝ × ℝ) := (f p.1 * P p.1) * (g p.2 * P p.2)
  let J (p : ℝ × ℝ) := (f (p.1-p.2)*g p.2)*P p.1
  have hHS : Integrable H (μ.prod μ) := (hMult f hf).mul_prod (hMult g hg)
  have hFunc : H ∘ S = J := by
    funext x
    have hP : P (x.1-x.2) * P x.2 = P x.1 := by
      change Complex.exp ((-((x.1-x.2)*t) : ℝ)*Complex.I) *
        Complex.exp ((-(x.2*t) : ℝ)*Complex.I) =
        Complex.exp ((-(x.1*t) : ℝ)*Complex.I)
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    change (f (x.1-x.2) * P (x.1-x.2)) * (g x.2 * P x.2) =
      (f (x.1-x.2)*g x.2)*P x.1
    rw [← hP]
    ring
  have hJ : Integrable J (μ.prod μ) := by
    rw [← hFunc]
    exact hS.integrable_comp_of_integrable hHS
  change (∫ s : ℝ, (∫ y : ℝ, f (s-y) * g y) * P s) =
    (∫ s : ℝ, f s * P s) * (∫ y : ℝ, g y * P y)
  calc
    _ = ∫ s : ℝ, ∫ y : ℝ, J (s,y) := by
      apply integral_congr_ae
      exact ae_of_all _ fun s => (integral_mul_const (P s) (fun y : ℝ => f (s-y)*g y)).symm
    _ = ∫ p : ℝ × ℝ, J p ∂(μ.prod μ) := (integral_prod J hJ).symm
    _ = ∫ p : ℝ × ℝ, H p ∂(μ.prod μ) := by
      rw [← hFunc]
      exact hS.integral_comp' H
    _ = _ := integral_prod_mul (fun s : ℝ => f s * P s) (fun y : ℝ => g y * P y)

public theorem manuscript_scalar_L1_convolution_compact_support
    (f g : ℝ → ℂ) (a b : ℝ)
    (hf : Function.support f ⊆ Set.Icc (-a) a) (hg : Function.support g ⊆ Set.Icc (-b) b) :
    Function.support (manuscript_scalar_L1_convolution f g) ⊆ Set.Icc (-(a+b)) (a+b) := by
  intro s hs
  by_contra hn
  have hz (y : ℝ) : f (s-y) * g y = 0 := by
    by_cases hy : g y = 0
    · rw [hy,mul_zero]
    · have hb : |y| ≤ b := abs_le.mpr (hg hy)
      have ha : f (s-y) = 0 := by
        by_contra H
        have hA : |s-y| ≤ a := abs_le.mpr (hf H)
        have hB : |s| ≤ |s-y| + |y| := by
          simpa only [sub_add_cancel] using (abs_add_le (s-y) y)
        exact hn (abs_le.mp (hB.trans (add_le_add hA hb)))
      rw [ha,zero_mul]
  apply Function.mem_support.mp hs
  change (∫ y : ℝ, f (s-y)*g y) = 0
  have H : (fun y : ℝ => f (s-y)*g y) = fun _ => 0 := funext hz
  rw [H,integral_zero]

end TuranConvex
