module
public import TuranConvex.ManuscriptPwsRegularizedPhaseLine
public import TuranConvex.ManuscriptPwsOrientedPhysicalEnvelope
import TuranConvex.ManuscriptPwsOneAxisVanish
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Analytic

open MeasureTheory
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_axis_insert_shift
    {d : ℕ} (e : Fin (d+1)) (y : Fin d → ℝ) (s t : ℝ) :
    manuscript_pws_insert_axis e y ((s : ℂ) + (t : ℂ) * Complex.I) =
      manuscript_pws_axis_shift e (e.insertNth s y) t := by
  funext j
  rcases e.eq_self_or_eq_succAbove j with rfl | ⟨i, rfl⟩
  · simp only [manuscript_pws_insert_axis, manuscript_pws_axis_shift, Fin.insertNth_apply_same,
      ite_true]
  · rw [manuscript_pws_insert_axis, manuscript_pws_axis_shift, Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_succAbove, ite_eq_right (Fin.succAbove_ne _ _), Complex.ofReal_zero,
      zero_mul, add_zero]

public theorem manuscript_pws_regularized_slice_zero
    {d : ℕ} (A : (Fin (d+1) → ℂ) → ℂ) (e : Fin (d+1))
    (y : Fin d → ℝ) (w : Fin (d+1) → ℝ)
    {M C ε : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hδ : 0 < w e - 1 - 4*ε)
    (hS : ∀ z : ℂ, ‖manuscript_complex_sinc z‖ ≤
      M * Real.exp |z.im| / (1 + |z.re|))
    (hAna : ∀ z, AnalyticAt ℂ (fun u => A (manuscript_pws_insert_axis e y u)) z)
    (hGrowth : ∀ s t : ℝ, 0 ≤ t →
      ‖A (manuscript_pws_axis_shift e (e.insertNth s y) t)‖ ≤
        (C * (1+t+∑ j, |(e.insertNth s y) j|)) * Real.exp t) :
    (∫ s : ℝ, manuscript_pws_regularized_phase_line A e y w ε (s : ℂ)) = 0 := by
  let F := manuscript_pws_regularized_phase_line A e y w ε
  let C' := (C * (((M / ε)^4)^(Fintype.card (Fin (d+1))))) *
    ∏ j, manuscript_pws_axis_weight (y j)
  have hF (z : ℂ) : AnalyticAt ℂ F z :=
    manuscript_pws_regularized_phase_line_analytic A e y w ε z (hAna z)
  refine manuscript_real_axis_integral_zero_of_upper_strip_decay F (deriv F)
    (fun z => (hF z).differentiableAt.hasDerivAt)
    (continuous_iff_continuousAt.mpr fun z => (hF z).deriv.continuousAt)
    (C := C') (δ := w e - 1 - 4*ε) ?_ hδ ?_
  · unfold C'
    exact mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => (manuscript_pws_axis_weight_pos (y j)).le)
  · intro s t ht
    have H := manuscript_pws_regularized_axis_envelope A e (e.insertNth s y) w
      hM hC hε hε' ht hS (hGrowth s t ht)
    unfold F manuscript_pws_regularized_phase_line
    rw [manuscript_pws_axis_insert_shift]
    refine H.trans_eq ?_
    have hprod : (∏ j, manuscript_pws_axis_weight (e.insertNth (α := fun _ : Fin (d+1) => ℝ) s y j)) =
        manuscript_pws_axis_weight s * ∏ j, manuscript_pws_axis_weight (y j) := by
      rw [Fin.prod_univ_succAbove _ e]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [hprod]
    unfold C'
    ring

end TuranConvex
