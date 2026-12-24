module
public import TuranConvex.ManuscriptPwsRealBasisRegularizer
public import TuranConvex.ManuscriptPwsComplexOrthogonalChartPhase
public import TuranConvex.ManuscriptPwsRegularizedPhaseLine
import TuranConvex.ManuscriptPwsPiSliceFubini
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_real_insert_axis
    {d : ℕ} (e : Fin (d+1)) (y : Fin d → ℝ) (s : ℝ) :
    manuscript_pws_insert_axis e y (s : ℂ) =
      fun j => ((e.insertNth (α := fun _ : Fin (d+1) => ℝ) s y j : ℝ) : ℂ) := by
  funext j
  rcases e.eq_self_or_eq_succAbove j with rfl | ⟨i, rfl⟩
  · simp only [manuscript_pws_insert_axis, Fin.insertNth_apply_same]
  · simp only [manuscript_pws_insert_axis, Fin.insertNth_apply_succAbove]

public theorem manuscript_pws_literal_positive_integral_zero_of_slices
    {d : ℕ}
    (b : OrthonormalBasis (Fin (d+1)) ℝ (EuclideanSpace ℝ (Fin (d+1))))
    (e : Fin (d+1)) (A : (Fin (d+1) → ℂ) → ℂ)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (ε : ℝ) (v : EuclideanSpace ℝ (Fin (d+1)))
    (hA : ∀ x, A (fun j => (b.repr x j : ℂ)) = f x)
    (hL1 : Integrable (fun x => manuscript_pws_real_basis_regularizer b ε x * f x))
    (hSlice : ∀ y : Fin d → ℝ,
      (∫ s : ℝ, manuscript_pws_regularized_phase_line A e y
        (fun j => b.repr v j) ε (s : ℂ)) = 0) :
    (∫ x : EuclideanSpace ℝ (Fin (d+1)),
      Complex.exp ((inner ℝ x v : ℝ) * Complex.I) *
        (manuscript_pws_real_basis_regularizer b ε x * f x)) = 0 := by
  let F := fun (x : Fin (d+1) → ℝ) =>
    (A (fun j => (x j : ℂ)) * manuscript_sinc_fourth_product ε (fun j => (x j : ℂ))) *
      Complex.exp ((∑ j, (x j : ℂ) * (b.repr v j : ℂ)) * Complex.I)
  let B : EuclideanSpace ℝ (Fin (d+1)) ≃ᵐ (Fin (d+1) → ℝ) :=
    b.measurableEquiv.trans (TuranLiteralPoisson.poissonCoordinates (d+1))
  have hB : MeasurePreserving B volume volume :=
    (TuranLiteralPoisson.poissonCoordinates_measurePreserving (d+1)).comp
      b.measurePreserving_measurableEquiv
  let G := fun x : EuclideanSpace ℝ (Fin (d+1)) =>
    Complex.exp ((inner ℝ x v : ℝ) * Complex.I) *
      (manuscript_pws_real_basis_regularizer b ε x * f x)
  have hFG : F ∘ B = G := by
    funext x
    change (A (fun j => (b.repr x j : ℂ)) *
        manuscript_sinc_fourth_product ε (fun j => (b.repr x j : ℂ))) *
      Complex.exp ((∑ j, (b.repr x j : ℂ) * (b.repr v j : ℂ)) * Complex.I) = G x
    have HP : (∑ j, (b.repr x j : ℂ) * (b.repr v j : ℂ)) =
        (inner ℝ x v : ℂ) := by
      rw [← manuscript_pws_onb_real_phase_dot b x v, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => (Complex.ofReal_mul _ _).symm
    rw [hA, HP]
    unfold G manuscript_pws_real_basis_regularizer
    ac_rfl
  have hG : Integrable G := by
    refine hL1.norm.mono' ?_ ?_
    · exact (show Continuous (fun x : EuclideanSpace ℝ (Fin (d+1)) =>
          Complex.exp ((inner ℝ x v : ℝ) * Complex.I)) from
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)).mul continuous_const)).aestronglyMeasurable.mul
        hL1.aestronglyMeasurable
    · exact ae_of_all _ (fun x => by
        change ‖Complex.exp ((inner ℝ x v : ℝ) * Complex.I) *
          (manuscript_pws_real_basis_regularizer b ε x * f x)‖ ≤
          ‖manuscript_pws_real_basis_regularizer b ε x * f x‖
        simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl])
  have hF : Integrable F := (hB.integrable_comp_emb B.measurableEmbedding).1
    (hFG.symm ▸ hG)
  have hSlice' (y : Fin d → ℝ) : (∫ s : ℝ, F (e.insertNth s y)) = 0 := by
    calc
      _ = ∫ s : ℝ, manuscript_pws_regularized_phase_line A e y (fun j => b.repr v j) ε (s : ℂ) :=
        integral_congr_ae (ae_of_all _ (fun s => by
          simp only [F, manuscript_pws_regularized_phase_line, manuscript_pws_real_insert_axis]))
      _ = 0 := hSlice y
  calc
    _ = ∫ x : EuclideanSpace ℝ (Fin (d+1)), F (B x) :=
      integral_congr_ae (ae_of_all _ (fun x => (congrFun hFG x).symm))
    _ = ∫ z, F z := hB.integral_comp' F
    _ = 0 := manuscript_pi_integral_zero_of_oriented_slices e F hF hSlice'

end TuranConvex
