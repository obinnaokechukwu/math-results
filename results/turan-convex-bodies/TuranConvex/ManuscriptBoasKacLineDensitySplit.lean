module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Group.MeasurableEquiv

open MeasureTheory

namespace TuranConvex

/-- Even and odd actual line factors use the same compact carrier and literal forward phase. -/
public theorem manuscript_boas_kac_line_density_split
    (μ : Measure ℝ) (g : ℝ → ℂ) (hg : Integrable g μ)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ 1)
    (hneg : MeasurePreserving (fun x : ℝ => -x) μ μ) :
    let wave := fun (z : ℂ) (x : ℝ) => Complex.exp (((-(x:ℂ))*Complex.I)*z)
    let F := fun (f : ℝ → ℂ) (z : ℂ) => ∫ x, f x * wave z x ∂μ
    let gE := fun x => (2:ℂ)⁻¹ * (g x + g (-x))
    let gO := fun x => (2:ℂ)⁻¹ * (g x - g (-x))
    Integrable gE μ ∧ Integrable gO μ ∧
    (∀ z, F gE z = (2:ℂ)⁻¹ * (F g z + F g (-z))) ∧
    (∀ z, F gO z = (2:ℂ)⁻¹ * (F g z - F g (-z))) ∧
    (∀ z, F gE (-z) = F gE z) ∧ (∀ z, F gO (-z) = -(F gO z)) := by
  let wave := fun (z : ℂ) (x : ℝ) => Complex.exp (((-(x:ℂ))*Complex.I)*z)
  let F := fun (f : ℝ → ℂ) (z : ℂ) => ∫ x, f x * wave z x ∂μ
  let gE := fun x => (2:ℂ)⁻¹ * (g x + g (-x))
  let gO := fun x => (2:ℂ)⁻¹ * (g x - g (-x))
  have hgN : Integrable (fun x => g (-x)) μ := hneg.integrable_comp_of_integrable hg
  have hwi (f : ℝ → ℂ) (hf : Integrable f μ) (z : ℂ) :
      Integrable (fun x => f x * wave z x) μ := by
    apply hf.mul_bdd (c := Real.exp |z.im|) (by dsimp [wave]; fun_prop)
    filter_upwards [hsupp] with x hx
    change ‖Complex.exp (((-(x:ℂ))*Complex.I)*z)‖ ≤ Real.exp |z.im|
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hr : (((-(x:ℂ))*Complex.I)*z).re = x*z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hr]
    calc
      x*z.im ≤ |x*z.im| := le_abs_self _
      _ = |x| * |z.im| := abs_mul _ _
      _ ≤ |z.im| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg z.im)
  have href (z : ℂ) : F (fun x => g (-x)) z = F g (-z) := by
    have heq (x : ℝ) : wave (-z) (-x) = wave z x := by
      simp [wave, neg_mul, mul_neg]
    simpa only [F, heq] using
      hneg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x => g x * wave (-z) x)
  have he (z : ℂ) : F gE z = (2:ℂ)⁻¹ * (F g z + F g (-z)) := by
    calc
      F gE z =
          ∫ x, (2:ℂ)⁻¹ * (g x * wave z x + g (-x) * wave z x) ∂μ := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun x => by
              change (2 : ℂ)⁻¹ * (g x + g (-x)) * wave z x =
                (2 : ℂ)⁻¹ * (g x * wave z x + g (-x) * wave z x)
              rw [mul_assoc, add_mul])
      _ = (2:ℂ)⁻¹ * (F g z + F (fun x => g (-x)) z) := by
        rw [integral_const_mul, integral_add (hwi g hg z) (hwi _ hgN z)]
      _ = _ := by rw [href z]
  have ho (z : ℂ) : F gO z = (2:ℂ)⁻¹ * (F g z - F g (-z)) := by
    calc
      F gO z =
          ∫ x, (2:ℂ)⁻¹ * (g x * wave z x - g (-x) * wave z x) ∂μ := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun x => by
              change (2 : ℂ)⁻¹ * (g x - g (-x)) * wave z x =
                (2 : ℂ)⁻¹ * (g x * wave z x - g (-x) * wave z x)
              rw [mul_assoc, sub_mul])
      _ = (2:ℂ)⁻¹ * (F g z - F (fun x => g (-x)) z) := by
        rw [integral_const_mul, integral_sub (hwi g hg z) (hwi _ hgN z)]
      _ = _ := by rw [href z]
  refine ⟨(hg.add hgN).const_mul _, (hg.sub hgN).const_mul _, he, ho, ?_, ?_⟩
  · intro z
    change F gE (-z) = F gE z
    rw [he (-z), he z, neg_neg, add_comm (F g (-z))]
  · intro z
    change F gO (-z) = -(F gO z)
    rw [ho (-z), ho z, neg_neg]
    calc
      _ = (2:ℂ)⁻¹ * (-(F g z - F g (-z))) := congrArg _ (neg_sub _ _).symm
      _ = _ := mul_neg _ _

end TuranConvex
