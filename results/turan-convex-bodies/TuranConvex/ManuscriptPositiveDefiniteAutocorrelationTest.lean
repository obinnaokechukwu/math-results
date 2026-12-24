module
public import TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptPositiveDefiniteWeightedDensityTest
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

open MeasureTheory

namespace TuranConvex

public theorem manuscript_positive_definite_autocorrelation_test
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (hf0 : f 0 = 1)
    (hPD : ManuscriptRealPositiveDefinite f)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (hρm : Measurable ρ) (hρ : Integrable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hMass : 0 < ∫ x, ρ x)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    0 ≤ ∫ z : E, ((f z : ℂ)*Complex.exp ((↑(-inner ℝ z ξ) : ℂ)*Complex.I)).re *
      (∫ y : E, ρ (y+z)*ρ y) := by
  intro E
  let μ : Measure E := volume
  let W := fun z : E => ((f z : ℂ)*Complex.exp ((↑(-inner ℝ z ξ) : ℂ)*Complex.I)).re
  let H := fun p : E × E => ρ p.1*ρ p.2*W (p.1-p.2)
  let T : (E × E) ≃ᵐ (E × E) := {
    toFun := fun p => (p.1 + p.2, p.2)
    invFun := fun p => (p.1 - p.2, p.2)
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
    measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd }
  have hT : MeasurePreserving T (μ.prod μ) (μ.prod μ) := measurePreserving_add_prod μ μ
  have hW : Continuous W := by dsimp [W]; fun_prop
  have hWB (z : E) : ‖W z‖ ≤ 1 := by
    change ‖((f z : ℂ)*Complex.exp ((↑(-inner ℝ z ξ) : ℂ)*Complex.I)).re‖ ≤ 1
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact (manuscript_real_positive_definite_even_abs_le_one f hPD hf0).2 z
  have hMajor : Integrable (fun p : E × E => ρ p.1*ρ p.2) (μ.prod μ) := hρ.mul_prod hρ
  have hHI : Integrable H (μ.prod μ) := hMajor.mono'
    (((hρm.comp measurable_fst).mul (hρm.comp measurable_snd)).mul
      (hW.measurable.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    (ae_of_all _ fun p => by
      change ‖ρ p.1*ρ p.2*W (p.1-p.2)‖ ≤ ρ p.1*ρ p.2
      rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (hρ0 _) (hρ0 _))]
      exact mul_le_of_le_one_right (mul_nonneg (hρ0 _) (hρ0 _)) (hWB _))
  have hHT : Integrable (H ∘ T) (μ.prod μ) := by
    exact hT.integrable_comp_of_integrable hHI
  have hStep (z y : E) : H (T (z,y)) = W z * (ρ (y+z)*ρ y) := by
    change ρ (z+y)*ρ y*W (z+y-y) = _
    rw [add_sub_cancel_right,add_comm z y,mul_comm (ρ (y+z)*ρ y)]
  have hPos : 0 ≤ ∫ p : E × E, H p ∂(μ.prod μ) :=
    manuscript_positive_definite_weighted_density_test f hf hf0 hPD ρ hρm hρ hρ0 hMass ξ
  have hEq : (∫ p : E × E, H p ∂(μ.prod μ)) =
      ∫ z : E, W z * (∫ y : E, ρ (y+z)*ρ y) := by
    calc
      _ = ∫ p, H (T p) ∂(μ.prod μ) := (hT.integral_comp' H).symm
      _ = ∫ z : E, ∫ y : E, H (T (z,y)) := integral_prod _ hHT
      _ = _ := by
        simp_rw [hStep,integral_const_mul]
  rw [hEq] at hPos
  exact hPos

end TuranConvex
