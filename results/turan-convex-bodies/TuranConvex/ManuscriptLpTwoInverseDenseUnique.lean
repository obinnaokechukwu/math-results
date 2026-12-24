module
public import TuranConvex.ManuscriptLpTwoInverseDenseZero
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace TuranConvex

public theorem manuscript_Lp2_eq_of_integrable_real_pair_eq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (u v : Lp ℂ 2 μ)
    (h : ∀ g : Lp ℂ 2 μ, Integrable g μ →
      (∫ x, u x * conj (g x) ∂μ).re = (∫ x, v x * conj (g x) ∂μ).re) :
    u = v := by
  apply sub_eq_zero.mp
  apply manuscript_Lp2_zero_of_integrable_real_pair_zero
  intro g hg
  have hcg : MemLp (fun x => conj (g x)) 2 μ :=
    (Lp.memLp g).congr_norm
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
      (ae_of_all _ fun x => (Complex.norm_conj (g x)).symm)
  let _ : ENNReal.HolderTriple 2 2 1 := ENNReal.HolderConjugate.instTwoTwo
  have hu : Integrable (fun x => u x * conj (g x)) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp u).fun_mul hcg)
  have hv : Integrable (fun x => v x * conj (g x)) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp v).fun_mul hcg)
  have H : (∫ x, (u-v) x * conj (g x) ∂μ) =
      (∫ x, u x * conj (g x) ∂μ) - (∫ x, v x * conj (g x) ∂μ) := by
    calc
      _ = ∫ x, u x * conj (g x) - v x * conj (g x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub u v] with x hx
        change (u-v) x = u x - v x at hx
        rw [hx, sub_mul]
      _ = _ := integral_sub hu hv
  rw [H, Complex.sub_re, h g hg, sub_self]

end TuranConvex
