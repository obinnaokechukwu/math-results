module
public import TuranConvex.ManuscriptComplexSincCore
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open Filter
open scoped BigOperators Topology

namespace TuranConvex

@[expose] public noncomputable def manuscript_sinc_fourth_product
    {ι : Type*} [Fintype ι] (ε : ℝ) (z : ι → ℂ) : ℂ :=
  ∏ i, (manuscript_complex_sinc ((ε : ℂ) * z i))^4

public theorem manuscript_sinc_fourth_product_line_analytic
    {ι : Type*} [Fintype ι] (ε : ℝ) (Z : ℂ → ι → ℂ) (z : ℂ)
    (hZ : ∀ i, AnalyticAt ℂ (fun w => Z w i) z) :
    AnalyticAt ℂ (fun w => manuscript_sinc_fourth_product ε (Z w)) z := by
  classical
  have hp (s : Finset ι) : AnalyticAt ℂ
      (fun w => ∏ i ∈ s, (manuscript_complex_sinc ((ε : ℂ) * Z w i))^4) z := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z)
    | insert i s hi ih =>
      have harg : AnalyticAt ℂ (fun w => (ε : ℂ) * Z w i) z :=
        analyticAt_const.mul (hZ i)
      have hfactor : AnalyticAt ℂ (fun w =>
          (manuscript_complex_sinc ((ε : ℂ) * Z w i))^4) z :=
        ((manuscript_complex_sinc_analytic _).comp harg).pow 4
      simpa only [Finset.prod_insert hi, smul_eq_mul] using AnalyticAt.fun_smul hfactor ih
  exact hp Finset.univ

public theorem manuscript_sinc_fourth_product_real_norm_le_one
    {ι : Type*} [Fintype ι] (ε : ℝ) (x : ι → ℝ) :
    ‖manuscript_sinc_fourth_product ε (fun i => (x i : ℂ))‖ ≤ 1 := by
  rw [manuscript_sinc_fourth_product]
  apply (Finset.norm_prod_le _ _).trans
  calc
    _ ≤ ∏ _i : ι, (1 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      rw [← Complex.ofReal_mul, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (manuscript_complex_sinc_real_norm_le_one (ε * x i)) 4).trans_eq (one_pow _)
    _ = 1 := Finset.prod_const_one

public theorem manuscript_sinc_fourth_product_real_tendsto_one
    {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    Tendsto (fun ε : ℝ => manuscript_sinc_fourth_product ε (fun i => (x i : ℂ)))
      (𝓝 0) (𝓝 1) := by
  classical
  have hc : Continuous manuscript_complex_sinc :=
    continuous_iff_continuousAt.mpr fun z => (manuscript_complex_sinc_analytic z).continuousAt
  have hp (s : Finset ι) : Continuous
      (fun ε : ℝ => ∏ i ∈ s, (manuscript_complex_sinc ((ε : ℂ) * (x i : ℂ)))^4) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (continuous_const : Continuous (fun _ : ℝ => (1 : ℂ)))
    | insert i s hi ih =>
      have H : Continuous (fun ε : ℝ => (manuscript_complex_sinc ((ε : ℂ) * (x i : ℂ)))^4) :=
        (hc.comp (Complex.continuous_ofReal.mul continuous_const)).pow 4
      have Hc : Continuous ((fun p : ℂ × ℂ => p.1 * p.2) ∘
          fun ε : ℝ => ((manuscript_complex_sinc ((ε : ℂ) * (x i : ℂ)))^4,
            ∏ j ∈ s, (manuscript_complex_sinc ((ε : ℂ) * (x j : ℂ)))^4)) :=
        continuous_mul.comp (H.prodMk ih)
      have Hl : Continuous (fun ε : ℝ =>
          (manuscript_complex_sinc ((ε : ℂ) * (x i : ℂ)))^4 *
            ∏ j ∈ s, (manuscript_complex_sinc ((ε : ℂ) * (x j : ℂ)))^4) :=
        Hc.congr (fun _ => rfl)
      simpa only [Finset.prod_insert hi] using Hl
  have h := (hp Finset.univ).tendsto 0
  simpa only [manuscript_sinc_fourth_product, Complex.ofReal_zero, zero_mul,
    manuscript_complex_sinc_zero, one_pow, Finset.prod_const_one] using h

end TuranConvex
