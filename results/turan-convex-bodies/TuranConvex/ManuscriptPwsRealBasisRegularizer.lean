module
public import TuranConvex.ManuscriptPwsSincFourthProduct
public import Turan.Standalone.PoissonEuclideanCoordinates
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TuranConvex

@[expose] public noncomputable def manuscript_pws_real_basis_regularizer
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  manuscript_sinc_fourth_product ε (fun j => (b.repr x j : ℂ))

public theorem manuscript_pws_real_basis_regularizer_continuous
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    Continuous (manuscript_pws_real_basis_regularizer b ε) := by
  classical
  have hc : Continuous manuscript_complex_sinc :=
    continuous_iff_continuousAt.mpr fun z => (manuscript_complex_sinc_analytic z).continuousAt
  have hp (s : Finset (Fin d)) : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      ∏ j ∈ s, (manuscript_complex_sinc ((ε : ℂ) * (b.repr x j : ℂ)))^4) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℂ)))
    | insert i s hi ih =>
      have hEval : Continuous (fun z : EuclideanSpace ℝ (Fin d) => z i) :=
        PiLp.continuous_apply (p := (2 : ENNReal)) (fun _ : Fin d => ℝ) i
      have hComp : Continuous ((fun z : EuclideanSpace ℝ (Fin d) => z i) ∘ b.repr) :=
        Continuous.comp hEval b.repr.continuous
      have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin d) => b.repr x i) :=
        hComp.congr (fun _ => rfl)
      have H : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
          (manuscript_complex_sinc ((ε : ℂ) * (b.repr x i : ℂ)))^4) :=
        (hc.comp (continuous_const.mul (Complex.continuous_ofReal.comp hcoord))).pow 4
      have Hc : Continuous ((fun p : ℂ × ℂ => p.1 * p.2) ∘
          fun x : EuclideanSpace ℝ (Fin d) =>
            ((manuscript_complex_sinc ((ε : ℂ) * (b.repr x i : ℂ)))^4,
            ∏ j ∈ s, (manuscript_complex_sinc ((ε : ℂ) * (b.repr x j : ℂ)))^4)) :=
        continuous_mul.comp (H.prodMk ih)
      have Hl : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
          (manuscript_complex_sinc ((ε : ℂ) * (b.repr x i : ℂ)))^4 *
            ∏ j ∈ s, (manuscript_complex_sinc ((ε : ℂ) * (b.repr x j : ℂ)))^4) :=
        Hc.congr (fun _ => rfl)
      simpa only [Finset.prod_insert hi] using Hl
  exact hp Finset.univ

public theorem manuscript_pws_real_basis_regularizer_norm_le_one
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖manuscript_pws_real_basis_regularizer b ε x‖ ≤ 1 :=
  manuscript_sinc_fourth_product_real_norm_le_one ε (fun j => b.repr x j)

public theorem manuscript_pws_real_basis_regularizer_tendsto_one
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun ε => manuscript_pws_real_basis_regularizer b ε x) (𝓝 0) (𝓝 1) :=
  manuscript_sinc_fourth_product_real_tendsto_one (fun j => b.repr x j)

public theorem manuscript_pws_real_basis_regularizer_memLp
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : MemLp f 2 volume) :
    MemLp (fun x => manuscript_pws_real_basis_regularizer b ε x * f x) 2 volume :=
  hf.mono
    ((manuscript_pws_real_basis_regularizer_continuous b ε).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (manuscript_pws_real_basis_regularizer_norm_le_one b ε x))

end TuranConvex
