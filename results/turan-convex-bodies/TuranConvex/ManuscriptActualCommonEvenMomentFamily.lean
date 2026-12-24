module
public import TuranConvex.ManuscriptEvenCoordinateMonomialSmoothEven
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualCommonMomentCutoff
import TuranConvex.ManuscriptCommonMomentGramPositiveIntegral
import TuranConvex.ManuscriptCommonMomentGramFiniteInverse
import TuranConvex.ManuscriptActualMomentGramAction
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MeasureTheory Set Metric
open scoped BigOperators ContDiff

namespace TuranConvex

public theorem manuscript_actual_common_even_moment_family (d N : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let I := ManuscriptEvenMultiIndex d N
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : I → ℝ, ∃ V : E → ℝ,
      ContDiff ℝ ∞ V ∧ Function.Even V ∧ HasCompactSupport V ∧
      tsupport V ⊆ ball 0 (1/2) ∧ Integrable V ∧
      (∀ i : I, (∫ x, V x * manuscript_even_coordinate_monomial i x) = t i) ∧
      (∫ x, (V x)^2) ≤ C * ‖t‖^2 := by
  intro E I
  obtain ⟨χ,hχA,hχE,hχN,hχ1,hχC,hχS⟩ := manuscript_actual_common_moment_cutoff d
  let Φ := fun (i : I) (x : E) => manuscript_even_coordinate_monomial i x
  have hΦA (i : I) : ContDiff ℝ ∞ (Φ i) :=
    (manuscript_even_coordinate_monomial_smooth_even i).1
  have hΦE (i : I) : Function.Even (Φ i) :=
    (manuscript_even_coordinate_monomial_smooth_even i).2
  let M := fun (i j : I) => ∫ x, χ x * Φ i x * Φ j x
  have hM (c : I → ℝ) (hc : c ≠ 0) :
      0 < ∑ i, c i * ∑ j, M i j * c j := by
    have hP := manuscript_common_moment_Gram_positive_integral χ hχA.continuous hχC hχN
      hχ1 Φ (fun i => (hΦA i).continuous) c
      (manuscript_even_monomial_nonzero_on_inner_ball c hc)
    rw [(manuscript_actual_moment_Gram_action χ hχA.continuous hχC
      Φ (fun i => (hΦA i).continuous) c).2] at hP
    exact hP
  obtain ⟨L,hL⟩ := manuscript_common_moment_Gram_finite_inverse M hM
  let Lc := LinearMap.toContinuousLinearMap L
  have hχK : IsCompact (tsupport χ) := hχC
  obtain ⟨A,hA⟩ := (hχK.image hχA.continuous).bddAbove
  let B := max A 0
  have hB : 0 ≤ B := le_max_right A 0
  have hχB (x : E) : χ x ≤ B := by
    by_cases hx : x ∈ tsupport χ
    · exact (hA (mem_image_of_mem χ hx)).trans (le_max_left A 0)
    · have hzero : χ x = 0 := by
        by_contra hn
        exact hx (subset_tsupport χ hn)
      rw [hzero]
      exact hB
  let C := B * ((Fintype.card I : ℝ) * ‖Lc‖)
  refine ⟨C,mul_nonneg hB (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)),?_⟩
  intro t
  let c := L t
  let P := fun x : E => ∑ i, c i * Φ i x
  let V := fun x : E => χ x * P x
  have hPA : ContDiff ℝ ∞ P :=
    ContDiff.sum (fun i _ => contDiff_const.mul (hΦA i))
  have hVA : ContDiff ℝ ∞ V := hχA.mul hPA
  have hVE : Function.Even V := by
    intro x
    change χ (-x) * (∑ i, c i * Φ i (-x)) = χ x * ∑ i, c i * Φ i x
    rw [hχE x]
    apply congrArg (fun z : ℝ => χ x * z)
    apply Finset.sum_congr rfl
    intro i _
    rw [hΦE i x]
  have hVC : HasCompactSupport V := hχC.mul_right
  have hVS : tsupport V ⊆ ball 0 (1/2) := tsupport_mul_subset_left.trans hχS
  have hV2S : HasCompactSupport (fun x => (V x)^2) := by
    rw [show (fun x => (V x)^2) = V*V from funext (fun x => pow_two (V x))]
    exact hVC.mul_right
  have hV2 : Integrable (fun x => (V x)^2) :=
    (hVA.continuous.pow 2).integrable_of_hasCompactSupport hV2S
  have hQP : Integrable (fun x => χ x * (P x)^2) :=
    (hχA.continuous.mul (hPA.continuous.pow 2)).integrable_of_hasCompactSupport hχC.mul_right
  have hAct := manuscript_actual_moment_Gram_action χ hχA.continuous hχC
    Φ (fun i => (hΦA i).continuous) c
  have hMom (i : I) : (∫ x, V x * Φ i x) = t i := (hAct.1 i).trans (hL t i)
  have hQuad : (∫ x, χ x * (P x)^2) = ∑ i, c i * t i := by
    have H := hAct.2
    change (∫ x, χ x * (P x)^2) = ∑ i, c i * ∑ j, M i j * c j at H
    exact H.trans (Finset.sum_congr rfl (fun i _ => congrArg (fun z => c i * z) (hL t i)))
  refine ⟨V,hVA,hVE,hVC,hVS,hVA.continuous.integrable_of_hasCompactSupport hVC,hMom,?_⟩
  have hQBound : (∫ x, (V x)^2) ≤ B * ∫ x, χ x * (P x)^2 := by
    rw [← integral_const_mul]
    apply integral_mono hV2 (hQP.const_mul B)
    intro x
    change (χ x * P x)^2 ≤ B * (χ x * (P x)^2)
    calc
      _ = χ x * (χ x * (P x)^2) := by rw [mul_pow,pow_two (χ x),mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hχB x) (mul_nonneg (hχN x) (sq_nonneg _))
  have hcB : ‖c‖ ≤ ‖Lc‖ * ‖t‖ := Lc.le_opNorm t
  have hCoef : (∑ i, c i * t i) ≤ (Fintype.card I : ℝ) * (‖c‖ * ‖t‖) := by
    calc
      _ ≤ ∑ _i : I, ‖c‖ * ‖t‖ := by
        apply Finset.sum_le_sum
        intro i _
        calc
          c i * t i ≤ ‖c i * t i‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
          _ ≤ _ := by
            rw [norm_mul]
            exact mul_le_mul (norm_le_pi_norm c i) (norm_le_pi_norm t i)
              (norm_nonneg _) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hQT : (∑ i, c i * t i) ≤ (Fintype.card I : ℝ) * (‖Lc‖ * ‖t‖^2) := by
    refine hCoef.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    calc
      ‖c‖ * ‖t‖ ≤ (‖Lc‖ * ‖t‖) * ‖t‖ :=
        mul_le_mul_of_nonneg_right hcB (norm_nonneg _)
      _ = _ := by rw [pow_two,mul_assoc]
  calc
    _ ≤ B * ∫ x, χ x * (P x)^2 := hQBound
    _ ≤ B * ((Fintype.card I : ℝ) * (‖Lc‖ * ‖t‖^2)) :=
      mul_le_mul_of_nonneg_left (by rw [hQuad]; exact hQT) hB
    _ = _ := by change _ = (B * ((Fintype.card I : ℝ) * ‖Lc‖)) * ‖t‖^2; simp only [mul_assoc]

end TuranConvex
