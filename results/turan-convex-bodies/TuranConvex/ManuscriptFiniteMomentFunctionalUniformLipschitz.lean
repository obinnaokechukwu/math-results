module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped ENNReal BigOperators
namespace TuranConvex

/-- Uniform continuity of the finite moment functional used to
compute the mixed angular first variation. All kernels and weights
are bounded here; the actual sphere specialization below supplies
these bounds from its literal moment formulas. -/
public theorem manuscript_finite_moment_functional_uniform_lipschitz
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℕ) (W : X → Fin (r+1) → X → ℝ)
    (M c : X → Fin (r+1) → ℝ) (D : ℝ) (k C : Fin (r+1) → ℝ)
    (hD : 0 ≤ D) (hk : ∀ j, 0 ≤ k j) (hC : ∀ j, 0 ≤ C j)
    (hWm : ∀ j, Measurable (fun p : X×X => W p.1 j p.2))
    (hMm : ∀ j, Measurable (fun θ => M θ j))
    (hcm : ∀ j, Measurable (fun θ => c θ j))
    (hW : ∀ θ j z, |W θ j z| ≤ 1) (hM : ∀ θ j, |M θ j| ≤ 1)
    (hc : ∀ θ j, |c θ j| ≤ C j)
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (B η : ℝ) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hF : ∀ z, |f z| ≤ B) (hG : ∀ z, |g z| ≤ B)
    (hDiff : ∀ z, |f z-g z| ≤ η) :
    let T := fun (u : X → ℝ) (θ : X) (j : Fin (r+1)) =>
      D*(∫ z, W θ j z*u z ∂μ)-M θ j*(D*(∫ z,u z ∂μ)+k j*u θ)
    let L := fun (u : X → ℝ) => ∫ θ, ∑ j : Fin (r+1), c θ j*T u θ j ∂μ
    |L f-L g| ≤ (∑ j : Fin (r+1), C j*(2*D+k j))*η := by
  intro T L
  let P (u : X → ℝ) (θ : X) := ∑ j : Fin (r+1), c θ j*T u θ j
  let Z := ∑ j : Fin (r+1), C j*(2*D+k j)
  have hMean (v : X → ℝ) (R : ℝ) (hR : ∀ z, |v z| ≤ R) :
      |(∫ z,v z ∂μ)| ≤ R := by
    have h := norm_integral_le_of_norm_le (f := v) (integrable_const (μ := μ) R)
      (ae_of_all _ fun z => by
        show ‖v z‖ ≤ R
        rw [Real.norm_eq_abs]
        exact hR z)
    simpa only [Real.norm_eq_abs,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using h
  have hInt (v : X → ℝ) (hv : Measurable v) (R : ℝ) (hR : ∀ z, |v z| ≤ R) :
      Integrable v μ :=
    Integrable.of_bound hv.aestronglyMeasurable R
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hR z)
  have hWrow (θ : X) (j : Fin (r+1)) : Measurable (W θ j) :=
    (hWm j).comp (measurable_const.prodMk measurable_id)
  have hProdB (u : X → ℝ) (R : ℝ) (hR : 0 ≤ R) (hu : ∀ z, |u z| ≤ R)
      (θ : X) (j : Fin (r+1)) (z : X) : |W θ j z*u z| ≤ R := by
    rw [abs_mul]
    calc
      _ ≤ |W θ j z| *R := mul_le_mul_of_nonneg_left (hu z) (abs_nonneg _)
      _ ≤ 1*R := mul_le_mul_of_nonneg_right (hW θ j z) hR
      _ = _ := one_mul _
  have hTbound (u : X → ℝ) (R : ℝ) (hR : 0 ≤ R) (hu : ∀ z, |u z| ≤ R)
      (θ : X) (j : Fin (r+1)) : |T u θ j| ≤ (2*D+k j)*R := by
    have hTerm₁ : |(∫ z,W θ j z*u z ∂μ)| ≤ R :=
      hMean _ _ (hProdB u R hR hu θ j)
    have hTerm₂ := hMean u R hu
    have hInside : |D*(∫ z,u z ∂μ)+k j*u θ| ≤ D*R+k j*R := by
      calc
        _ ≤ |D*(∫ z,u z ∂μ)| + |k j*u θ| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul,abs_mul,abs_of_nonneg hD,abs_of_nonneg (hk j)]
          exact add_le_add (mul_le_mul_of_nonneg_left hTerm₂ hD)
            (mul_le_mul_of_nonneg_left (hu θ) (hk j))
    change |D*(∫ z,W θ j z*u z ∂μ)-M θ j*(D*(∫ z,u z ∂μ)+k j*u θ)| ≤ _
    calc
      _ ≤ |D*(∫ z,W θ j z*u z ∂μ)| + |M θ j*(D*(∫ z,u z ∂μ)+k j*u θ)| := by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le
          (D*(∫ z,W θ j z*u z ∂μ)) 0 (M θ j*(D*(∫ z,u z ∂μ)+k j*u θ))
      _ ≤ D*R+1*(D*R+k j*R) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hD]
        exact add_le_add (mul_le_mul_of_nonneg_left hTerm₁ hD)
          (mul_le_mul (hM θ j) hInside (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hPbound (u : X → ℝ) (R : ℝ) (hR : 0 ≤ R) (hu : ∀ z, |u z| ≤ R)
      (θ : X) : |P u θ| ≤ Z*R := by
    change |∑ j : Fin (r+1),c θ j*T u θ j| ≤ _
    calc
      _ ≤ ∑ j : Fin (r+1),|c θ j*T u θ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (r+1),C j*((2*D+k j)*R) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hc θ j) (hTbound u R hR hu θ j) (abs_nonneg _) (hC j)
      _ = _ := by
        dsimp only [Z]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hTm (u : X → ℝ) (hu : Measurable u) (j : Fin (r+1)) : Measurable (T u · j) := by
    have hP' : Measurable (fun p : X×X => W p.1 j p.2*u p.2) :=
      (hWm j).mul (hu.comp measurable_snd)
    have hR : Measurable (fun θ => ∫ z, W θ j z*u z ∂μ) :=
      hP'.stronglyMeasurable.integral_prod_right'.measurable
    exact (measurable_const.mul hR).sub
      ((hMm j).mul (measurable_const.add (measurable_const.mul hu)))
  have hPi (u : X → ℝ) (hu : Measurable u) (R : ℝ) (hR : 0 ≤ R) (hU : ∀ z, |u z| ≤ R) :
      Integrable (P u) μ := hInt _
    (Finset.measurable_fun_sum _ fun j _ => (hcm j).mul (hTm u hu j)) _
    (hPbound u R hR hU)
  let w := fun z => f z-g z
  have hTi (θ : X) (j : Fin (r+1)) :
      T w θ j = T f θ j-T g θ j := by
    have hEq (z : X) : W θ j z*w z = W θ j z*f z-W θ j z*g z := by dsimp only [w]; ring
    have hId : (fun z => W θ j z*w z) = fun z => W θ j z*f z-W θ j z*g z :=
      funext hEq
    have hIf : Integrable (fun z => W θ j z*f z) μ :=
      hInt _ ((hWrow θ j).mul hf) B (hProdB f B hB hF θ j)
    have hIg : Integrable (fun z => W θ j z*g z) μ :=
      hInt _ ((hWrow θ j).mul hg) B (hProdB g B hB hG θ j)
    have hSub : (∫ z,W θ j z*f z-W θ j z*g z ∂μ) =
        (∫ z,W θ j z*f z ∂μ)-(∫ z,W θ j z*g z ∂μ) := integral_sub hIf hIg
    have hSubMean : (∫ z,f z-g z ∂μ) =
        (∫ z,f z ∂μ)-(∫ z,g z ∂μ) := integral_sub (hInt _ hf B hF) (hInt _ hg B hG)
    dsimp only [T,w]
    rw [show (fun z => W θ j z*(f z-g z)) = (fun z => W θ j z*f z-W θ j z*g z) from hId,
      hSub,hSubMean]
    ring
  have hPeq : P w = fun θ => P f θ-P g θ := by
    funext θ
    dsimp only [P]
    simp only [hTi,mul_sub,Finset.sum_sub_distrib]
  have hLeq : L w = L f-L g := by
    change (∫ θ,P w θ ∂μ) = (∫ θ,P f θ ∂μ)-(∫ θ,P g θ ∂μ)
    rw [hPeq,integral_sub (hPi f hf B hB hF) (hPi g hg B hB hG)]
  change |L f-L g| ≤ Z*η
  rw [←hLeq]
  exact hMean _ _ (hPbound w η hη hDiff)

end TuranConvex
