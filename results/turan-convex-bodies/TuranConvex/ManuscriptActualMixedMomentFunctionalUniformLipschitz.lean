module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptFiniteMomentFunctionalUniformLipschitz
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace TuranConvex

/-- The actual finite moment cross functional from the verified
angular first-variation theorem (paper lines 1011–1016). Its constants,
moment normalization and sphere measure are literal. -/
@[expose] public noncomputable def manuscript_actual_mixed_moment_functional
    (d r : ℕ)
    (q : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (g : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ) : ℝ :=
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ : Measure E := volume
  let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
  let S := sphere (0:E) 1
  let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
    rw [mem_sphere,dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
  let c := fun j : ℕ => ∫ θ : S,(inner ℝ (e:E) (θ:E))^(2*j) ∂σ
  let W := fun (θ : S) (j : ℕ) (u : S) => (inner ℝ (θ:E) (u:E))^(2*j)
  let M₀ := fun (θ : S) (j : ℕ) => ((d+1:ℝ)/(d+1+(2*j:ℕ):ℝ)) *
    ∫ z : S,W θ j z ∂σ
  let M₁ := fun (θ : S) (j : ℕ) => (d+1:ℝ)*(∫ z : S,W θ j z*g z ∂σ) -
    M₀ θ j*((d+1:ℝ)*(∫ z : S,g z ∂σ)+((2*j:ℕ):ℝ)*g θ)
  ∫ θ : S,∑ j : Fin (r+1),(q θ j/c j.val)*M₁ θ j.val ∂σ

/-- The actual cross slope is uniformly continuous as a functional
of the true limiting support field. The bound uses the literal
bounded even directional kernels and their normalized moments. -/
public theorem manuscript_actual_mixed_moment_functional_uniform_lipschitz
    (d r : ℕ)
    (q : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Measurable (fun θ => q θ j))
    (Q : ℝ) (hQ : 0 ≤ Q) (hqB : ∀ θ j, |q θ j| ≤ Q) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    ∃ C ≥ 0, ∀ (f g : S → ℝ), Continuous f → Continuous g →
      ∀ η ≥ 0, (∀ θ, |f θ-g θ| ≤ η) →
        |manuscript_actual_mixed_moment_functional d r q f-
          manuscript_actual_mixed_moment_functional d r q g| ≤ C*η := by
  intro E S
  let μ : Measure E := volume
  let ν := μ.toSphere
  let σ := (ν univ)⁻¹ • ν
  let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
    rw [mem_sphere,dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
  let c := fun j : ℕ => ∫ θ : S,(inner ℝ (e:E) (θ:E))^(2*j) ∂σ
  let W := fun (θ : S) (j : Fin (r+1)) (u : S) => (inner ℝ (θ:E) (u:E))^(2*j.val)
  let D : ℝ := d+1
  let k (j : Fin (r+1)) : ℝ := ((2*j.val:ℕ):ℝ)
  let M := fun (θ : S) (j : Fin (r+1)) => (D/(D+k j))*∫ z : S,W θ j z ∂σ
  let coeff := fun (θ : S) (j : Fin (r+1)) => q θ j/c j.val
  let B := fun j : Fin (r+1) => Q*|(c j.val)⁻¹|
  let C := ∑ j : Fin (r+1),B j*(2*D+k j)
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hk (j : Fin (r+1)) : 0 ≤ k j := Nat.cast_nonneg _
  have hB (j : Fin (r+1)) : 0 ≤ B j := mul_nonneg hQ (abs_nonneg _)
  have hWm (j : Fin (r+1)) : Measurable (fun p : S×S => W p.1 j p.2) := by
    have h : Continuous (fun p : S×S => inner ℝ (p.1:E) (p.2:E)) :=
      (((continuous_subtypeVal : Continuous (fun θ : S => (θ:E))).comp continuous_fst).inner
        ((continuous_subtypeVal : Continuous (fun θ : S => (θ:E))).comp continuous_snd))
    exact (h.pow _).measurable
  have hW (θ : S) (j : Fin (r+1)) (z : S) : |W θ j z| ≤ 1 := by
    dsimp only [W]
    rw [abs_pow]
    apply pow_le_one₀ (abs_nonneg _)
    have hn (u : S) : ‖(u:E)‖=1 := mem_sphere_zero_iff_norm.mp u.property
    simpa only [hn θ,hn z,mul_one] using abs_real_inner_le_norm (θ:E) (z:E)
  have hMm (j : Fin (r+1)) : Measurable (M · j) := by
    have h : Measurable (fun θ => ∫ z,W θ j z ∂σ) :=
      (hWm j).stronglyMeasurable.integral_prod_right'.measurable
    exact measurable_const.mul h
  have hM (θ : S) (j : Fin (r+1)) : |M θ j| ≤ 1 := by
    have hRatio : 0 ≤ D/(D+k j) := div_nonneg hD (add_nonneg hD (hk j))
    have hRatio1 : D/(D+k j) ≤ 1 := by
      apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hDpos (hk j))).mpr
      simpa only [one_mul] using le_add_of_nonneg_right (hk j)
    have hInt : |(∫ z,W θ j z ∂σ)| ≤ 1 := by
      have H := norm_integral_le_of_norm_le (f := W θ j) (integrable_const (μ := σ) (1:ℝ))
        (ae_of_all _ fun z => by
          show ‖W θ j z‖ ≤ 1
          rw [Real.norm_eq_abs]
          exact hW θ j z)
      simpa only [Real.norm_eq_abs,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using H
    change |(D/(D+k j))*∫ z,W θ j z ∂σ| ≤ 1
    rw [abs_mul,abs_of_nonneg hRatio]
    exact (mul_le_mul hRatio1 hInt (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hcm (j : Fin (r+1)) : Measurable (coeff · j) := (hq j).div measurable_const
  have hc (θ : S) (j : Fin (r+1)) : |coeff θ j| ≤ B j := by
    change |q θ j/c j.val| ≤ Q*|(c j.val)⁻¹|
    rw [div_eq_mul_inv,abs_mul]
    exact mul_le_mul_of_nonneg_right (hqB θ j) (abs_nonneg _)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => mul_nonneg (hB j)
    (add_nonneg (mul_nonneg zero_le_two hD) (hk j)))
  refine ⟨C,hC,?_⟩
  intro f g hf hg η hη hDiff
  obtain ⟨F,hF⟩ := (isCompact_range hf.abs).bddAbove
  obtain ⟨G,hG⟩ := (isCompact_range hg.abs).bddAbove
  let K := max (max F G) 0
  have hK : 0 ≤ K := le_max_right _ _
  have hFb (z : S) : |f z| ≤ K := (hF ⟨z,rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hGb (z : S) : |g z| ≤ K := (hG ⟨z,rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  exact manuscript_finite_moment_functional_uniform_lipschitz σ r W M coeff D k B
    hD hk hB hWm hMm hcm hW hM hc f g hf.measurable hg.measurable K η hK hη hFb hGb hDiff

end TuranConvex
