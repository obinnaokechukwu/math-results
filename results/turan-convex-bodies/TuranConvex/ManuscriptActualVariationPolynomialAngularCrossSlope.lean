module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.ManuscriptActualNormalizedEvenMomentSlope
import TuranConvex.ManuscriptActualNormalizedEvenMomentQuotientBound
import TuranConvex.ManuscriptActualVariationPolynomialCrossMoments
import TuranConvex.ManuscriptActualComparisonSupportBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set Filter
open scoped ENNReal ComplexConjugate Topology

namespace TuranConvex

/-- The actual mixed spectral cross in §6, lines 1011–1016, has this linear
first variation in the true support/radial path derivative. The finite
physical moment identity is applied a.e. separately at each s; the limit
is then taken on the physical moment sums, not on an assumed common set
of Fourier directions. -/
public theorem manuscript_actual_variation_polynomial_angular_cross_slope
    (d r : ℕ) (l : Filter ℝ) [l.IsCountablyGenerated]
    (hs₀ : Tendsto (fun s : ℝ => s) l (𝓝 (0 : ℝ)))
    (hsne : ∀ᶠ s : ℝ in l, s ≠ 0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    let B₀ := closedBall (0 : E) 1
    let b := μ.real B₀
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    ∀ (X : ℝ → Set E) (Fᵣ Fₕ : ℝ → S → ℝ) (g : S → ℝ), Continuous g →
      ∀ (B : ℝ), 0 ≤ B → ∀ (αᵣ αₕ : ℝ → ℝ), Tendsto αᵣ l (𝓝 0) → Tendsto αₕ l (𝓝 0) →
      let R := fun (s : ℝ) (θ : S) => (gauge (X s) (θ : E))⁻¹
      let h := fun (s : ℝ) (θ : S) => sSup ((fun y => inner ℝ (θ : E) y) '' X s)
      (∀ᶠ s in l, IsCompact (X s) ∧ Convex ℝ (X s) ∧
        (∀ x ∈ X s, -x ∈ X s) ∧ (interior (X s)).Nonempty ∧
        closedBall (0 : E) (1/2) ⊆ X s ∧ X s ⊆ closedBall 0 2 ∧
        (∀ θ, R s θ = 1+s*Fᵣ s θ) ∧ (∀ θ, h s θ = 1+s*Fₕ s θ) ∧
        (∀ θ, |Fᵣ s θ| ≤ B) ∧ (∀ θ, |Fₕ s θ| ≤ B) ∧
        (∀ θ, |Fᵣ s θ-g θ| ≤ αᵣ s) ∧ (∀ θ, |Fₕ s θ-g θ| ≤ αₕ s) ∧ B*|s| ≤ 1/2) →
      ∀ (q : S → Fin (r+1) → ℝ), (∀ j, Measurable (fun θ => q θ j)) →
        ∀ Q : ℝ, 0 ≤ Q → (∀ θ j, |q θ j| ≤ Q) →
      let Θ := fun s => compareShapeVariation_manuscriptLiteralFourier
        ((X s).indicator (fun _ : E => (↑((μ.real (X s))⁻¹) : ℂ)))
      let ψ := fun (s : ℝ) (θ : S) (t : ℝ) => Θ s ((t/h s θ) • (θ : E))
      let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
        compareShapeVariation_manuscriptLiteralFourier (B₀.indicator (fun _ => (1 : ℂ))) (t • (e : E))
      let P := fun (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
        compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e : E))
      let κ := b * ((2 * Real.pi)^(d+1))⁻¹
      let c := fun j : ℕ => ∫ θ : S, (inner ℝ (e : E) (θ : E))^(2*j) ∂σ
      let W := fun (θ : S) (j : ℕ) (u : S) => (inner ℝ (θ : E) (u : E))^(2*j)
      let M₀ := fun (θ : S) (j : ℕ) => ((d+1 : ℝ)/(d+1+(2*j : ℕ) : ℝ)) *
        ∫ z : S, W θ j z ∂σ
      let M₁ := fun (θ : S) (j : ℕ) => (d+1 : ℝ)*(∫ z : S, W θ j z*g z ∂σ) -
        M₀ θ j*((d+1 : ℝ)*(∫ z : S, g z ∂σ)+((2*j : ℕ) : ℝ)*g θ)
      let C := fun s => ∫ θ : S, κ * (∫ ξ : E,
        ((ψ s θ ‖ξ‖ - Φ ‖ξ‖) * conj (P θ ‖ξ‖)).re ∂μ) ∂σ
      Tendsto (fun s => C s/s) l
        (𝓝 (∫ θ : S, ∑ j : Fin (r+1), (q θ j / c j.val)*(M₁ θ j.val) ∂σ)) := by
  intro E μ ν σ S B₀ b e X Fᵣ Fₕ g hg B hB αᵣ αₕ haᵣ haₕ R h hX q hq Q hQ hqB
    Θ ψ Φ P κ c W M₀ M₁ C
  let M := fun (s : ℝ) (θ : S) (j : ℕ) =>
    (∫ x in X s, (inner ℝ (θ : E) x)^(2*j) ∂μ) / (μ.real (X s)*(h s θ)^(2*j))
  let coeff := fun (θ : S) (j : Fin (r+1)) => q θ j / c j.val
  let F := fun (s : ℝ) (θ : S) => ∑ j : Fin (r+1), coeff θ j * ((M s θ j.val-M₀ θ j.val)/s)
  let L := fun θ : S => ∑ j : Fin (r+1), coeff θ j * M₁ θ j.val
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  have hCM (j : Fin (r+1)) : Measurable (fun θ : S => coeff θ j) :=
    (hq j).div measurable_const
  have hM0meas (j : ℕ) : Measurable (M₀ · j) := by
    let a := fun p : S × S => W p.1 j p.2
    have hA : Continuous a :=
      (((continuous_subtypeVal : Continuous (fun θ : S => (θ : E))).comp continuous_fst).inner
        ((continuous_subtypeVal : Continuous (fun θ : S => (θ : E))).comp continuous_snd)).pow _
    have hInt : Measurable (fun θ : S => ∫ z : S, a (θ,z) ∂σ) :=
      hA.measurable.stronglyMeasurable.integral_prod_right'.measurable
    exact measurable_const.mul hInt
  have hMMeas (s : ℝ) (hc : IsCompact (X s))
      (hHalf : closedBall (0 : E) (1/2) ⊆ X s) (hTop : X s ⊆ closedBall 0 2)
      (j : ℕ) : Measurable (fun θ : S => M s θ j) := by
    let a := fun p : S × E => (inner ℝ (p.1 : E) p.2)^(2*j)
    have hA : Continuous a :=
      (((continuous_subtypeVal : Continuous (fun θ : S => (θ : E))).comp continuous_fst).inner
        continuous_snd).pow _
    have hNum : Measurable (fun θ : S => ∫ x : E, a (θ,x) ∂(μ.restrict (X s))) :=
      hA.measurable.stronglyMeasurable.integral_prod_right'.measurable
    have hH : Continuous (h s) := (manuscript_actual_comparison_support_bounds (X s) hc hHalf hTop).1
    exact hNum.div (measurable_const.mul (hH.measurable.pow_const (2*j)))
  have hFmeas : ∀ᶠ s in l, AEStronglyMeasurable (F s) σ := by
    filter_upwards [hX] with s hs
    obtain ⟨hc,_,_,_,hh,ht,_,_,_,_,_,_,_⟩ := hs
    have hsM : Measurable (F s) := by
      exact Finset.measurable_fun_sum _ fun j _ =>
        (hCM j).mul (((hMMeas s hc hh ht j.val).sub (hM0meas j.val)).div measurable_const)
    exact hsM.aestronglyMeasurable
  let K := fun j : Fin (r+1) =>
    (manuscript_actual_normalized_even_moment_quotient_bound d j.val).choose
  let bound := ∑ j : Fin (r+1), (Q * |(c j.val)⁻¹|)*(K j*B)
  have hBound : ∀ᶠ s in l, ∀ᵐ θ : S ∂σ, ‖F s θ‖ ≤ bound := by
    filter_upwards [hX,hsne] with s hs hne
    obtain ⟨hc,hconv,hsym,hi,_,_,hr,hh,hfr,hfh,_,_,hsmall⟩ := hs
    refine ae_of_all σ fun θ => ?_
    rw [Real.norm_eq_abs]
    change |∑ j : Fin (r+1), coeff θ j * ((M s θ j.val-M₀ θ j.val)/s)| ≤ bound
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    have hBase : (((d+1 : ℕ) : ℝ) / (((d+1+2*j.val : ℕ) : ℝ))) *
        (∫ z : S, W θ j.val z ∂σ) = M₀ θ j.val := by
      change (((d+1 : ℕ) : ℝ) / (((d+1+2*j.val : ℕ) : ℝ))) *
        (∫ z : S, W θ j.val z ∂σ) =
        ((d+1 : ℝ)/(d+1+(2*j.val : ℕ) : ℝ)) * (∫ z : S, W θ j.val z ∂σ)
      simp only [Nat.cast_add, Nat.cast_one]
    have hRaw := (manuscript_actual_normalized_even_moment_quotient_bound d j.val).choose_spec.2
      (X s) hc hconv hsym hi s B hne hB hsmall (Fᵣ s) (Fₕ s) hr hh hfr hfh θ
    change |(M s θ j.val - (((d+1 : ℕ) : ℝ) / (((d+1+2*j.val : ℕ) : ℝ))) *
        (∫ z : S, W θ j.val z ∂σ))/s| ≤ K j*B at hRaw
    rw [hBase] at hRaw
    have hj : |(M s θ j.val-M₀ θ j.val)/s| ≤ K j*B := hRaw
    have hQA : |coeff θ j| ≤ Q*|(c j.val)⁻¹| := by
      change |q θ j / c j.val| ≤ _
      rw [div_eq_mul_inv,abs_mul]
      exact mul_le_mul_of_nonneg_right (hqB θ j) (abs_nonneg _)
    rw [abs_mul]
    exact mul_le_mul hQA hj (abs_nonneg _) (mul_nonneg hQ (abs_nonneg _))
  have hPath : ∀ᶠ s in l, IsCompact (X s) ∧ Convex ℝ (X s) ∧
      (∀ x ∈ X s, -x ∈ X s) ∧ (interior (X s)).Nonempty ∧
      (∀ θ, R s θ = 1+s*Fᵣ s θ) ∧ (∀ θ, h s θ = 1+s*Fₕ s θ) ∧
      (∀ θ, |Fᵣ s θ| ≤ B) ∧ (∀ θ, |Fₕ s θ| ≤ B) ∧
      (∀ θ, |Fᵣ s θ-g θ| ≤ αᵣ s) ∧ (∀ θ, |Fₕ s θ-g θ| ≤ αₕ s) ∧ B*|s| ≤ 1 := by
    filter_upwards [hX] with s hs
    obtain ⟨hc,hconv,hsym,hi,_,_,hr,hh,hfr,hfh,ha,ha',hsmall⟩ := hs
    exact ⟨hc,hconv,hsym,hi,hr,hh,hfr,hfh,ha,ha',hsmall.trans (by norm_num)⟩
  have hLim : ∀ᵐ θ : S ∂σ, Tendsto (fun s => F s θ) l (𝓝 (L θ)) := by
    refine ae_of_all σ fun θ => ?_
    change Tendsto (fun s => ∑ j : Fin (r+1), coeff θ j*((M s θ j.val-M₀ θ j.val)/s)) l
      (𝓝 (∑ j : Fin (r+1), coeff θ j*M₁ θ j.val))
    apply tendsto_finsetSum _
    intro j _
    have hJ : Tendsto (fun s => (M s θ j.val-M₀ θ j.val)/s) l (𝓝 (M₁ θ j.val)) :=
      manuscript_actual_normalized_even_moment_slope d j.val l hs₀ hsne
        X Fᵣ Fₕ g hg B αᵣ αₕ haᵣ haₕ hPath θ
    exact Filter.Tendsto.const_mul _ hJ
  have hD := tendsto_integral_filter_of_dominated_convergence
    (μ := σ) (fun _ : S => bound) hFmeas hBound (integrable_const bound) hLim
  have hCE : (fun s => ∫ θ : S, F s θ ∂σ) =ᶠ[l] (fun s => C s/s) := by
    filter_upwards [hX] with s hs
    obtain ⟨hc,_,hsym,_,hHalf,hTop,_,_,_,_,_,_,_⟩ := hs
    have hCrossEq := manuscript_actual_variation_polynomial_cross_moments_ae r (X s) hc hsym hHalf hTop q
    have hLit : C s = ∫ θ : S, ∑ j : Fin (r+1), coeff θ j*(M s θ j.val-M₀ θ j.val) ∂σ :=
      integral_congr_ae hCrossEq
    change (∫ θ : S, F s θ ∂σ) = C s/s
    rw [hLit, ← integral_div]
    apply integral_congr_ae
    refine ae_of_all σ fun θ => ?_
    change (∑ j : Fin (r+1), coeff θ j * ((M s θ j.val-M₀ θ j.val)/s)) =
      (∑ j : Fin (r+1), coeff θ j * (M s θ j.val-M₀ θ j.val))/s
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_div_assoc]
  exact hD.congr' hCE

end TuranConvex
