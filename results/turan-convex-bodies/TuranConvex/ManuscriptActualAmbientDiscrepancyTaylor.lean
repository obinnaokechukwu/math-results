module
public import TuranConvex.ManuscriptAmbientLiteralFourierSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptActualNormalizedIndicatorEvenRealUnitMass
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set
open scoped Pointwise InnerProductSpace BigOperators ComplexConjugate

namespace TuranConvex

private theorem manuscriptAmbient_ray_from_series
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E → ℂ} {p : FormalMultilinearSeries ℝ E ℂ}
    (hp : HasFPowerSeriesAt Z p 0) (v : E) (h : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Z ((t/h) • v)) 0 =
      ((n.factorial : ℝ)/h^n) • p n (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (h⁻¹ • v)
  have hL (t : ℝ) : L t = (t/h) • v := by
    simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_smul, div_eq_mul_inv]
  have hcomp : (fun t : ℝ => Z ((t/h) • v)) = Z ∘ L := by
    funext t
    change _ = Z (L t)
    rw [hL]
  have hpL : HasFPowerSeriesAt Z p (L 0) := by
    simpa only [map_zero] using hp
  obtain ⟨radius,hball⟩ := hpL.compContinuousLinearMap (u := L) (x := (0 : ℝ))
  have hScaled :
      iteratedDeriv n (Z ∘ L) 0 = n.factorial • p n (fun _ => h⁻¹ • v) := by
    have ht := hball.factorial_smul (1 : ℝ) n
    have hvec : (L : ℝ → E) ∘ (fun _ : Fin n => (1 : ℝ)) = (fun _ => h⁻¹ • v) := by
      funext j
      change L 1 = _
      rw [hL, one_div]
    simpa only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one,
      one_smul, FormalMultilinearSeries.compContinuousLinearMap_apply, hvec] using ht.symm
  have hScale : p n (fun _ => h⁻¹ • v) = (h⁻¹)^n • p n (fun _ => v) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (p n).map_smul_univ (fun _ : Fin n => h⁻¹) (fun _ => v)
  rw [hcomp,hScaled,hScale,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_pow,← div_eq_mul_inv]

/-- Actual ambient quotient of the normalized original compact-supported
transform and the normalized indicator transform. The directional jets
are all restrictions of a single ambient formal power series. -/
public theorem manuscript_actual_ambient_discrepancy_taylor_and_rays
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hTop : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) 2)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let F := compareShapeVariation_manuscriptLiteralFourier f
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    let Z := fun ξ : E => (F ξ-(Θ ξ)^2)/(2*Θ ξ)
    F 0 = 1 → (∀ ξ, (F ξ).im = 0) → Function.Even F →
    ∃ p : FormalMultilinearSeries ℝ E ℂ,
      HasFPowerSeriesAt Z p 0 ∧
      HasFPowerSeriesAt (fun ξ => (Z ξ).re) (Complex.reCLM.compFormalMultilinearSeries p) 0 ∧
      Z 0 = 0 ∧ (∀ ξ, (Z ξ).im = 0) ∧ Function.Even Z ∧
      ∀ (θ : sphere (0 : E) 1) (n : ℕ),
        iteratedDeriv n (fun t : ℝ => Z ((t/h θ) • (θ : E))) 0 =
          ((n.factorial : ℝ)/(h θ)^n) • p n (fun _ => (θ : E)) := by
  intro E μ F Θ h Z hF0 hFreal hFe
  let g := K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ))
  have hg : Integrable g ∧ Function.support g ⊆ K ∧ Θ 0 = 1 ∧
      Function.Even Θ ∧ ∀ ξ, conj (Θ ξ) = Θ ξ :=
    manuscript_actual_normalized_indicator_volume_phase_and_symmetry K hK hSym hb
  have hgb (x : E) (hx : g x ≠ 0) : ‖x‖ ≤ 2 := by
    have hy := hTop (hg.2.1 (Function.mem_support.mpr hx))
    simpa only [mem_closedBall, dist_zero_right] using hy
  have hfb (x : E) (hx : f x ≠ 0) : ‖x‖ ≤ 4 := by
    obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp (hSupp (Function.mem_support.mpr hx))
    have hy2 : ‖y‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hTop hy
    rw [norm_smul, Real.norm_of_nonneg (zero_le_two : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hy2 (zero_le_two : (0:ℝ) ≤ 2)).trans (by norm_num)
  have hFa : AnalyticAt ℝ F 0 :=
    (manuscript_ambient_literal_fourier_has_series f
      (hf.integrable_of_hasCompactSupport hComp) 4 hfb).hasFPowerSeriesAt.analyticAt
  have hΘa : AnalyticAt ℝ Θ 0 :=
    (manuscript_ambient_literal_fourier_has_series g hg.1 2 hgb).hasFPowerSeriesAt.analyticAt
  have ht : AnalyticAt ℝ (fun _ : E => (2:ℂ)) 0 := analyticAt_const
  have hden : (2:ℂ)*Θ 0 ≠ 0 := by rw [hg.2.2.1, mul_one]; exact two_ne_zero
  have hZa : AnalyticAt ℝ Z 0 := (hFa.sub (hΘa.pow 2)).div (ht.mul hΘa) hden
  obtain ⟨p,hp⟩ := hZa
  obtain ⟨radius,hp_ball⟩ := hp
  have hre : HasFPowerSeriesAt (fun ξ => (Z ξ).re)
      (Complex.reCLM.compFormalMultilinearSeries p) 0 :=
    ⟨radius, Complex.reCLM.comp_hasFPowerSeriesOnBall hp_ball⟩
  refine ⟨p,⟨radius,hp_ball⟩,hre,?_,?_,?_,?_⟩
  · change (F 0-(Θ 0)^2)/(2*Θ 0) = 0
    simp only [hF0,hg.2.2.1,one_pow,sub_self,zero_div]
  · intro ξ
    have hFof : ((F ξ).re : ℂ) = F ξ :=
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hFreal ξ))
    have hΘof : ((Θ ξ).re : ℂ) = Θ ξ := Complex.conj_eq_iff_re.mp (hg.2.2.2.2 ξ)
    let q : ℝ := ((F ξ).re - ((Θ ξ).re)^2)/(2 * (Θ ξ).re)
    have hq : Complex.ofReal q = Z ξ := by
      simp only [q, Z, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow,
        Complex.ofReal_mul, Complex.ofReal_ofNat, hFof, hΘof]
    rw [← hq, Complex.ofReal_im]
  · intro ξ
    change (F (-ξ) - (Θ (-ξ))^2)/(2*Θ (-ξ)) = (F ξ - (Θ ξ)^2)/(2*Θ ξ)
    rw [hFe ξ,hg.2.2.2.1 ξ]
  · intro θ n
    exact manuscriptAmbient_ray_from_series ⟨radius,hp_ball⟩ (θ : E) (h θ) n

end TuranConvex
