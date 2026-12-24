module
public import TuranConvex.Interface
public import Mathlib.Analysis.Fourier.LpSpace
import all TuranConvex.Interface
import TuranConvex.SpectralPositivity
import TuranConvex.GaussianL2Subsequence
import TuranConvex.PlancherelCompatibility
import TuranConvex.GaussianOffBall
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring
public section
open MeasureTheory Filter
open scoped FourierTransform Topology
namespace TuranConvex
private theorem ball_l2_energy {d : ℕ} (u : Lp ℂ 2 (volume : Measure (Ambient d))) :
    ‖u‖^2 = ∫ x : Ambient d, ‖u x‖^2 := by
  have h := integral_re (L2.integrable_inner (𝕜:=ℂ) u u)
  have hh : (inner ℂ u u).re = ∫ x : Ambient d, ‖u x‖^2 := by
    rw [L2.inner_def]
    exact h.symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow]))
  simpa [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow] using hh

private noncomputable def standardGauss {d : ℕ} (F : Ambient d → ℂ) (τ : ℝ) (n : ℕ) (ξ : Ambient d) :
    ℂ := F (τ • ξ) * (Real.exp (-(τ^2)*((n+1:ℝ)^2)⁻¹*‖ξ‖^2) : ℂ)

private noncomputable def angularGauss {d : ℕ} (F : Ambient d → ℂ) (n : ℕ) (x ξ : Ambient d) : ℂ :=
  F ξ * Complex.exp (-((n+1:ℝ)^2:ℂ)⁻¹*(‖ξ‖^2:ℝ)+Complex.I*(inner ℝ ξ x:ℂ))

private theorem standard_angular_change_of_variables {d : ℕ} (F : Ambient d → ℂ) (n : ℕ) (x : Ambient d) :
    let τ := 2*Real.pi
    (𝓕⁻ (standardGauss F τ n) : Ambient d → ℂ) x =
      ((τ^d)⁻¹:ℝ) • (∫ ξ : Ambient d, angularGauss F n x ξ) := by
  let τ := 2*Real.pi
  have hτ : 0<τ := by dsimp [τ]; positivity
  change (𝓕⁻ (standardGauss F τ n) : Ambient d → ℂ) x = _
  rw [Real.fourierInv_eq']
  have hsm := Measure.integral_comp_smul_of_nonneg (volume : Measure (Ambient d)) (angularGauss F n x) τ (hR:=hτ.le)
  have hd : Module.finrank ℝ (Ambient d)=d := by simp [Ambient]
  rw [hd] at hsm
  rw [←hsm]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [standardGauss,angularGauss,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    abs_of_pos hτ,inner_smul_left_eq_smul]
  push_cast
  rw [mul_left_comm,←Complex.exp_add]
  congr 2
  dsimp [τ]
  push_cast
  ring

/-- A true Euclidean angular spectrum whose transverse entire extensions have
uniform exponential type one is the angular transform of a square-integrable
density supported in the closed unit ball. -/
theorem angularFourier_unitBall_of_typeOne_slices {d : ℕ} (F : Ambient d → ℂ)
    (hF : Continuous F) (h2 : MemLp F 2 volume) (C : ℝ) (hC : 0≤C)
    (hslice : ∀ θ : Ambient d, ‖θ‖=1 → ∀ y : Ambient d, inner ℝ θ y=0 →
      ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ r : ℝ, G r=F (r • θ+y)) ∧
        ∀ z : ℂ, ‖G z‖ ≤ C*(1+‖y‖+‖z‖)*Real.exp |z.im|) :
    ∃ g : Ambient d → ℂ, tsupport g ⊆ Metric.closedBall 0 1 ∧ MemLp g 2 volume ∧ Integrable g ∧
      (∀ ξ, angularFourier g ξ=F ξ) ∧
      (∫ x : Ambient d, ‖g x‖^2) = (((2*Real.pi)^d)⁻¹) * (∫ ξ : Ambient d, ‖F ξ‖^2) := by
  let τ := 2*Real.pi
  have hτ : 0<τ := by dsimp [τ];positivity
  let K := fun ξ : Ambient d ↦ F (τ • ξ)
  have hKc : Continuous K := by dsimp [K];fun_prop
  have hKsq : Integrable (fun ξ : Ambient d ↦ ‖K ξ‖^2) :=
    ((memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2).comp_smul hτ.ne'
  have hK2 := (memLp_two_iff_integrable_sq_norm hKc.aestronglyMeasurable).mpr hKsq
  let l := hK2.toLp K
  let u := (𝓕⁻ l : Lp ℂ 2 volume)
  obtain ⟨_,r,hr,ht⟩ := gaussian_inverse_L2_subsequence K hK2 (τ^2) (sq_pos_of_pos hτ)
  have huv : ∀ᵐ x ∂volume, 1<‖x‖ → u x=0 := by
    filter_upwards [ht] with x ht
    intro hx
    have hA := gaussian_angular_inverse_tendsto_zero_outside F hF C hC hslice x hx
    change Tendsto (fun n : ℕ ↦ ∫ ξ : Ambient d, angularGauss F n x ξ) atTop (𝓝 0) at hA
    have hZ := ((hA.comp hr.tendsto_atTop).const_smul ((τ^d)⁻¹:ℝ))
    have hZ' : Tendsto (fun n : ℕ ↦ (𝓕⁻ (standardGauss F τ (r n)) : Ambient d → ℂ) x) atTop (𝓝 0) := by
      have H : Tendsto (fun n : ℕ ↦ ((τ^d)⁻¹:ℝ) • (∫ ξ : Ambient d, angularGauss F (r n) x ξ)) atTop (𝓝 0) := by
        simpa only [smul_zero,Function.comp_def] using hZ
      exact H.congr (fun n ↦ (standard_angular_change_of_variables F (r n) x).symm)
    exact tendsto_nhds_unique ht hZ'
  let S := Metric.closedBall (0:Ambient d) 1
  let g := S.indicator (⇑u)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hg2 : MemLp g 2 volume := (Lp.memLp u).indicator hS.isClosed.measurableSet.nullMeasurableSet
  have hgs : tsupport g ⊆ S := closure_minimal Set.support_indicator_subset hS.isClosed
  have hgI : Integrable g := by
    let hsfinite : IsFiniteMeasure (volume.restrict S) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hS.measure_lt_top⟩
    have hI : IntegrableOn (⇑u) S volume := ((Lp.memLp u).mono_measure Measure.restrict_le_self).integrable (by norm_num)
    exact hI.integrable_indicator hS.isClosed.measurableSet
  have hga : g =ᵐ[volume] (⇑u) := by
    filter_upwards [huv] with x hx
    by_cases hxs : x∈S
    · exact Set.indicator_of_mem hxs _
    · have hn : 1<‖x‖ := by simpa [S,not_le] using hxs
      rw [show g x=0 from Set.indicator_of_notMem hxs _,hx hn]
  have hgU : hg2.toLp g = u := Lp.ext (hg2.coeFn_toLp.trans hga)
  have hfour : (𝓕 g : Ambient d → ℂ) =ᵐ[volume] K := by
    have h := (fourier_integrals_eq_L2_ae g hgI hg2).1
    rw [hgU,show (𝓕 u : Lp ℂ 2 volume) = l from
      (Lp.fourierTransformₗᵢ (Ambient d) ℂ).apply_symm_apply l] at h
    exact h.trans hK2.coeFn_toLp
  have hgc : Continuous (𝓕 g : Ambient d → ℂ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hgI
  have hIdent := Measure.eq_of_ae_eq hfour hgc hKc
  have ha (ξ : Ambient d) : angularFourier g ξ=F ξ := by
    have H := congrFun hIdent (τ⁻¹ • ξ)
    change (𝓕 g : Ambient d → ℂ) (τ⁻¹ • ξ) = F (τ • (τ⁻¹ • ξ)) at H
    rw [←angularFourier_two_pi] at H
    change angularFourier g (τ • (τ⁻¹ • ξ)) = _ at H
    simpa only [smul_smul,mul_inv_cancel₀ hτ.ne',one_smul] using H
  refine ⟨g,hgs,hg2,hgI,ha,?_⟩
  have hd : Module.finrank ℝ (Ambient d)=d := by simp [Ambient]
  symm
  calc
    _ = ∫ ξ : Ambient d, ‖K ξ‖^2 := by
      have H := Measure.integral_comp_smul_of_nonneg (volume : Measure (Ambient d))
        (fun ξ : Ambient d ↦ ‖F ξ‖^2) τ (hR:=hτ.le)
      rw [hd,smul_eq_mul] at H
      exact H.symm
    _ = ‖l‖^2 := (integral_congr_ae (by
      filter_upwards [hK2.coeFn_toLp] with ξ hξ;rw [show l ξ=K ξ from hξ])).trans (ball_l2_energy l).symm
    _ = ‖u‖^2 := congrArg (fun r : ℝ ↦ r^2) ((Lp.fourierTransformₗᵢ (Ambient d) ℂ).symm.norm_map l).symm
    _ = ∫ x : Ambient d, ‖g x‖^2 := (ball_l2_energy u).trans (integral_congr_ae (by
      filter_upwards [hga] with x hx;rw [hx]))
end TuranConvex
