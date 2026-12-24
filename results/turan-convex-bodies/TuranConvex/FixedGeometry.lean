module
public import TuranConvex.ConcreteStar
public import TuranConvex.CorrectionClearance
import all TuranConvex.CorrectionClearance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all TuranConvex.ConcreteStar
import all TuranConvex.FiniteMinorant
import all TuranConvex.Interface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import TuranConvex.FixedGeometrySupport
public section
open MeasureTheory
open scoped Pointwise RealInnerProductSpace
namespace TuranConvex
open FixedGeometrySupport

private def centerAdmitted (v : Ambient 2) : Prop :=
  let X := |v 0|/2+1/512
  let Y := |v 1|/2+1/512
  Y+X^2+X+max 0 (X-1/4) ≤ 259969/262144 ∧
  (v = 0 ∨ 5/16 ≤ |v 0| ∨ 5/16 ≤ |v 1|)

private theorem admitted_neg {v : Ambient 2} (hv : centerAdmitted v) : centerAdmitted (-v) := by
  simpa [centerAdmitted] using hv

private theorem admitted_mixed (i j : Fin 4) (hij : i ≠ j) :
    centerAdmitted (planarStarFrequencies i + planarStarFrequencies j) ∧
    centerAdmitted (planarStarFrequencies i - planarStarFrequencies j) := by
  fin_cases i <;> fin_cases j
  all_goals first | exact False.elim (hij rfl) |
    norm_num [centerAdmitted,planarStarFrequencies,planarPoint]

private theorem admitted_doubled : centerAdmitted ((2:ℝ) • (planarStarFrequencies 0 - planarStarFrequencies 1)) := by
  norm_num [centerAdmitted,planarStarFrequencies,planarPoint]

private theorem admitted_zero : centerAdmitted (0 : Ambient 2) := by norm_num [centerAdmitted]

private theorem admitted_shift {v w : Ambient 2} (hv : centerAdmitted v) (hw : w ∈ splineWindowSquare (1/1024)) :
    v+w ∈ interior ((2:ℝ) • planarStarBody) := by
  apply star_mid_interior
  let X := |v 0|/2+1/512
  let Y := |v 1|/2+1/512
  have hV : Y+X^2+X+max 0 (X-1/4) ≤ 259969/262144 := hv.1
  have hc (i : Fin 2) : |((1/2:ℝ) • (v+w)) i| ≤ |v i|/2+1/512 := by
    have H := (show ∀ i, w i ∈ Set.Icc (-4*(1/1024)) (4*(1/1024)) from hw) i
    have W : |w i| ≤ 1/256 := (abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩)
    change |(1/2:ℝ)*(v i+w i)| ≤ _
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    linarith [abs_add_le (v i) (w i)]
  let x := ((1/2:ℝ) • (v+w)) 0
  let y := ((1/2:ℝ) • (v+w)) 1
  have hx : |x| ≤ X := hc 0
  have hy : |y| ≤ Y := hc 1
  have hsq := (sq_le_sq₀ (abs_nonneg x) ((abs_nonneg x).trans hx)).mpr hx
  have hm : max 0 (|x|-1/4) ≤ max 0 (X-1/4) := max_le_max_left 0 (sub_le_sub_right hx _)
  change |y|+x^2+|x|+max 0 (|x|-1/4) < 1
  rw [sq_abs] at hsq
  linarith

private theorem admitted_avoid {v : Ambient 2} (hv : centerAdmitted v) (hne : v ≠ 0) :
    -v ∉ splineWindowSquare (1/1024) := by
  intro h
  have H (i : Fin 2) : |v i| ≤ 1/256 := by
    have ha := (show ∀ i, (-v) i ∈ Set.Icc (-4*(1/1024)) (4*(1/1024)) from h) i
    change -4*(1/1024) ≤ -(v i) ∧ -(v i) ≤ 4*(1/1024) at ha
    exact abs_le.mpr ⟨by linarith [ha.2],by linarith [ha.1]⟩
  rcases hv.2 with hz|hx|hy
  · exact hne hz
  · linarith [H 0]
  · linarith [H 1]

/-- The specific indicator body has its exact Euclidean area. -/
theorem planarStarBody_volume_real :
    (volume planarStarBody).toReal = 29/24 := by
  let I := Set.Icc (-1/2 : ℝ) (1/2)
  let D := (fun p : ℝ × ℝ ↦ planarPoint p.1 p.2) ⁻¹' planarStarBody
  obtain ⟨K,hK⟩ := planarStarBody_symmetricBody
  have hKc : IsClosed planarStarBody := hK ▸ K.1.isClosed
  have hm : MeasurableSet D := planarPoint_measurePreserving.measurable hKc.measurableSet
  have hs (x : ℝ) : Prod.mk x ⁻¹' D = if x ∈ I then Set.Icc (-planarHeight x) (planarHeight x) else ∅ := by
    ext y
    change planarPoint x y ∈ planarStarBody ↔ _
    rw [planarStar_mem_coords]
    by_cases hx : x ∈ I <;> simp [I] at hx ⊢
  have height_nonneg {x : ℝ} (hx : x ∈ I) : 0 ≤ planarHeight x := by
    have h : |x| ≤ (1/2:ℝ) := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
    unfold planarHeight
    have q := (sq_le_sq₀ (abs_nonneg x) (by norm_num : 0 ≤ (1/2 : ℝ))).mpr h
    rw [sq_abs] at q
    rcases le_total (|x|-1/4) 0 with hh|hh
    · rw [max_eq_left hh]; linarith
    · rw [max_eq_right hh]; linarith
  have hsec (x : ℝ) : (volume (Prod.mk x ⁻¹' D)).toReal = I.indicator (fun x ↦ 2*planarHeight x) x := by
    rw [hs]
    by_cases hx : x ∈ I
    · rw [ite_eq_left hx,Set.indicator_of_mem hx,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [height_nonneg hx])]
      ring
    · simp [hx]
  have hvol : (volume planarStarBody).toReal = ∫ x in (-1/2:ℝ)..(1/2:ℝ), 2*planarHeight x := by
    rw [← planarPoint_measurePreserving.measure_preimage hKc.measurableSet.nullMeasurableSet]
    change ((volume.prod volume) D).toReal = _
    rw [Measure.prod_apply hm,← integral_toReal (measurable_measure_prodMk_left hm).aemeasurable]
    · simp_rw [hsec]
      rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by norm_num)]
    · filter_upwards with x
      rw [hs]; split <;> simp
  rw [hvol]
  let f := fun x ↦ 2*planarHeight x
  have hcontinuous : Continuous f := by unfold f planarHeight; fun_prop
  have heven (x : ℝ) : f (-x) = f x := by simp [f,planarHeight]
  have hleft : (∫ x in (-1/2:ℝ)..0, f x) = ∫ x in (0:ℝ)..(1/2:ℝ), f x := by
    have H := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := (1/2:ℝ)) f
    simpa only [heven,neg_zero,neg_div] using H.symm
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcontinuous.intervalIntegrable (-1/2:ℝ) 0) (hcontinuous.intervalIntegrable 0 (1/2:ℝ))
  have hsub := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcontinuous.intervalIntegrable 0 (1/4:ℝ)) (hcontinuous.intervalIntegrable (1/4:ℝ) (1/2:ℝ))
  have poly (a b c₀ c₁ : ℝ) : (∫ x in a..b, 2*(c₀+c₁*x-x^2)) =
      (2*c₀*b+c₁*b^2-2*b^3/3)-(2*c₀*a+c₁*a^2-2*a^3/3) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z : ℝ ↦ 2*c₀*z+c₁*z^2-2*z^3/3)
    · intro x _
      have hh := ((((hasDerivAt_id x).const_mul (2*c₀)).add (((hasDerivAt_id x).pow 2).const_mul c₁)).sub
          ((((hasDerivAt_id x).pow 3).const_mul 2).div_const 3))
      convert hh using 1
      · rfl
      · dsimp; ring
    · exact (by fun_prop : Continuous (fun x : ℝ ↦ 2*(c₀+c₁*x-x^2))).intervalIntegrable _ _
  have h₀ : (∫ x in (0:ℝ)..(1/4:ℝ), f x) = ∫ x in (0:ℝ)..(1/4:ℝ), 2*(1+(-1)*x-x^2) := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [f,planarHeight,abs_of_nonneg hx.1,max_eq_left (by linarith [hx.2] : x-1/4 ≤ 0)]; ring
  have h₁ : (∫ x in (1/4:ℝ)..(1/2:ℝ), f x) = ∫ x in (1/4:ℝ)..(1/2:ℝ), 2*(5/4+(-2)*x-x^2) := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [f,planarHeight,abs_of_nonneg (by linarith [hx.1] : 0≤x),max_eq_right (by linarith [hx.1] : 0 ≤ x-1/4)]; ring
  rw [hleft] at hadd
  rw [h₀,h₁,poly,poly] at hsub
  change (∫ x in (-1/2:ℝ)..(1/2:ℝ), f x) = _
  linarith

/-- A single genuine spectrum of Q has its asserted mean and full fixed-cube clearance. -/
theorem planarStar_fixed_minorant_clearance :
    ∃ q : Ambient 2 →₀ ℂ, q 0 = ((16/225 : ℝ) : ℂ) ∧
      PlanarCorrectionClearance (interior ((2 : ℝ) • planarStarBody)) q (1/1024) ∧
      ∀ ξ, (determinantMinorant planarStarFrequencies planarStarAmplitudes (fun _ ↦ 0) 0 1 ξ : ℂ) =
        q.sum (fun v b ↦ b * Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ))) := by
  classical
  let U : Set (Ambient 2) := {v | centerAdmitted v}
  let p := planarStarFrequencies
  let a := planarStarAmplitudes
  let η : Fin 4 → ℝ := fun _ ↦ 0
  let i₀ : Fin 4 := 0
  let i₁ : Fin 4 := 1
  let γ := min ((a i₀)^2) ((a i₁)^2)/2
  let T i ξ := determinantPhase p η i ξ
  have hzero : (0 : Ambient 2) ∈ U := admitted_zero
  have hneg {v : Ambient 2} (hv : v ∈ U) : -v ∈ U := admitted_neg hv
  have hsep := planarStarFrequencies_clearance.1
  have hmix := admitted_mixed
  have hpair (i j : Fin 4) (hij : i ≠ j) :
      Represents U 0 (fun ξ ↦ (a i * Real.cos (T i ξ)) * (a j * Real.cos (T j ξ))) := by
    let b := a i*a j/2
    have hplus : p i + p j ≠ 0 := fun h ↦ (hsep i j hij).2 (eq_neg_of_add_eq_zero_left h)
    have hminus := sub_ne_zero.mpr (hsep i j hij).1
    obtain ⟨hs,hd⟩ := hmix i j hij
    have H := represents_add (represents_cos hd (hneg hd) hminus (η i-η j) b)
      (represents_cos hs (hneg hs) hplus (η i+η j) b)
    convert H using 2
    · simp
    · rename_i ξ
      have hdv : inner ℝ (p i-p j) ξ + (η i-η j) = T i ξ - T j ξ := by
        simp [T,determinantPhase,inner_sub_left]; ring
      have hsv : inner ℝ (p i+p j) ξ + (η i+η j) = T i ξ + T j ξ := by
        simp [T,determinantPhase,inner_add_left]; ring
      rw [hdv,hsv]
      linear_combination (a i * a j/2) * Real.two_mul_cos_mul_cos (T i ξ) (T j ξ)
  have hoff := represents_sum_zero Finset.univ U
    (fun i ξ ↦ ∑ j ∈ Finset.univ.erase i, (a i * Real.cos (T i ξ))*(a j * Real.cos (T j ξ)))
    (fun i _ ↦ represents_sum_zero _ U _ (fun j hj ↦ hpair i j (Finset.ne_of_mem_erase hj).symm))
  let v := (2:ℝ) • (p i₀ - p i₁)
  have hv : v ∈ U := admitted_doubled
  have hvn : v ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr (hsep i₀ i₁ (by decide)).1)
  have hsine : Represents U (γ/2) (fun ξ ↦ γ * (Real.sin (T i₀ ξ-T i₁ ξ))^2) := by
    have H := represents_add (represents_const hzero (γ/2))
      (represents_cos hv (hneg hv) hvn (2*(η i₀-η i₁)) (-γ/2))
    convert H using 2
    · simp
    · rename_i ξ
      have hs : inner ℝ v ξ + 2*(η i₀-η i₁) = 2*(T i₀ ξ-T i₁ ξ) := by
        simp [v,inner_smul_left,inner_sub_left,T,determinantPhase]; ring
      rw [hs,Real.sin_sq_eq_half_sub]
      ring
  obtain ⟨q, hs, hq, he⟩ := represents_add hoff hsine
  refine ⟨q, ?_, ⟨?_,?_⟩, fun ξ ↦ (he ξ).symm⟩
  · rw [hq]; norm_num [γ,a,i₀,i₁,planarStarAmplitudes]
  · intro v hv w hw
    rcases hv with rfl|hv
    · exact admitted_shift admitted_zero hw
    · have hc : v ∈ U := by by_contra hh; exact (Finsupp.mem_support_iff.mp hv) (hs v hh)
      exact admitted_shift hc hw
  · intro v hv hn
    have hc : v ∈ U := by by_contra hh; exact (Finsupp.mem_support_iff.mp hv) (hs v hh)
    exact admitted_avoid hc hn

end TuranConvex
