module
public import TuranConvex.Interface
public import TuranConvex.PolarCoordinates
public import TuranConvex.PlanarUpperSlope

import all TuranConvex.Interface
import all TuranConvex.PlanarUpperSlope
import TuranConvex.PlanarSlice
import TuranConvex.PolarBallMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import TuranConvex.PolarDefect

public section
open MeasureTheory
open scoped Pointwise ENNReal RealInnerProductSpace

namespace TuranConvex

private theorem weight_slope_positive (s : ℝ) : 0 < planarStarSlopeSupport s := by
  unfold planarStarSlopeSupport
  split_ifs <;> nlinarith [sq_nonneg (s-1),sq_nonneg (s-2)]

private theorem enreal_slope_div (x s : ℝ) :
    ENNReal.ofReal (x/(planarStarSlopeSupport s)^2) =
      ENNReal.ofReal x * ENNReal.ofReal (((planarStarSlopeSupport s)^2)⁻¹) := by
  rw [div_eq_mul_inv,mul_comm x,ENNReal.ofReal_mul (by positivity),mul_comm]

private theorem norm_slope_div (x s : ℝ) :
    ENNReal.ofReal ‖x/(planarStarSlopeSupport s)^2‖ =
      ENNReal.ofReal ‖x‖ * ENNReal.ofReal (((planarStarSlopeSupport s)^2)⁻¹) := by
  have hh : 0 ≤ ((planarStarSlopeSupport s)^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  rw [div_eq_mul_inv,norm_mul,Real.norm_of_nonneg hh,ENNReal.ofReal_mul (norm_nonneg _)]

private theorem measurable_real_planar_slope :
    Measurable (fun ξ : Ambient 2 ↦ |ξ 0 / ξ 1|) := by
  have h0 : Measurable (fun ξ : Ambient 2 ↦ ξ 0) :=
    (PiLp.continuous_apply 2 _ (0:Fin 2)).measurable
  have h1 : Measurable (fun ξ : Ambient 2 ↦ ξ 1) :=
    (PiLp.continuous_apply 2 _ (1:Fin 2)).measurable
  exact continuous_abs.measurable.comp (h0.div h1)

private theorem planarSlopeSupport_measurable : Measurable planarStarSlopeSupport := by
  unfold planarStarSlopeSupport
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) ?_
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)

private theorem positive_ball_volume_planar : 0<polarUnitBallVolume 2 :=
  (probHaar_normalizations (by decide : 0<(2:ℕ))).1

/-- Real signed transport under the actual polar-ray measure, with literal
integrability on the positive slope measure. -/
theorem planarStar_polarRayWeight_abs_slope_real (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hgi : IntegrableOn (fun s : ℝ ↦ g s / (planarStarSlopeSupport s)^2)
      (Set.Ioi (0 : ℝ)) volume) :
    let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
    let q := fun θ : polarUnitSphere 2 ↦ g |(θ : Ambient 2) 0 / (θ : Ambient 2) 1|
    let b := polarUnitBallVolume 2
    Integrable q (polarRayWeight h) ∧
      (∫ θ : polarUnitSphere 2, q θ ∂polarRayWeight h) =
        (2/b) * (∫ s in Set.Ioi (0 : ℝ), g s / (planarStarSlopeSupport s)^2) := by
  let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
  let ω := polarRayWeight h
  let q := fun θ : polarUnitSphere 2 ↦ g |(θ : Ambient 2) 0/(θ : Ambient 2) 1|
  let b := polarUnitBallVolume 2
  let μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  let Q := fun s : ℝ ↦ g s/(planarStarSlopeSupport s)^2
  let c := ENNReal.ofReal (2/b)
  change Integrable q ω ∧ (∫ θ, q θ ∂ω)=(2/b)*(∫ s, Q s ∂μ)
  have hb : 0<b := positive_ball_volume_planar
  have hc : 0≤2/b := by positivity
  have hQ : Integrable Q μ := hgi
  have hqM : Measurable q := (hg.comp measurable_real_planar_slope).comp measurable_subtypeVal
  have hN := planarStar_polarRayWeight_abs_slope K hK
    (fun s ↦ ENNReal.ofReal ‖g s‖) (hg.norm.ennreal_ofReal)
  change (∫⁻ θ, ENNReal.ofReal ‖q θ‖ ∂ω) =
    c * ∫⁻ s, ENNReal.ofReal ‖g s‖ * ENNReal.ofReal (((planarStarSlopeSupport s)^2)⁻¹) ∂μ at hN
  simp_rw [←norm_slope_div] at hN
  have hq : Integrable q ω := by
    refine ⟨hqM.aestronglyMeasurable,(hasFiniteIntegral_iff_norm q).2 ?_⟩
    rw [hN]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hasFiniteIntegral_iff_norm Q).1 hQ.hasFiniteIntegral)
  refine ⟨hq,?_⟩
  have hPos := planarStar_polarRayWeight_abs_slope K hK
    (fun s ↦ ENNReal.ofReal (g s)) hg.ennreal_ofReal
  change (∫⁻ θ, ENNReal.ofReal (q θ) ∂ω) =
    c * ∫⁻ s, ENNReal.ofReal (g s) * ENNReal.ofReal (((planarStarSlopeSupport s)^2)⁻¹) ∂μ at hPos
  simp_rw [←enreal_slope_div] at hPos
  have hNeg := planarStar_polarRayWeight_abs_slope K hK
    (fun s ↦ ENNReal.ofReal (-g s)) hg.neg.ennreal_ofReal
  change (∫⁻ θ, ENNReal.ofReal (-q θ) ∂ω) =
    c * ∫⁻ s, ENNReal.ofReal (-g s) * ENNReal.ofReal (((planarStarSlopeSupport s)^2)⁻¹) ∂μ at hNeg
  simp_rw [←enreal_slope_div,neg_div] at hNeg
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hq,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hQ,hPos,hNeg,
    ENNReal.toReal_mul,ENNReal.toReal_mul]
  change (ENNReal.ofReal (2/b)).toReal*_-(ENNReal.ofReal (2/b)).toReal*_ = _
  rw [ENNReal.toReal_ofReal hc]
  ring

theorem planarStar_polar_area_eq_slope_mass (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) :
    IntegrableOn (fun s : ℝ ↦ ((planarStarSlopeSupport s)^2)⁻¹)
      (Set.Ioi (0:ℝ)) volume ∧
    (volume : Measure (Ambient 2)).real (euclideanPolarBody K) =
      2 * planarUpperMoment 2 0 := by
  let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
  let ω := polarRayWeight h
  let μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  let b := polarUnitBallVolume 2
  let V := (volume : Measure (Ambient 2)).real (euclideanPolarBody K)
  let W := fun s : ℝ ↦ ((planarStarSlopeSupport s)^2)⁻¹
  let c := ENNReal.ofReal (2/b)
  change Integrable W μ ∧ V=2*planarUpperMoment 2 0
  have hb : 0<b := positive_ball_volume_planar
  have hc : c≠0 := (ENNReal.ofReal_pos.mpr (by positivity : (0:ℝ)<2/b)).ne'
  have hVol := integral_polarRayWeight_one_eq_polarVolume_div (by decide : 0<(2:ℕ)) K
  change _ ∧ Integrable (fun _ : polarUnitSphere 2 ↦ (1:ℝ)) ω ∧
    (∫ _θ : polarUnitSphere 2, (1:ℝ) ∂ω)=V/b at hVol
  obtain ⟨_,hOne,hV⟩ := hVol
  have hΩ : ω Set.univ≠∞ := by
    have hh := (hasFiniteIntegral_iff_norm _).1 hOne.hasFiniteIntegral
    rw [norm_one,ENNReal.ofReal_one,lintegral_one] at hh
    exact hh.ne
  have H := planarStar_polarRayWeight_abs_slope K hK (fun _ ↦ (1:ℝ≥0∞)) measurable_const
  change (∫⁻ _θ : polarUnitSphere 2, (1:ℝ≥0∞) ∂ω) =
    c * (∫⁻ s, (1:ℝ≥0∞) * ENNReal.ofReal (W s) ∂μ) at H
  simp only [lintegral_one,one_mul] at H
  have hWpos (s : ℝ) : 0≤W s := by unfold W; positivity
  have hWM : Measurable W := (planarSlopeSupport_measurable.pow_const 2).inv
  have hWI : Integrable W μ := by
    refine ⟨hWM.aestronglyMeasurable,(hasFiniteIntegral_iff_norm W).2 ?_⟩
    simp_rw [Real.norm_of_nonneg (hWpos _)]
    apply lt_top_iff_ne_top.2
    intro he
    rw [he,ENNReal.mul_top hc] at H
    exact hΩ H
  have hgi : IntegrableOn (fun s : ℝ ↦ (1:ℝ)/(planarStarSlopeSupport s)^2)
      (Set.Ioi 0) volume := by
    change Integrable (fun s : ℝ ↦ (1:ℝ)/(planarStarSlopeSupport s)^2) μ
    simpa only [W,one_div] using hWI
  have hReal := (planarStar_polarRayWeight_abs_slope_real K hK (fun _ ↦ (1:ℝ))
    measurable_const hgi).2
  change (∫ _θ : polarUnitSphere 2, (1:ℝ) ∂ω) =
    (2/b)*(∫ s, (1:ℝ)/(planarStarSlopeSupport s)^2 ∂μ) at hReal
  have hI : (∫ s, (1:ℝ)/(planarStarSlopeSupport s)^2 ∂μ)=planarUpperMoment 2 0 := by
    simp [planarUpperMoment,μ]
  rw [hI, hV] at hReal
  refine ⟨hWI,?_⟩
  have M := congrArg (fun x : ℝ ↦ b*x) hReal
  change b*(V/b)=b*((2/b)*planarUpperMoment 2 0) at M
  calc
    V = b*(V/b) := by field_simp
    _ = b*((2/b)*planarUpperMoment 2 0) := M
    _ = _ := by field_simp

/-- Both coordinate axes are null for the genuine planar polar-ray weight. -/
theorem planarStar_polarRayWeight_ae_nonaxis (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) :
    let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
    ∀ᵐ θ : polarUnitSphere 2 ∂polarRayWeight h,
      (θ : Ambient 2) 0 ≠ 0 ∧ (θ : Ambient 2) 1 ≠ 0 := by
  let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
  let ω := polarRayWeight h
  let q := fun θ : polarUnitSphere 2 ↦ |(θ : Ambient 2) 0/(θ : Ambient 2) 1|
  let S := {θ : polarUnitSphere 2 | q θ=0}
  let g : ℝ → ℝ≥0∞ := (Set.singleton (0:ℝ)).indicator 1
  have hQ : Measurable q := measurable_real_planar_slope.comp measurable_subtypeVal
  have hS : MeasurableSet S := measurableSet_eq_fun hQ measurable_const
  have hg : Measurable g := measurable_const.indicator (measurableSet_singleton _)
  have H := planarStar_polarRayWeight_abs_slope K hK g hg
  have HL : (fun θ ↦ g (q θ)) = S.indicator 1 := by
    funext θ
    change ({0} : Set ℝ).indicator 1 (q θ) = S.indicator 1 θ
    by_cases hθ : q θ=0
    · have hl : q θ∈({0} : Set ℝ) := Set.mem_singleton_iff.2 hθ
      have hr : θ∈S := hθ
      rw [Set.indicator_of_mem hl,Set.indicator_of_mem hr]
      rfl
    · have hl : q θ∉({0} : Set ℝ) := fun hh ↦ hθ (Set.mem_singleton_iff.1 hh)
      have hr : θ∉S := hθ
      rw [Set.indicator_of_notMem hl,Set.indicator_of_notMem hr]
  have HR : (∫⁻ s in Set.Ioi (0:ℝ),
      g s*ENNReal.ofReal (((planarStarSlopeSupport s)^2)⁻¹) ∂volume)=0 := by
    calc
      _ = ∫⁻ _s in Set.Ioi (0:ℝ), (0:ℝ≥0∞) ∂volume := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro s hs
        have hr : 0<s := hs
        have hn : s ∉ Set.singleton (0 : ℝ) := fun hs0 ↦ hr.ne' (Set.mem_singleton_iff.1 hs0)
        have hz : g s=0 := Set.indicator_of_notMem hn _
        change g s * _ = 0
        rw [hz,zero_mul]
      _ = _ := lintegral_zero
  change (∫⁻ θ, g (q θ) ∂ω) = _ at H
  rw [HL,lintegral_indicator_one hS,HR,mul_zero] at H
  have hne : ∀ᵐ θ ∂ω, q θ≠0 := by
    rw [ae_iff]
    simpa only [S,not_ne_iff] using H
  filter_upwards [hne] with θ hθ
  change |(θ : Ambient 2) 0/(θ : Ambient 2) 1|≠0 at hθ
  simpa [abs_eq_zero,div_eq_zero_iff] using hθ

private theorem support_has_max {d : ℕ} (K : SymmetricBody d) (v : Ambient d) :
    IsGreatest ((fun x : Ambient d ↦ inner ℝ x v) '' (K.val : Set (Ambient d)))
      (convexBodySupport K v) := by
  let B := (fun x : Ambient d ↦ inner ℝ x v) '' (K.val : Set (Ambient d))
  have hB : IsCompact B := K.val.isCompact.image (continuous_id.inner continuous_const)
  exact ⟨hB.sSup_mem (K.val.nonempty.image _), fun _ hz ↦ le_csSup hB.bddAbove hz⟩

private theorem support_smul_nonnegative {d : ℕ} (K : SymmetricBody d)
    {t : ℝ} (ht : 0≤t) (v : Ambient d) :
    convexBodySupport K (t • v)=t*convexBodySupport K v := by
  have H := support_has_max K v
  have Hs : IsGreatest ((fun x : Ambient d ↦ inner ℝ x (t • v)) '' (K.val : Set (Ambient d)))
      (t*convexBodySupport K v) := by
    obtain ⟨p,hp,hp'⟩ := H.1
    refine ⟨⟨p,hp,?_⟩,?_⟩
    · change inner ℝ p (t • v)=_
      change inner ℝ p v=_ at hp'
      rw [real_inner_smul_right,hp']
    · rintro _ ⟨q,hq,rfl⟩
      change inner ℝ q (t • v)≤_
      rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (H.2 ⟨q,hq,rfl⟩) ht
  exact Hs.csSup_eq

private theorem coordinates_reconstruct (p : Ambient 2) : planarPoint (p 0) (p 1)=p := by
  ext i
  fin_cases i <;> rfl

private theorem coordinate_dot (x y a b : ℝ) :
    inner ℝ (planarPoint x y) (planarPoint a b)=x*a+y*b := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,planarPoint]
  ring

private theorem support_star_reflect_x (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2))=planarStarBody) (x y : ℝ) :
    convexBodySupport K (planarPoint (-x) y)=convexBodySupport K (planarPoint x y) := by
  have one_way (a : ℝ) : convexBodySupport K (planarPoint (-a) y)≤convexBodySupport K (planarPoint a y) := by
    obtain ⟨p,hp,hp'⟩ := (support_has_max K (planarPoint (-a) y)).1
    let r := p 0
    let s := p 1
    have he : planarPoint r s=p := coordinates_reconstruct p
    have hf : planarPoint (-r) s∈(K.val : Set (Ambient 2)) := by
      rw [hK,←he,planarStar_mem_coords] at hp
      rw [hK,planarStar_mem_coords]
      exact ⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,by simpa [planarHeight] using hp.2⟩
    have H := (support_has_max K (planarPoint a y)).2 ⟨_,hf,rfl⟩
    change inner ℝ (planarPoint (-r) s) (planarPoint a y)≤_ at H
    change inner ℝ p (planarPoint (-a) y)=_ at hp'
    rw [←he,coordinate_dot] at hp'
    rw [coordinate_dot] at H
    rw [←hp']
    simpa [neg_mul,mul_neg] using H
  exact le_antisymm (one_way x) (by simpa only [neg_neg] using one_way (-x))

private theorem support_star_reflect_y (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2))=planarStarBody) (x y : ℝ) :
    convexBodySupport K (planarPoint x (-y))=convexBodySupport K (planarPoint x y) := by
  have one_way (a : ℝ) : convexBodySupport K (planarPoint x (-a))≤convexBodySupport K (planarPoint x a) := by
    obtain ⟨p,hp,hp'⟩ := (support_has_max K (planarPoint x (-a))).1
    let r := p 0
    let s := p 1
    have he : planarPoint r s=p := coordinates_reconstruct p
    have hf : planarPoint r (-s)∈(K.val : Set (Ambient 2)) := by
      rw [hK,←he,planarStar_mem_coords] at hp
      rw [hK,planarStar_mem_coords]
      exact ⟨hp.1,⟨by linarith [hp.2.2],by linarith [hp.2.1]⟩⟩
    have H := (support_has_max K (planarPoint x a)).2 ⟨_,hf,rfl⟩
    change inner ℝ (planarPoint r (-s)) (planarPoint x a)≤_ at H
    change inner ℝ p (planarPoint x (-a))=_ at hp'
    rw [←he,coordinate_dot] at hp'
    rw [coordinate_dot] at H
    rw [←hp']
    simpa [neg_mul,mul_neg] using H
  exact le_antisymm (one_way y) (by simpa only [neg_neg] using one_way (-y))

private theorem actual_abs_support (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2))=planarStarBody) (x y : ℝ) :
    convexBodySupport K (planarPoint x y)=convexBodySupport K (planarPoint |x| |y|) := by
  have hx : convexBodySupport K (planarPoint |x| y)=convexBodySupport K (planarPoint x y) := by
    by_cases h : 0≤x
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),support_star_reflect_x K hK]
  have hy : convexBodySupport K (planarPoint |x| |y|)=convexBodySupport K (planarPoint |x| y) := by
    by_cases h : 0≤y
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),support_star_reflect_y K hK]
  exact hx.symm.trans hy.symm

/-- The actual support in arbitrary coordinates, away from the horizontal
axis. Signed coordinates reduce to the positive slope by the body symmetries. -/
theorem planarStar_support_abs_slope (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody)
    (x y : ℝ) (hy : y ≠ 0) :
    convexBodySupport K (planarPoint x y) =
      |y| * planarStarSlopeSupport |x/y| := by
  have hpos : 0 < |y| := abs_pos.mpr hy
  have hpoint : planarPoint |x| |y| = |y| • planarPoint |x/y| 1 := by
    ext i
    fin_cases i
    · change |x| = |y| * |x/y|
      rw [abs_div]
      field_simp
    · change |y| = |y| * 1
      rw [mul_one]
  rw [actual_abs_support K hK, hpoint, support_smul_nonnegative K hpos.le,
    planarStar_support_on_nonnegative_slope K hK (abs_nonneg _)]

private theorem phi_two_value (u : ℝ) : polarPenalty 2 u =
    if -(1/3:ℝ) ≤ u then 3*u^2 else -2*u-1/3 := by
  have H := polarPenalty_eq_piecewise 2 (by decide) u
  norm_num [polarPenaltyCoefficient] at H ⊢
  exact H

private noncomputable def planarReflectX : Ambient 2 ≃ₗᵢ[ℝ] Ambient 2 :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 2 ↦ if i=0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private theorem planarReflectX_coords (p : Ambient 2) :
    planarReflectX p = planarPoint (-(p 0)) (p 1) := by
  ext i
  fin_cases i <;> simp [planarReflectX, LinearIsometryEquiv.piLpCongrRight_apply,planarPoint]

private noncomputable def planarReflectXSphere : polarUnitSphere 2 ≃ₜ polarUnitSphere 2 :=
  planarReflectX.toHomeomorph.subtype fun x ↦ by simp

private theorem planarReflectX_measureSphere :
    MeasurePreserving planarReflectXSphere (unitSphereHaarProb 2) (unitSphereHaarProb 2) := by
  let μ : Measure (Ambient 2) := volume
  let Q := planarReflectX
  let q := planarReflectXSphere
  have hq (θ : polarUnitSphere 2) : (q θ : Ambient 2)=Q θ := rfl
  have hqinv (θ : polarUnitSphere 2) : (q.symm θ : Ambient 2)=Q.symm θ := by
    apply Q.injective
    rw [←hq,q.apply_symm_apply,Q.apply_symm_apply]
  have hcone (A : Set (polarUnitSphere 2)) :
      Q ⁻¹' (Set.Ioo (0:ℝ) 1 • (Subtype.val '' A)) =
        Set.Ioo (0:ℝ) 1 • (Subtype.val '' (q ⁻¹' A)) := by
    ext x
    simp only [Set.mem_preimage]
    constructor
    · rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,hx⟩
      refine ⟨r,hr, (q.symm θ : Ambient 2),⟨q.symm θ,?_,rfl⟩,?_⟩
      · change q (q.symm θ)∈A
        simpa using hθ
      · change r • (θ : Ambient 2)=Q x at hx
        change r • (q.symm θ : Ambient 2)=x
        rw [hqinv,←Q.symm.map_smul,hx,Q.symm_apply_apply]
    · rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,hx⟩
      refine ⟨r,hr,(q θ : Ambient 2),⟨q θ,hθ,rfl⟩,?_⟩
      change r • (θ : Ambient 2)=x at hx
      change r • (q θ : Ambient 2)=Q x
      rw [hq,←Q.map_smul,hx]
  have hp : MeasurePreserving q μ.toSphere μ.toSphere := by
    refine ⟨q.continuous.measurable,Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply q.continuous.measurable hA,
      μ.toSphere_apply' (q.continuous.measurable hA), μ.toSphere_apply' hA,
      ←hcone A, Q.measurePreserving.measure_preimage_emb Q.toHomeomorph.measurableEmbedding]
  have hFormula : unitSphereHaarProb 2 =
      (μ.toSphere Set.univ)⁻¹ • μ.toSphere := rfl
  change MeasurePreserving q (unitSphereHaarProb 2) (unitSphereHaarProb 2)
  exact ⟨hp.measurable,by rw [hFormula,Measure.map_smul _ hp.measurable.aemeasurable,hp.map_eq]⟩

private theorem planarReflectX_support (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2))=planarStarBody) (θ : polarUnitSphere 2) :
    convexBodySupport K (planarReflectXSphere θ : Ambient 2)=convexBodySupport K (θ : Ambient 2) := by
  change convexBodySupport K (planarReflectX (θ : Ambient 2))=_
  rw [planarReflectX_coords,support_star_reflect_x K hK,coordinates_reconstruct]

private theorem planarReflectX_measureRay (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2))=planarStarBody) :
    let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
    MeasurePreserving planarReflectXSphere (polarRayWeight h) (polarRayWeight h) := by
  let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
  let q := planarReflectXSphere
  let σ := unitSphereHaarProb 2
  let W := fun θ : polarUnitSphere 2 ↦ ENNReal.ofReal (((h θ)^2)⁻¹)
  have hW : Measurable W :=
    ((((convexBodySupport_continuous_pos K).1.measurable.comp measurable_subtypeVal).pow_const 2).inv).ennreal_ofReal
  have hWq (θ : polarUnitSphere 2) : W (q θ)=W θ := by
    dsimp only [W,h,q]
    rw [planarReflectX_support K hK]
  have hq : Measurable q := q.continuous.measurable
  change MeasurePreserving q (σ.withDensity W) (σ.withDensity W)
  refine ⟨hq,Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hq hA,withDensity_apply _ (hq hA),withDensity_apply _ hA,
    ←lintegral_indicator (hq hA),←lintegral_indicator hA]
  have he : (q ⁻¹' A).indicator W = fun θ ↦ A.indicator W (q θ) := by
    funext θ
    by_cases hh : q θ∈A
    · rw [Set.indicator_of_mem (show θ∈q ⁻¹' A from hh),Set.indicator_of_mem hh,hWq]
    · rw [Set.indicator_of_notMem (show θ∉q ⁻¹' A from hh),Set.indicator_of_notMem hh]
  rw [he]
  exact planarReflectX_measureSphere.lintegral_comp (hW.indicator hA)

/-- Literal supporting tangent at a point in the quadratic branch of Φ₂. -/
theorem planarPolarPenalty_quadratic_tangent (u v : ℝ) (hu : -(1/3 : ℝ) ≤ u) :
    3*u^2 + 6*u*(v-u) ≤ polarPenalty 2 v := by
  rw [phi_two_value v]
  split_ifs with hv
  · nlinarith only [sq_nonneg (v-u)]
  · have H : 0≤(u+(1/3:ℝ))*(-v-1/3) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [H,sq_nonneg (u+(1/3:ℝ))]

/-- The signed off-diagonal tangent term vanishes under the genuine polar
ray weight of the reflection-symmetric planar body. -/
theorem planarStar_polarRayWeight_cross_moment_zero (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) (x0 x1 : ℝ) :
    let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
    let u := fun θ : polarUnitSphere 2 ↦
      (x0*((θ : Ambient 2) 1)^2+x1*((θ : Ambient 2) 0)^2)/(h θ)^2-1
    (∫ θ : polarUnitSphere 2,
      u θ * (((θ : Ambient 2) 0 * (θ : Ambient 2) 1)/(h θ)^2) ∂polarRayWeight h) = 0 := by
  let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
  let q := planarReflectXSphere
  let f := fun θ : polarUnitSphere 2 ↦
    ((x0*((θ : Ambient 2) 1)^2+x1*((θ : Ambient 2) 0)^2)/(h θ)^2-1) *
      (((θ : Ambient 2) 0*(θ : Ambient 2) 1)/(h θ)^2)
  change (∫ θ, f θ ∂polarRayWeight h)=0
  have hfOdd : (fun θ ↦ f (q θ)) = fun θ ↦ -f θ := by
    funext θ
    have hq : (q θ : Ambient 2) = planarPoint (-((θ : Ambient 2) 0)) ((θ : Ambient 2) 1) :=
      planarReflectX_coords _
    have h0 := congrArg (fun x : Ambient 2 ↦ x 0) hq
    have h1 := congrArg (fun x : Ambient 2 ↦ x 1) hq
    change (q θ : Ambient 2) 0 = -((θ : Ambient 2) 0) at h0
    change (q θ : Ambient 2) 1 = (θ : Ambient 2) 1 at h1
    have hh : h (q θ)=h θ := planarReflectX_support K hK θ
    dsimp only [f]
    rw [h0,h1,hh,neg_sq,neg_mul,neg_div,mul_neg]
  have HI := (planarReflectX_measureRay K hK).integral_comp q.measurableEmbedding f
  change (∫ θ, f (q θ) ∂polarRayWeight h) = (∫ θ, f θ ∂polarRayWeight h) at HI
  rw [hfOdd,integral_neg] at HI
  linarith only [HI]
private theorem planar_slope_terms_actual (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2))=planarStarBody) (θ : polarUnitSphere 2)
    (hy : (θ : Ambient 2) 1≠0) :
    let h := convexBodySupport K (θ : Ambient 2)
    let s := |(θ : Ambient 2) 0/(θ : Ambient 2) 1|
    ((θ : Ambient 2) 1)^2/h^2=(1:ℝ)/(planarStarSlopeSupport s)^2 ∧
      ((θ : Ambient 2) 0)^2/h^2=s^2/(planarStarSlopeSupport s)^2 := by
  let x := (θ : Ambient 2) 0
  let y := (θ : Ambient 2) 1
  let s := |x/y|
  let H := planarStarSlopeSupport s
  have h := planarStar_support_abs_slope K hK x y hy
  change convexBodySupport K (planarPoint ((θ : Ambient 2) 0) ((θ : Ambient 2) 1)) = |y| * H at h
  rw [coordinates_reconstruct] at h
  change y^2/(convexBodySupport K (θ : Ambient 2))^2=1/H^2 ∧
    x^2/(convexBodySupport K (θ : Ambient 2))^2=s^2/H^2
  have hH : H≠0 := (weight_slope_positive _).ne'
  have hy' : y≠0 := hy
  rw [h,mul_pow,sq_abs]
  constructor
  · field_simp
  · dsimp only [s]
    rw [sq_abs,div_pow]
    field_simp

private theorem integrable_continuous_sphere_planar {μ : Measure (polarUnitSphere 2)}
    [IsFiniteMeasure μ] {f : polarUnitSphere 2 → ℝ} (h : Continuous f) :
    Integrable f μ := by
  simpa only [IntegrableOn,Measure.restrict_univ] using
    ContinuousOn.integrableOn_compact' (μ:=μ) isCompact_univ MeasurableSet.univ h.continuousOn

private theorem continuous_phi_planar : Continuous (polarPenalty 2) := by
  have he (s : ℝ) : polarPenalty 2 s =
      polarPenaltyCost 2 s (max 0 (-s-(2:ℝ)/(2*polarPenaltyCoefficient 2))) := by
    unfold polarPenalty
    exact (polarPenalty_isLeast 2 (by decide) s).csInf_eq
  change Continuous (fun s ↦ polarPenalty 2 s)
  simp_rw [he]
  unfold polarPenaltyCost
  fun_prop

private theorem slope_trial_integral_values (x0 x1 : ℝ)
    (hG : IntegrableOn (fun s : ℝ ↦ ((planarStarSlopeSupport s)^2)⁻¹) (Set.Ioi (0:ℝ)) volume)
    (hv0 : IntegrableOn (fun s : ℝ ↦ ((planarStarSlopeSupport s)^4)⁻¹) (Set.Ioi (0:ℝ)) volume)
    (hv1 : IntegrableOn (fun s : ℝ ↦ s^2/(planarStarSlopeSupport s)^4) (Set.Ioi (0:ℝ)) volume)
    (hM00 : IntegrableOn (fun s : ℝ ↦ ((planarStarSlopeSupport s)^6)⁻¹) (Set.Ioi (0:ℝ)) volume)
    (hM01 : IntegrableOn (fun s : ℝ ↦ s^2/(planarStarSlopeSupport s)^6) (Set.Ioi (0:ℝ)) volume)
    (hM11 : IntegrableOn (fun s : ℝ ↦ s^4/(planarStarSlopeSupport s)^6) (Set.Ioi (0:ℝ)) volume)
    (hN0 : planarUpperMoment 6 0*x0+planarUpperMoment 6 2*x1=planarUpperMoment 4 0)
    (hN1 : planarUpperMoment 6 2*x0+planarUpperMoment 6 4*x1=planarUpperMoment 4 2) :
    let u := fun s : ℝ ↦ (x0+x1*s^2)/(planarStarSlopeSupport s)^2-1
    let μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
    let f0 := fun s : ℝ ↦ (u s/(planarStarSlopeSupport s)^2)/(planarStarSlopeSupport s)^2
    let f1 := fun s : ℝ ↦ (u s*(s^2/(planarStarSlopeSupport s)^2))/(planarStarSlopeSupport s)^2
    let f2 := fun s : ℝ ↦ (u s)^2/(planarStarSlopeSupport s)^2
    Integrable f0 μ ∧ (∫ s, f0 s ∂μ)=0 ∧
    Integrable f1 μ ∧ (∫ s, f1 s ∂μ)=0 ∧
    Integrable f2 μ ∧ (∫ s, f2 s ∂μ)=planarUpperMoment 2 0-
      (planarUpperMoment 4 0*x0+planarUpperMoment 4 2*x1) := by
  let H := planarStarSlopeSupport
  let u := fun s : ℝ ↦ (x0+x1*s^2)/(H s)^2-1
  let μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  let f0 := fun s : ℝ ↦ (u s/(H s)^2)/(H s)^2
  let f1 := fun s : ℝ ↦ (u s*(s^2/(H s)^2))/(H s)^2
  let f2 := fun s : ℝ ↦ (u s)^2/(H s)^2
  let P20 := fun s : ℝ ↦ ((H s)^2)⁻¹
  let P40 := fun s : ℝ ↦ ((H s)^4)⁻¹
  let P42 := fun s : ℝ ↦ s^2/(H s)^4
  let P60 := fun s : ℝ ↦ ((H s)^6)⁻¹
  let P62 := fun s : ℝ ↦ s^2/(H s)^6
  let P64 := fun s : ℝ ↦ s^4/(H s)^6
  change Integrable f0 μ ∧ (∫ s, f0 s ∂μ)=0 ∧
    Integrable f1 μ ∧ (∫ s, f1 s ∂μ)=0 ∧
    Integrable f2 μ ∧ (∫ s, f2 s ∂μ)=planarUpperMoment 2 0-
      (planarUpperMoment 4 0*x0+planarUpperMoment 4 2*x1)
  have I20 : Integrable P20 μ := hG
  have I40 : Integrable P40 μ := hv0
  have I42 : Integrable P42 μ := hv1
  have I60 : Integrable P60 μ := hM00
  have I62 : Integrable P62 μ := hM01
  have I64 : Integrable P64 μ := hM11
  have i20 : (∫ s, P20 s ∂μ)=planarUpperMoment 2 0 := by simp [P20,planarUpperMoment,H,μ,one_div]
  have i40 : (∫ s, P40 s ∂μ)=planarUpperMoment 4 0 := by simp [P40,planarUpperMoment,H,μ,one_div]
  have i42 : (∫ s, P42 s ∂μ)=planarUpperMoment 4 2 := rfl
  have i60 : (∫ s, P60 s ∂μ)=planarUpperMoment 6 0 := by simp [P60,planarUpperMoment,H,μ,one_div]
  have i62 : (∫ s, P62 s ∂μ)=planarUpperMoment 6 2 := rfl
  have i64 : (∫ s, P64 s ∂μ)=planarUpperMoment 6 4 := rfl
  let A0 := fun s ↦ x0*P60 s
  let A1 := fun s ↦ x1*P62 s
  let B0 := fun s ↦ x0*P62 s
  let B1 := fun s ↦ x1*P64 s
  let T0 := fun s ↦ x0^2*P60 s
  let T01 := fun s ↦ (2*x0*x1)*P62 s
  let T1 := fun s ↦ x1^2*P64 s
  let V0 := fun s ↦ (2*x0)*P40 s
  let V1 := fun s ↦ (2*x1)*P42 s
  have e0 : f0 = fun s ↦ A0 s+A1 s-P40 s := by
    funext s
    have hH : H s≠0 := (weight_slope_positive _).ne'
    dsimp only [f0,u,A0,A1,P60,P62,P40]
    field_simp
  have e1 : f1 = fun s ↦ B0 s+B1 s-P42 s := by
    funext s
    have hH : H s≠0 := (weight_slope_positive _).ne'
    dsimp only [f1,u,B0,B1,P62,P64,P42]
    field_simp
  have e2 : f2 = fun s ↦ T0 s+T01 s+T1 s-V0 s-V1 s+P20 s := by
    funext s
    have hH : H s≠0 := (weight_slope_positive _).ne'
    dsimp only [f2,u,T0,T01,T1,V0,V1,P60,P62,P64,P40,P42,P20]
    field_simp
    ring
  have IA0 : Integrable A0 μ := I60.const_mul _
  have IA1 : Integrable A1 μ := I62.const_mul _
  have IB0 : Integrable B0 μ := I62.const_mul _
  have IB1 : Integrable B1 μ := I64.const_mul _
  have IT0 : Integrable T0 μ := I60.const_mul _
  have IT01 : Integrable T01 μ := I62.const_mul _
  have IT1 : Integrable T1 μ := I64.const_mul _
  have IV0 : Integrable V0 μ := I40.const_mul _
  have IV1 : Integrable V1 μ := I42.const_mul _
  refine ⟨e0.symm ▸ (IA0.add IA1).sub I40,?_,
    e1.symm ▸ (IB0.add IB1).sub I42,?_,
    e2.symm ▸ (((((IT0.add IT01).add IT1).sub IV0).sub IV1).add I20),?_⟩
  · rw [e0]
    change (∫ s, ((A0+A1)-P40) s ∂μ) = 0
    rw [integral_sub' (IA0.add IA1) I40,integral_add' IA0 IA1]
    simp only [A0,A1,integral_const_mul,i60,i62,i40]
    nlinarith only [hN0]
  · rw [e1]
    change (∫ s, ((B0+B1)-P42) s ∂μ) = 0
    rw [integral_sub' (IB0.add IB1) I42,integral_add' IB0 IB1]
    simp only [B0,B1,integral_const_mul,i62,i64,i42]
    nlinarith only [hN1]
  · rw [e2]
    change (∫ s, ((((T0+T01)+T1)-V0)-V1+P20) s ∂μ) = _
    rw [integral_add' ((((IT0.add IT01).add IT1).sub IV0).sub IV1) I20,
      integral_sub' (((IT0.add IT01).add IT1).sub IV0) IV1,
      integral_sub' ((IT0.add IT01).add IT1) IV0,integral_add' (IT0.add IT01) IT1,
      integral_add' IT0 IT01]
    simp only [T0,T01,T1,V0,V1,integral_const_mul,i60,i62,i64,i40,i42,i20]
    nlinarith only [congrArg (fun r : ℝ ↦ x0*r) hN0,congrArg (fun r : ℝ ↦ x1*r) hN1]


/-- Exact defect fit under the source's true moment normal equations and
pointwise quadratic-branch condition. The arithmetic stage discharges the
moment and branch conditions for the exact Cramer solution. -/
theorem planarStar_polarDelta_eq_actual_quadratic_fit (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) (x0 x1 : ℝ)
    (hG : IntegrableOn (fun s : ℝ ↦ ((planarStarSlopeSupport s)^2)⁻¹) (Set.Ioi (0:ℝ)) volume)
    (hv0 : IntegrableOn (fun s : ℝ ↦ ((planarStarSlopeSupport s)^4)⁻¹) (Set.Ioi (0:ℝ)) volume)
    (hv1 : IntegrableOn (fun s : ℝ ↦ s^2/(planarStarSlopeSupport s)^4) (Set.Ioi (0:ℝ)) volume)
    (hM00 : IntegrableOn (fun s : ℝ ↦ ((planarStarSlopeSupport s)^6)⁻¹) (Set.Ioi (0:ℝ)) volume)
    (hM01 : IntegrableOn (fun s : ℝ ↦ s^2/(planarStarSlopeSupport s)^6) (Set.Ioi (0:ℝ)) volume)
    (hM11 : IntegrableOn (fun s : ℝ ↦ s^4/(planarStarSlopeSupport s)^6) (Set.Ioi (0:ℝ)) volume)
    (hN0 : planarUpperMoment 6 0*x0+planarUpperMoment 6 2*x1=planarUpperMoment 4 0)
    (hN1 : planarUpperMoment 6 2*x0+planarUpperMoment 6 4*x1=planarUpperMoment 4 2)
    (hbranch : ∀ s : ℝ, 0≤s →
      (2/3 : ℝ) ≤ (x0+x1*s^2)/(planarStarSlopeSupport s)^2) :
    polarDelta K = 3*(1-(planarUpperMoment 4 0*x0+planarUpperMoment 4 2*x1)/
      planarUpperMoment 2 0) := by
  let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
  let ω := polarRayWeight h
  let b := polarUnitBallVolume 2
  let mass := ω.real Set.univ
  let G := planarUpperMoment 2 0
  let v := planarUpperMoment 4 0*x0+planarUpperMoment 4 2*x1
  let C := 3*(1-v/G)
  let H := planarStarSlopeSupport
  let μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  let S := fun θ : polarUnitSphere 2 ↦ |(θ : Ambient 2) 0/(θ : Ambient 2) 1|
  let q0 := fun θ : polarUnitSphere 2 ↦ (θ : Ambient 2) 1
  let q1 := fun θ : polarUnitSphere 2 ↦ (θ : Ambient 2) 0
  let D0 := fun θ : polarUnitSphere 2 ↦ (q0 θ)^2/(h θ)^2
  let D1 := fun θ : polarUnitSphere 2 ↦ (q1 θ)^2/(h θ)^2
  let D01 := fun θ : polarUnitSphere 2 ↦ (q1 θ*q0 θ)/(h θ)^2
  let U := fun θ : polarUnitSphere 2 ↦
    (x0*(q0 θ)^2+x1*(q1 θ)^2)/(h θ)^2-1
  let L := fun s : ℝ ↦ (x0+x1*s^2)/(H s)^2-1
  let g0 := fun s : ℝ ↦ L s/(H s)^2
  let g1 := fun s : ℝ ↦ L s*(s^2/(H s)^2)
  let g2 := fun s : ℝ ↦ (L s)^2
  let A0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![x1,x0]
  let X := fun (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : polarUnitSphere 2) ↦
    polarQuadratic A (θ : Ambient 2)/(h θ)^2-1
  change polarDelta K = C
  have hd : 0<(2:ℕ) := by decide
  have hb : 0<b := positive_ball_volume_planar
  have hmass : 0<mass := polarBodyRayWeight_mass_pos hd K
  have hc : 0<2/b := by positivity
  have hVol := integral_polarRayWeight_one_eq_polarVolume_div hd K
  have hV := (planarStar_polar_area_eq_slope_mass K hK).2
  change (volume : Measure (Ambient 2)).real (euclideanPolarBody K)=2*G at hV
  have hOne : Integrable (fun _ : polarUnitSphere 2 ↦ (1:ℝ)) ω := hVol.2.1
  let _ : IsFiniteMeasure ω := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hOne
  have hmassEq : mass=(2/b)*G := by
    have H1 := hVol.2.2
    change (∫ _θ : polarUnitSphere 2, (1:ℝ) ∂ω)=
      (volume : Measure (Ambient 2)).real (euclideanPolarBody K)/b at H1
    rw [integral_const,smul_eq_mul,mul_one,hV] at H1
    change mass=2*G/b at H1
    rw [H1]
    ring
  have hGp : 0<G := by
    rw [hmassEq] at hmass
    exact (mul_pos_iff_of_pos_left hc).1 hmass
  have hCB : C*mass=3*(2/b)*(G-v) := by
    rw [hmassEq]
    unfold C
    field_simp
  obtain ⟨hi0,hz0,hi1,hz1,hi2,hz2⟩ :=
    slope_trial_integral_values x0 x1 hG hv0 hv1 hM00 hM01 hM11 hN0 hN1
  have hHm : Measurable H := planarSlopeSupport_measurable
  have hLm : Measurable L := by unfold L;fun_prop
  have h0m : Measurable g0 := by unfold g0;fun_prop
  have h1m : Measurable g1 := by unfold g1;fun_prop
  have h2m : Measurable g2 := by unfold g2;fun_prop
  have hAxes := planarStar_polarRayWeight_ae_nonaxis K hK
  have hEqD (θ : polarUnitSphere 2) (hθ : q0 θ≠0) :
      D0 θ = 1/(H (S θ))^2 ∧ D1 θ=(S θ)^2/(H (S θ))^2 :=
    planar_slope_terms_actual K hK θ hθ
  have hEqU (θ : polarUnitSphere 2) (hθ : q0 θ≠0) : U θ=L (S θ) := by
    obtain ⟨e0,e1⟩ := hEqD θ hθ
    calc
      U θ = x0*D0 θ+x1*D1 θ-1 := by dsimp only [U,D0,D1];ring
      _ = L (S θ) := by rw [e0,e1];dsimp only [L];ring
  have transfer {f : polarUnitSphere 2 → ℝ} {g : ℝ → ℝ} (hg : Measurable g)
      (hi : Integrable (fun s ↦ g s/(H s)^2) μ)
      (he : ∀ᵐ θ ∂ω, f θ = g (S θ)) :
      Integrable f ω ∧ (∫ θ, f θ ∂ω)=(2/b)*(∫ s, g s/(H s)^2 ∂μ) := by
    have Ht := planarStar_polarRayWeight_abs_slope_real K hK g hg hi
    change Integrable (fun θ ↦ g (S θ)) ω ∧
      (∫ θ, g (S θ) ∂ω)=(2/b)*(∫ s, g s/(H s)^2 ∂μ) at Ht
    exact ⟨(integrable_congr he).2 Ht.1,(integral_congr_ae he).trans Ht.2⟩
  have hT0 := transfer (f := fun θ ↦ U θ*D0 θ) (g:=g0) h0m hi0 (by
    filter_upwards [hAxes] with θ hθ
    rw [hEqU θ hθ.2,(hEqD θ hθ.2).1]
    unfold g0
    ring)
  have hT1 := transfer (f := fun θ ↦ U θ*D1 θ) (g:=g1) h1m hi1 (by
    filter_upwards [hAxes] with θ hθ
    rw [hEqU θ hθ.2,(hEqD θ hθ.2).2])
  have hT2 := transfer (f := fun θ ↦ (U θ)^2) (g:=g2) h2m hi2 (by
    filter_upwards [hAxes] with θ hθ
    rw [hEqU θ hθ.2])
  have hzD0 : (∫ θ, U θ*D0 θ ∂ω)=0 := by rw [hT0.2,hz0,mul_zero]
  have hzD1 : (∫ θ, U θ*D1 θ ∂ω)=0 := by rw [hT1.2,hz1,mul_zero]
  have hU2 : (∫ θ, (U θ)^2 ∂ω)=(2/b)*(G-v) := by rw [hT2.2,hz2]
  have hD0c : Continuous q0 := (PiLp.continuous_apply 2 _ (1:Fin 2)).comp continuous_subtypeVal
  have hD1c : Continuous q1 := (PiLp.continuous_apply 2 _ (0:Fin 2)).comp continuous_subtypeVal
  have hhc : Continuous h := (convexBodySupport_continuous_pos K).1.comp continuous_subtypeVal
  have hhn (θ : polarUnitSphere 2) : (h θ)^2≠0 :=
    pow_ne_zero _ ((convexBodySupport_continuous_pos K).2 θ).ne'
  have hUc : Continuous U := ((((hD0c.pow 2).const_mul x0).add
    ((hD1c.pow 2).const_mul x1)).div (hhc.pow 2) hhn).sub continuous_const
  have hD01c : Continuous D01 := (hD1c.mul hD0c).div (hhc.pow 2) hhn
  have hD01i : Integrable (fun θ ↦ U θ*D01 θ) ω :=
    integrable_continuous_sphere_planar (hUc.mul hD01c)
  have hzD01 : (∫ θ, U θ*D01 θ ∂ω)=0 := planarStar_polarRayWeight_cross_moment_zero K hK x0 x1
  have hXc (A : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (X A) := by
    have hC (i : Fin 2) : Continuous (fun θ : polarUnitSphere 2 ↦ (θ : Ambient 2) i) :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal
    have Hc : Continuous (fun θ : polarUnitSphere 2 ↦ polarQuadratic A (θ : Ambient 2)) := by
      unfold polarQuadratic
      exact continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun j _ ↦
        ((hC i).mul continuous_const).mul (hC j)))
    exact ((Hc.div (hhc.pow 2) hhn).sub continuous_const)
  have hQint (A : Matrix (Fin 2) (Fin 2) ℝ) :
      Integrable (fun θ ↦ polarPenalty 2 (X A θ)) ω :=
    integrable_continuous_sphere_planar (continuous_phi_planar.comp (hXc A))
  have hTerm (A : Matrix (Fin 2) (Fin 2) ℝ) :
      (∫ θ, U θ*(X A θ-U θ) ∂ω)=0 := by
    have HE : (fun θ ↦ U θ*(X A θ-U θ)) = fun θ ↦
        (A 1 1-x0)*(U θ*D0 θ)+(A 0 0-x1)*(U θ*D1 θ)+(A 0 1+A 1 0)*(U θ*D01 θ) := by
      funext θ
      simp only [X,polarQuadratic,Fin.sum_univ_two,U,D0,D1,D01,q0,q1]
      ring
    let a0 := fun θ ↦ (A 1 1-x0)*(U θ*D0 θ)
    let a1 := fun θ ↦ (A 0 0-x1)*(U θ*D1 θ)
    let a2 := fun θ ↦ (A 0 1+A 1 0)*(U θ*D01 θ)
    have ha0 : Integrable a0 ω := hT0.1.const_mul _
    have ha1 : Integrable a1 ω := hT1.1.const_mul _
    have ha2 : Integrable a2 ω := hD01i.const_mul _
    rw [HE]
    change (∫ θ, ((a0+a1)+a2) θ ∂ω) = 0
    rw [integral_add' (ha0.add ha1) ha2,integral_add' ha0 ha1]
    dsimp only [a0,a1,a2]
    simp only [integral_const_mul,hzD0,hzD1,hzD01,mul_zero,add_zero]
  have hBranch : ∀ᵐ θ ∂ω, -(1/3:ℝ)≤U θ := by
    filter_upwards [hAxes] with θ hθ
    rw [hEqU θ hθ.2]
    have Hbranch := hbranch (S θ) (abs_nonneg _)
    dsimp only [L]
    linarith only [Hbranch]
  have hCostLower (A : Matrix (Fin 2) (Fin 2) ℝ) :
      C ≤ polarDefectObjective K A := by
    have hi : Integrable (fun θ ↦ U θ*(X A θ-U θ)) ω :=
      integrable_continuous_sphere_planar (hUc.mul ((hXc A).sub hUc))
    have Ht : ∀ᵐ θ ∂ω, 3*(U θ)^2+6*(U θ*(X A θ-U θ)) ≤ polarPenalty 2 (X A θ) := by
      filter_upwards [hBranch] with θ hθ
      simpa only [mul_assoc] using planarPolarPenalty_quadratic_tangent (U θ) (X A θ) hθ
    let a0 := fun θ ↦ 3*(U θ)^2
    let a1 := fun θ ↦ 6*(U θ*(X A θ-U θ))
    have ha0 : Integrable a0 ω := hT2.1.const_mul 3
    have ha1 : Integrable a1 ω := hi.const_mul 6
    have HI := integral_mono_ae (ha0.add ha1) (hQint A) Ht
    rw [integral_add' ha0 ha1] at HI
    dsimp only [a0,a1] at HI
    rw [integral_const_mul,integral_const_mul,hTerm A,mul_zero,add_zero,hU2,←mul_assoc] at HI
    change C ≤ (∫ θ, polarPenalty 2 (X A θ) ∂ω)/mass
    exact (le_div_iff₀ hmass).2 (hCB.trans_le HI)
  have hA0 : A0.IsSymm := by
    change A0.transpose=A0
    simp [A0]
  have hX0 : X A0=U := by
    funext θ
    simp [X,U,polarQuadratic,A0,Matrix.diagonal,Fin.sum_univ_two,q0,q1]
    ring
  have hA0Eq : polarDefectObjective K A0=C := by
    change (∫ θ, polarPenalty 2 (X A0 θ) ∂ω)/mass=C
    rw [hX0]
    have hφ0 : (∫ θ, polarPenalty 2 (U θ) ∂ω)=(∫ θ, 3*(U θ)^2 ∂ω) := by
      apply integral_congr_ae
      filter_upwards [hBranch] with θ hθ
      rw [phi_two_value,ite_eq_left hθ]
    rw [hφ0,integral_const_mul,hU2,←mul_assoc,←hCB,mul_div_cancel_right₀ _ hmass.ne']
  apply le_antisymm
  · exact (polarDelta_le_objective hd K hA0).trans_eq hA0Eq
  · unfold polarDelta
    refine le_csInf ⟨_,⟨A0,hA0,rfl⟩⟩ ?_
    rintro _ ⟨A,_,rfl⟩
    exact hCostLower A

end TuranConvex
