module
public import TuranConvex.Interface
public import TuranConvex.PolarCoordinates

import all TuranConvex.Interface
import all TuranConvex.PolarCoordinates
import TuranConvex.PlanarSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open MeasureTheory
open scoped ENNReal Pointwise RealInnerProductSpace
namespace TuranConvex

private def slopeParabola (c a x : ℝ) : ℝ := c+a*x-x^2

private theorem slopeParabola_le_vertex (c a x : ℝ) :
    slopeParabola c a x ≤ slopeParabola c a (a/2) := by
  dsimp only [slopeParabola]
  nlinarith only [sq_nonneg (x-a/2)]

private theorem slopeParabola_le_right (c : ℝ) {a x r : ℝ} (hx : x≤r) (ha : 2*r≤a) :
    slopeParabola c a x ≤ slopeParabola c a r := by
  have h : 0 ≤ (r-x)*(a-x-r) := mul_nonneg (sub_nonneg.mpr hx) (by linarith)
  dsimp only [slopeParabola]
  nlinarith only [h]

private theorem slopeParabola_le_left (c : ℝ) {a l x : ℝ} (hx : l≤x) (ha : a≤2*l) :
    slopeParabola c a x ≤ slopeParabola c a l := by
  have h : 0 ≤ (x-l)*(x+l-a) := mul_nonneg (sub_nonneg.mpr hx) (by linarith)
  dsimp only [slopeParabola]
  nlinarith only [h]

private theorem firstSlopeArc (s : ℝ) {x : ℝ} (hx : 0≤x) (hx' : x≤1/4) :
    s*x+planarHeight x=slopeParabola 1 (s-1) x := by
  unfold planarHeight slopeParabola
  rw [abs_of_nonneg hx,max_eq_left (by linarith)]
  ring

private theorem secondSlopeArc (s : ℝ) {x : ℝ} (hx : 1/4≤x) :
    s*x+planarHeight x=slopeParabola (5/4) (s-2) x := by
  have h : 0≤x := by linarith
  unfold planarHeight slopeParabola
  rw [abs_of_nonneg h,max_eq_right (by linarith)]
  ring

private theorem slopeArcMeet (s : ℝ) :
    slopeParabola 1 (s-1) (1/4)=slopeParabola (5/4) (s-2) (1/4) := by
  unfold slopeParabola
  ring

private theorem height_nonneg_on_positive_half {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    0≤planarHeight x := by
  have hsq : x^2≤(1/2:ℝ)^2 := by
    exact pow_le_pow_left₀ hx.1 hx.2 2
  have hz := hx.1
  rcases le_or_gt x (1/4:ℝ) with h | h
  · have H := firstSlopeArc 0 hz h
    dsimp [slopeParabola] at H
    nlinarith [hx.2]
  · have H := secondSlopeArc 0 h.le
    dsimp [slopeParabola] at H
    nlinarith [hx.2]

/-- Exact maximizer of the true vertical-section score on the positive half. -/
private theorem slopeArc_argmax {s : ℝ} :
    ∃ a ∈ Set.Icc (0:ℝ) (1/2), s*a+planarHeight a=planarStarSlopeSupport s ∧
      ∀ x∈Set.Icc (0:ℝ) (1/2), s*x+planarHeight x≤planarStarSlopeSupport s := by
  by_cases h1 : s≤1
  · rw [planarStarSlopeSupport,ite_eq_left h1]
    refine ⟨0,⟨le_rfl,by norm_num⟩,?_,?_⟩
    · simp [planarHeight]
    · intro x hx
      rcases le_or_gt x (1/4:ℝ) with h | h
      · rw [firstSlopeArc s hx.1 h]
        simpa [slopeParabola] using slopeParabola_le_left 1 hx.1 (a:=s-1) (by linarith)
      · rw [secondSlopeArc s h.le]
        calc
          _ ≤ slopeParabola (5/4) (s-2) (1/4) := slopeParabola_le_left _ h.le (by linarith)
          _ = slopeParabola 1 (s-1) (1/4) := (slopeArcMeet s).symm
          _ ≤ 1 := by
            simpa [slopeParabola] using
              slopeParabola_le_left 1 (l:=0) (x:=1/4) (a:=s-1) (by norm_num) (by linarith)
  by_cases h2 : s≤3/2
  · rw [planarStarSlopeSupport,ite_eq_right h1,ite_eq_left h2]
    let a := (s-1)/2
    have ha : 0≤a := by dsimp [a]; linarith
    have ha' : a≤1/4 := by dsimp [a]; linarith
    have haF : slopeParabola 1 (s-1) a = 1+(s-1)^2/4 := by unfold a slopeParabola;ring
    refine ⟨a,⟨ha,by linarith⟩,(firstSlopeArc s ha ha').trans haF,?_⟩
    intro x hx
    rcases le_or_gt x (1/4:ℝ) with h | h
    · rw [firstSlopeArc s hx.1 h,←haF]
      exact slopeParabola_le_vertex 1 (s-1) x
    · rw [secondSlopeArc s h.le,←haF]
      calc
        _ ≤ slopeParabola (5/4) (s-2) (1/4) := slopeParabola_le_left _ h.le (by linarith)
        _ = slopeParabola 1 (s-1) (1/4) := (slopeArcMeet s).symm
        _ ≤ _ := slopeParabola_le_vertex 1 (s-1) (1/4)
  by_cases h3 : s≤5/2
  · rw [planarStarSlopeSupport,ite_eq_right h1,ite_eq_right h2,ite_eq_left h3]
    have hF : slopeParabola 1 (s-1) (1/4)=11/16+s/4 := by unfold slopeParabola;ring
    refine ⟨1/4,⟨by norm_num,by norm_num⟩,
      (firstSlopeArc s (by norm_num) le_rfl).trans hF,?_⟩
    intro x hx
    rw [←hF]
    rcases le_or_gt x (1/4:ℝ) with h | h
    · rw [firstSlopeArc s hx.1 h]
      exact slopeParabola_le_right _ h (by linarith)
    · rw [secondSlopeArc s h.le,slopeArcMeet]
      exact slopeParabola_le_left _ h.le (by linarith)
  by_cases h4 : s≤3
  · rw [planarStarSlopeSupport,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_left h4]
    let a := (s-2)/2
    have ha : 1/4≤a := by dsimp [a]; linarith
    have ha' : a≤1/2 := by dsimp [a]; linarith
    have haF : slopeParabola (5/4) (s-2) a = 5/4+(s-2)^2/4 := by unfold a slopeParabola; ring
    refine ⟨a,⟨by linarith,ha'⟩,(secondSlopeArc s ha).trans haF,?_⟩
    intro x hx
    rw [←haF]
    rcases le_or_gt x (1/4:ℝ) with h | h
    · rw [firstSlopeArc s hx.1 h]
      calc
        _ ≤ slopeParabola 1 (s-1) (1/4) := slopeParabola_le_right _ h (by linarith)
        _ = slopeParabola (5/4) (s-2) (1/4) := slopeArcMeet s
        _ ≤ _ := slopeParabola_le_vertex _ _ _
    · rw [secondSlopeArc s h.le]
      exact slopeParabola_le_vertex _ _ _
  · rw [planarStarSlopeSupport,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4]
    have hF : slopeParabola (5/4) (s-2) (1/2)=s/2 := by unfold slopeParabola;ring
    refine ⟨1/2,⟨by norm_num,le_rfl⟩,(secondSlopeArc s (by norm_num)).trans hF,?_⟩
    intro x hx
    rw [←hF]
    rcases le_or_gt x (1/4:ℝ) with h | h
    · rw [firstSlopeArc s hx.1 h]
      calc
        _ ≤ slopeParabola 1 (s-1) (1/4) := slopeParabola_le_right _ h (by linarith)
        _ = slopeParabola (5/4) (s-2) (1/4) := slopeArcMeet s
        _ ≤ _ := slopeParabola_le_right _ (by norm_num) (by linarith)
    · rw [secondSlopeArc s h.le]
      exact slopeParabola_le_right _ hx.2 (by linarith)

private theorem slopeChart_inner (x y s t : ℝ) :
    inner ℝ (planarPoint x y) (planarPoint s t) = x*s+y*t := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,planarPoint]
  ring

private theorem planarPair_coords (p : Ambient 2) : planarPoint (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

private theorem planarStar_slope_has_actual_max (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) {s : ℝ} (hs : 0≤s) :
    IsGreatest ((fun x : Ambient 2 ↦ inner ℝ x (planarPoint s 1)) '' (K.val : Set (Ambient 2)))
      (planarStarSlopeSupport s) := by
  obtain ⟨a,ha,hval,hmax⟩ := slopeArc_argmax (s:=s)
  have hpt : planarPoint a (planarHeight a)∈(K.val : Set (Ambient 2)) := by
    rw [hK,planarStar_mem_coords]
    exact ⟨⟨by linarith [ha.1],ha.2⟩,⟨by linarith [height_nonneg_on_positive_half ha],le_rfl⟩⟩
  refine ⟨⟨_,hpt,?_⟩,?_⟩
  · change inner ℝ (planarPoint a (planarHeight a)) (planarPoint s 1) = _
    rw [slopeChart_inner,mul_one,mul_comm a s,hval]
  · rintro z ⟨p,hp,rfl⟩
    let x := p 0
    let y := p 1
    have he : planarPoint x y=p := planarPair_coords p
    rw [hK,←he,planarStar_mem_coords] at hp
    obtain ⟨hx,hy⟩ := hp
    have habs : |x|∈Set.Icc (0:ℝ) (1/2) :=
      ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [hx.1],hx.2⟩⟩
    have hH : planarHeight |x|=planarHeight x := by simp [planarHeight,sq_abs]
    change inner ℝ p (planarPoint s 1) ≤ _
    rw [←he,slopeChart_inner,mul_one]
    calc
      x*s+y ≤ |x| * s+planarHeight x := add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hs) hy.2
      _ = s * |x|+planarHeight |x| := by rw [hH,mul_comm]
      _ ≤ _ := hmax _ habs

/-- The five-piece polynomial is the support of the actual planar body, not
of a polygonal outer approximation or a sampling grid. -/
theorem planarStar_support_on_nonnegative_slope (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) {s : ℝ} (hs : 0 ≤ s) :
    convexBodySupport K (planarPoint s 1) = planarStarSlopeSupport s := by
  exact (planarStar_slope_has_actual_max K hK hs).csSup_eq

/-- The actual polar contains precisely the points below the reciprocal
support cutoff in the first-quadrant slope chart x=s·t, y=t. -/
theorem planarStar_polar_mem_nonnegative_slope (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    planarPoint (s*t) t ∈ euclideanPolarBody K ↔ t ≤ (planarStarSlopeSupport s)⁻¹ := by
  have hpos : 0<planarStarSlopeSupport s := by
    unfold planarStarSlopeSupport
    split_ifs <;> nlinarith [sq_nonneg (s-1),sq_nonneg (s-2)]
  have H := planarStar_slope_has_actual_max K hK hs
  have hscale (p : Ambient 2) :
      inner ℝ p (planarPoint (s*t) t) = t*inner ℝ p (planarPoint s 1) := by
    rw [← planarPair_coords p,slopeChart_inner,slopeChart_inner]
    ring
  have Hscaled : IsGreatest
      ((fun x : Ambient 2 ↦ inner ℝ x (planarPoint (s*t) t)) '' (K.val : Set (Ambient 2)))
      (t*planarStarSlopeSupport s) := by
    obtain ⟨p,hp,hp'⟩ := H.1
    refine ⟨⟨p,hp,?_⟩,?_⟩
    · change inner ℝ p (planarPoint (s*t) t)=_
      change inner ℝ p (planarPoint s 1)=_ at hp'
      rw [hscale,hp']
    · rintro z ⟨q,hq,rfl⟩
      change inner ℝ q (planarPoint (s*t) t)≤_
      rw [hscale]
      exact mul_le_mul_of_nonneg_left (H.2 ⟨q,hq,rfl⟩) ht
  change convexBodySupport K (planarPoint (s*t) t)≤1 ↔ _
  rw [convexBodySupport,Hscaled.csSup_eq,←le_div_iff₀ hpos,one_div]

private theorem slope_lintegral_even_half (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    (he : Function.Even F) :
    (∫⁻ x : ℝ, F x ∂volume) = 2 * ∫⁻ x in Set.Ioi (0:ℝ), F x ∂volume := by
  let μ : Measure ℝ := volume
  have hNeg : (fun x : ℝ ↦ -x) ⁻¹' Set.Iio (0:ℝ) = Set.Ioi (0:ℝ) := by
    ext x
    simp
  have hmap : Measure.map (fun x : ℝ ↦ -x) (μ.restrict (Set.Ioi (0:ℝ))) =
      μ.restrict (Set.Iio (0:ℝ)) := by
    rw [←hNeg,←Measure.restrict_map measurable_neg measurableSet_Iio,Measure.map_neg_eq_self]
  have hswap : (∫⁻ x in Set.Iio (0:ℝ), F x ∂μ) = ∫⁻ x in Set.Ioi (0:ℝ), F x ∂μ := by
    rw [←hmap,lintegral_map hF measurable_neg]
    exact lintegral_congr he
  have hfull : (Set.Iio (0:ℝ) ∪ Set.Ioi (0:ℝ)) =ᵐ[μ] (Set.univ : Set ℝ) := by
    have hh : ∀ᵐ x ∂μ, x ≠ (0:ℝ) := by simp [ae_iff,μ]
    filter_upwards [hh] with x hx
    exact iff_of_true (lt_or_gt_of_ne hx) (Set.mem_univ _)
  have hd : Disjoint (Set.Iio (0:ℝ)) (Set.Ioi (0:ℝ)) := Set.disjoint_left.mpr
    (fun x hx hy ↦ lt_asymm (show x<0 from hx) hy)
  change (∫⁻ x, F x ∂μ)=_
  rw [←setLIntegral_univ,←setLIntegral_congr hfull,lintegral_union measurableSet_Ioi hd,
    hswap,two_mul]

private theorem slope_lintegral_scale_Ioi (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    {t : ℝ} (ht : 0<t) :
    (∫⁻ x in Set.Ioi (0:ℝ), F x ∂volume) =
      ENNReal.ofReal t * ∫⁻ s in Set.Ioi (0:ℝ), F (t*s) ∂volume := by
  let μ : Measure ℝ := volume
  let T := fun x : ℝ ↦ t⁻¹*x
  let G := fun s : ℝ ↦ F (t*s)
  have hT : Measurable T := measurable_id.const_mul _
  have hG : Measurable G := hF.comp (measurable_id.const_mul _)
  have hPre : T ⁻¹' Set.Ioi (0:ℝ) = Set.Ioi (0:ℝ) := by
    ext x
    exact mul_pos_iff_of_pos_left (inv_pos.mpr ht)
  have hmap : Measure.map T (μ.restrict (Set.Ioi (0:ℝ))) =
      ENNReal.ofReal t • μ.restrict (Set.Ioi (0:ℝ)) := by
    rw [←hPre,←Measure.restrict_map hT measurableSet_Ioi]
    change ((volume : Measure ℝ).map (t⁻¹ * ·)).restrict (Set.Ioi (0:ℝ)) = _
    rw [Real.map_volume_mul_left (inv_ne_zero ht.ne'),inv_inv,abs_of_pos ht,Measure.restrict_smul,hPre]
  have hGcomp : (fun x ↦ G (T x))=F := by
    funext x
    change F (t*(t⁻¹*x))=F x
    rw [← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
  change (∫⁻ x, F x ∂μ.restrict (Set.Ioi (0:ℝ))) =
    ENNReal.ofReal t*(∫⁻ s, G s ∂μ.restrict (Set.Ioi (0:ℝ)))
  rw [←hGcomp,←lintegral_map hG hT,hmap,lintegral_smul_measure,smul_eq_mul]

private theorem slope_radial_one_cutoff (a : Set.Ioi (0:ℝ)) :
    Measure.volumeIoiPow 1 (Set.Iic a) = ENNReal.ofReal (a.val^2/2) := by
  let ρ := Measure.volumeIoiPow 1
  have hz : ρ ({a} : Set (Set.Ioi (0:ℝ)))=0 := by
    change Measure.volumeIoiPow 1 {a}=0
    rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton _)]
    rw [setLIntegral_subtype measurableSet_Ioi _ (fun r : ℝ ↦ ENNReal.ofReal (r^1))]
    simp
  have hne : ∀ᵐ x ∂ρ, x≠a := by simpa [ae_iff] using hz
  have He : Set.Iic a =ᵐ[ρ] Set.Iio a := by
    filter_upwards [hne] with x hx
    simp [le_iff_lt_or_eq,hx]
  refine (measure_congr He).trans ?_
  have H := Measure.volumeIoiPow_apply_Iio 1 a
  norm_num [ρ] at H ⊢
  exact H

private theorem slope_positive_linear_cutoff {a : ℝ} (ha : 0<a) :
    (∫⁻ t in Set.Ioi (0:ℝ), (Set.Iic a).indicator (fun t ↦ ENNReal.ofReal t) t ∂volume) =
      ENNReal.ofReal (a^2/2) := by
  let R := Set.Ioi (0:ℝ)
  let x : R := ⟨a,ha⟩
  let J := fun t : ℝ ↦ (Set.Iic a).indicator (fun _ ↦ (1:ℝ≥0∞)) t
  have hJ : Measurable J := measurable_const.indicator measurableSet_Iic
  have hJM : Measurable (fun t : R ↦ J t.val) := hJ.comp measurable_subtypeVal
  have hw : Measurable (fun t : R ↦ ENNReal.ofReal (t.val^1)) :=
    (measurable_subtypeVal.pow_const _).ennreal_ofReal
  have hE : (fun t : R ↦ J t.val) = (Set.Iic x).indicator (fun _ ↦ (1:ℝ≥0∞)) := by
    funext t
    rfl
  have hI : (∫⁻ t : R, J t.val ∂Measure.volumeIoiPow 1) =
      Measure.volumeIoiPow 1 (Set.Iic x) := by
    rw [hE,lintegral_indicator measurableSet_Iic,lintegral_one,Measure.restrict_apply_univ]
  have hExpansion := lintegral_withDensity_eq_lintegral_mul
    ((volume : Measure ℝ).comap (Subtype.val : R → ℝ)) hw hJM
  change (∫⁻ t : R, J t.val ∂Measure.volumeIoiPow 1) = _ at hExpansion
  have hLower := lintegral_subtype_comap (μ:=(volume : Measure ℝ)) (s:=R)
    measurableSet_Ioi (fun t : ℝ ↦ ENNReal.ofReal (t^1)*J t)
  rw [hI] at hExpansion
  have hEq : (fun t : ℝ ↦ ENNReal.ofReal (t^1)*J t) =
      (Set.Iic a).indicator (fun t ↦ ENNReal.ofReal t) := by
    funext t
    by_cases ht : t∈Set.Iic a <;> simp [J,Set.indicator_of_mem,Set.indicator_of_notMem,ht]
  rw [hEq] at hLower
  exact (hLower.symm.trans hExpansion.symm).trans (slope_radial_one_cutoff x)

private theorem polar_body_all_dots {d : ℕ} (K : SymmetricBody d) (v : Ambient d) :
    v ∈ euclideanPolarBody K ↔ ∀ x∈(K.val : Set (Ambient d)), inner ℝ x v≤1 := by
  let T := (fun x : Ambient d ↦ inner ℝ x v) '' (K.val : Set (Ambient d))
  have hT : IsCompact T := K.val.isCompact.image (continuous_id.inner continuous_const)
  change sSup T≤1 ↔ _
  constructor
  · intro h x hx
    exact (le_csSup hT.bddAbove ⟨x,hx,rfl⟩).trans h
  · intro h
    exact csSup_le (K.val.nonempty.image _) (by rintro _ ⟨x,hx,rfl⟩;exact h x hx)

private theorem planarStar_mem_reflect_x (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) {x y : ℝ}
    (h : planarPoint x y ∈ (K.val : Set (Ambient 2))) :
    planarPoint (-x) y ∈ (K.val : Set (Ambient 2)) := by
  rw [hK,planarStar_mem_coords] at h ⊢
  refine ⟨⟨by linarith [h.1.2],by linarith [h.1.1]⟩,?_⟩
  simpa [planarHeight] using h.2

private theorem planarStar_mem_reflect_y (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) {x y : ℝ}
    (h : planarPoint x y ∈ (K.val : Set (Ambient 2))) :
    planarPoint x (-y) ∈ (K.val : Set (Ambient 2)) := by
  rw [hK,planarStar_mem_coords] at h ⊢
  exact ⟨h.1,⟨by linarith [h.2.2], by linarith [h.2.1]⟩⟩

private theorem planarStar_polar_reflect_x_imp (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) {s t : ℝ}
    (h : planarPoint s t ∈ euclideanPolarBody K) :
    planarPoint (-s) t ∈ euclideanPolarBody K := by
  rw [polar_body_all_dots] at h ⊢
  intro p hp
  let x := p 0
  let y := p 1
  have he : planarPoint x y=p := planarPair_coords p
  have h' := h (planarPoint (-x) y) (planarStar_mem_reflect_x K hK (he.symm ▸ hp))
  rw [slopeChart_inner] at h'
  rw [←he,slopeChart_inner]
  simpa [mul_neg,neg_mul] using h'

private theorem planarStar_polar_reflect_y_imp (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) {s t : ℝ}
    (h : planarPoint s t ∈ euclideanPolarBody K) :
    planarPoint s (-t) ∈ euclideanPolarBody K := by
  rw [polar_body_all_dots] at h ⊢
  intro p hp
  let x := p 0
  let y := p 1
  have he : planarPoint x y=p := planarPair_coords p
  have h' := h (planarPoint x (-y)) (planarStar_mem_reflect_y K hK (he.symm ▸ hp))
  rw [slopeChart_inner] at h'
  rw [←he,slopeChart_inner]
  simpa [mul_neg,neg_mul] using h'

private theorem planarStar_polar_reflect_x_iff (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) (s t : ℝ) :
    planarPoint (-s) t ∈ euclideanPolarBody K ↔ planarPoint s t ∈ euclideanPolarBody K := by
  exact ⟨fun h ↦ by simpa only [neg_neg] using planarStar_polar_reflect_x_imp K hK h,
    planarStar_polar_reflect_x_imp K hK⟩

private theorem planarStar_polar_reflect_y_iff (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody) (s t : ℝ) :
    planarPoint s (-t) ∈ euclideanPolarBody K ↔ planarPoint s t ∈ euclideanPolarBody K := by
  exact ⟨fun h ↦ by simpa only [neg_neg] using planarStar_polar_reflect_y_imp K hK h,
    planarStar_polar_reflect_y_imp K hK⟩

private theorem planarStar_slope_measurable : Measurable planarStarSlopeSupport := by
  unfold planarStarSlopeSupport
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) ?_
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)

private theorem planarStar_slope_positive (s : ℝ) : 0<planarStarSlopeSupport s := by
  unfold planarStarSlopeSupport
  split_ifs <;> nlinarith [sq_nonneg (s-1),sq_nonneg (s-2)]

private theorem measurable_planar_abs_slope :
    Measurable (fun ξ : Ambient 2 ↦ |ξ 0 / ξ 1|) := by
  have h0 : Measurable (fun ξ : Ambient 2 ↦ ξ 0) := (PiLp.continuous_apply 2 _ (0 : Fin 2)).measurable
  have h1 : Measurable (fun ξ : Ambient 2 ↦ ξ 1) := (PiLp.continuous_apply 2 _ (1 : Fin 2)).measurable
  exact continuous_abs.measurable.comp (h0.div h1)

private theorem planar_polar_weight_eq_angular_volume (K : SymmetricBody 2)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
    let F := (euclideanPolarBody K).indicator (fun ξ : Ambient 2 ↦ g |ξ 0 / ξ 1|)
    (∫⁻ ξ : Ambient 2, F ξ ∂volume) =
      (volume : Measure (Ambient 2)) (polarUnitBall 2) *
        (∫⁻ θ : polarUnitSphere 2, g |(θ : Ambient 2) 0 / (θ : Ambient 2) 1| ∂polarRayWeight h) := by
  let μ : Measure (Ambient 2) := volume
  let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
  let G := fun θ : polarUnitSphere 2 ↦ g |(θ : Ambient 2) 0 / (θ : Ambient 2) 1|
  let W := fun θ : polarUnitSphere 2 ↦ ENNReal.ofReal (((h θ)^2)⁻¹)
  let F := (euclideanPolarBody K).indicator (fun ξ : Ambient 2 ↦ g |ξ 0 / ξ 1|)
  let σ := unitSphereHaarProb 2
  change (∫⁻ ξ, F ξ ∂μ) = μ (polarUnitBall 2) * ∫⁻ θ, G θ ∂polarRayWeight h
  have hhc := (convexBodySupport_continuous_pos K).1
  have hpos (θ : polarUnitSphere 2) : 0<h θ := (convexBodySupport_continuous_pos K).2 θ
  have hC : MeasurableSet (euclideanPolarBody K) := measurableSet_le hhc.measurable measurable_const
  have hFm : Measurable F := (hg.comp measurable_planar_abs_slope).indicator hC
  have hG : Measurable G := (hg.comp measurable_planar_abs_slope).comp measurable_subtypeVal
  have hW : Measurable W := (((hhc.measurable.comp measurable_subtypeVal).pow_const 2).inv).ennreal_ofReal
  have hExp (θ : polarUnitSphere 2) :
      (∫⁻ r : Set.Ioi (0:ℝ), F (r.val • (θ : Ambient 2)) ∂Measure.volumeIoiPow 1) =
        (2 : ℝ≥0∞)⁻¹*(W θ*G θ) := by
    let a : Set.Ioi (0:ℝ) := ⟨(h θ)⁻¹,inv_pos.mpr (hpos θ)⟩
    have hInd : (fun r : Set.Ioi (0:ℝ) ↦ F (r.val • (θ : Ambient 2))) =
        (Set.Iic a).indicator (fun _ ↦ G θ) := by
      funext r
      have hr : 0 < r.val := r.property
      have hmem : r.val • (θ : Ambient 2) ∈ euclideanPolarBody K ↔ r≤a :=
        smul_mem_euclideanPolarBody_iff K θ r.val hr.le
      have he : |(r.val • (θ : Ambient 2)) 0 / (r.val • (θ : Ambient 2)) 1| =
          |(θ : Ambient 2) 0 / (θ : Ambient 2) 1| := by
        simp only [PiLp.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hr.ne']
      by_cases hs : r∈Set.Iic a
      · dsimp only [F]
        rw [Set.indicator_of_mem (hmem.mpr hs),Set.indicator_of_mem hs]
        exact congrArg g he
      · have hr' : r.val • (θ : Ambient 2) ∉ euclideanPolarBody K :=
          fun hh ↦ hs (hmem.mp hh)
        dsimp only [F]
        rw [Set.indicator_of_notMem hr',Set.indicator_of_notMem hs]
    rw [hInd,lintegral_indicator measurableSet_Iic,lintegral_const,Measure.restrict_apply_univ,
      slope_radial_one_cutoff]
    have hCoeff : ENNReal.ofReal (a.val^2/2) = (2:ℝ≥0∞)⁻¹*W θ := by
      change ENNReal.ofReal (((h θ)⁻¹)^2/2) = _
      rw [inv_pow,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
      simp [W,div_eq_mul_inv,mul_comm]
    rw [hCoeff]
    ac_rfl
  rw [lintegral_polar_unitSphereProb (by decide : 0<(2:ℕ)) F hFm]
  change ((2:ℝ≥0∞)*μ (polarUnitBall 2)) *
      (∫⁻ θ : polarUnitSphere 2,
        (∫⁻ r : Set.Ioi (0:ℝ), F (r.val • (θ : Ambient 2)) ∂Measure.volumeIoiPow 1) ∂σ) =
    μ (polarUnitBall 2) * ∫⁻ θ, G θ ∂polarRayWeight h
  simp_rw [hExp]
  have hWG : Measurable (fun θ ↦ W θ*G θ) := hW.mul hG
  rw [lintegral_const_mul _ hWG]
  have hWs : (∫⁻ θ, G θ ∂polarRayWeight h) = ∫⁻ θ, W θ*G θ ∂σ := by
    change (∫⁻ θ, G θ ∂σ.withDensity W) = _
    exact lintegral_withDensity_eq_lintegral_mul σ hW hG
  rw [hWs]
  calc
    _ = ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) *
        (μ (polarUnitBall 2) * ∫⁻ θ, W θ*G θ ∂σ) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by simp),one_mul]

private theorem planar_polar_slope_chart (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    let F := (euclideanPolarBody K).indicator (fun ξ : Ambient 2 ↦ g |ξ 0 / ξ 1|)
    (∫⁻ ξ : Ambient 2, F ξ ∂volume) =
      2 * ∫⁻ s in Set.Ioi (0:ℝ), g s * ENNReal.ofReal (((planarStarSlopeSupport s)^2)⁻¹) ∂volume := by
  let μ : Measure ℝ := volume
  let R := Set.Ioi (0:ℝ)
  let C := euclideanPolarBody K
  let F := C.indicator (fun ξ : Ambient 2 ↦ g |ξ 0 / ξ 1|)
  let J := fun p : ℝ × ℝ ↦ F (planarPoint p.1 p.2)
  let a := fun s : ℝ ↦ (planarStarSlopeSupport s)⁻¹
  let W := fun s : ℝ ↦ ENNReal.ofReal (((planarStarSlopeSupport s)^2)⁻¹)
  let Z := {p : ℝ × ℝ | p.1 ≤ a p.2}.indicator
    (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1*g p.2)
  change (∫⁻ ξ : Ambient 2, F ξ ∂volume) = 2*(∫⁻ s in R, g s*W s ∂μ)
  have hC : MeasurableSet C :=
    measurableSet_le (convexBodySupport_continuous_pos K).1.measurable measurable_const
  have hFm : Measurable F := (hg.comp measurable_planar_abs_slope).indicator hC
  have hJ : Measurable J := hFm.comp planarPoint_measurePreserving.measurable
  have hJy (t : ℝ) : Measurable (fun x : ℝ ↦ J (x,t)) :=
    hJ.comp (measurable_id.prodMk measurable_const)
  have hJa : Measurable (fun t : ℝ ↦ ∫⁻ x : ℝ, J (x,t) ∂μ) := hJ.lintegral_prod_left'
  have haM : Measurable a := planarStar_slope_measurable.inv
  have hW : Measurable W := ((planarStar_slope_measurable.pow_const 2).inv).ennreal_ofReal
  have hZ : Measurable Z := (measurable_fst.ennreal_ofReal.mul (hg.comp measurable_snd)).indicator
    (measurableSet_le measurable_fst (haM.comp measurable_snd))
  have hEvenX (t : ℝ) : Function.Even (fun x : ℝ ↦ J (x,t)) := by
    intro x
    change F (planarPoint (-x) t) = F (planarPoint x t)
    have he := planarStar_polar_reflect_x_iff K hK x t
    by_cases h : planarPoint x t∈C
    · have h' : planarPoint (-x) t∈C := he.mpr h
      dsimp only [F]
      rw [Set.indicator_of_mem h,Set.indicator_of_mem h']
      change g |(-x)/t| = g |x/t|
      rw [neg_div,abs_neg]
    · have h' : planarPoint (-x) t∉C := fun hh ↦ h (he.mp hh)
      dsimp only [F]
      rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h']
  have hEvenY (x : ℝ) : Function.Even (fun t : ℝ ↦ J (x,t)) := by
    intro t
    change F (planarPoint x (-t)) = F (planarPoint x t)
    have he := planarStar_polar_reflect_y_iff K hK x t
    by_cases h : planarPoint x t∈C
    · have h' : planarPoint x (-t)∈C := he.mpr h
      dsimp only [F]
      rw [Set.indicator_of_mem h,Set.indicator_of_mem h']
      change g |x/(-t)| = g |x/t|
      rw [div_neg,abs_neg]
    · have h' : planarPoint x (-t)∉C := fun hh ↦ h (he.mp hh)
      dsimp only [F]
      rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h']
  have hEvenJ : Function.Even (fun t : ℝ ↦ ∫⁻ x : ℝ, J (x,t) ∂μ) := by
    intro t
    exact lintegral_congr (fun x ↦ hEvenY x t)
  have hProd : (∫⁻ ξ : Ambient 2, F ξ ∂volume) =
      4 * ∫⁻ t in R, ∫⁻ x in R, J (x,t) ∂μ ∂μ := by
    have H : (∫⁻ ξ : Ambient 2, F ξ ∂volume) = ∫⁻ p, J p ∂μ.prod μ :=
      (planarPoint_measurePreserving.lintegral_comp hFm).symm
    rw [H,lintegral_prod_symm' _ hJ, slope_lintegral_even_half _ hJa hEvenJ]
    have hX (t : ℝ) : (∫⁻ x, J (x,t) ∂μ) = 2*(∫⁻ x in R, J (x,t) ∂μ) :=
      slope_lintegral_even_half _ (hJy t) (hEvenX t)
    simp_rw [hX]
    change 2*(∫⁻ t in R, 2*(∫⁻ x in R, J (x,t) ∂μ) ∂μ) = _
    have hm : Measurable (fun t : ℝ ↦ ∫⁻ x in R, J (x,t) ∂μ) := hJ.lintegral_prod_left'
    rw [lintegral_const_mul _ hm,←mul_assoc]
    norm_num
  have hZvalue (t s : ℝ) :
      Z (t,s) = g s * (Set.Iic (a s)).indicator (fun t ↦ ENNReal.ofReal t) t := by
    by_cases h : t≤a s <;> simp [Z,h,Set.indicator, mul_comm]
  have hRow {t : ℝ} (ht : t∈R) :
      (∫⁻ x in R, J (x,t) ∂μ) = ∫⁻ s in R, Z (t,s) ∂μ := by
    have ht0 : 0<t := ht
    have hRowM : Measurable (fun s : ℝ ↦ J (t*s,t)) := (hJy t).comp (measurable_id.const_mul _)
    rw [slope_lintegral_scale_Ioi _ (hJy t) ht0,←lintegral_const_mul _ hRowM]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs0 : 0<s := hs
    have hm := planarStar_polar_mem_nonnegative_slope K hK hs0.le ht0.le
    change ENNReal.ofReal t * F (planarPoint (t*s) t) = Z (t,s)
    rw [hZvalue,mul_comm t s]
    have hratio : (s*t)/t=s := by field_simp
    by_cases h : t≤a s
    · have h' : planarPoint (s*t) t∈C := hm.mpr h
      dsimp only [F]
      rw [Set.indicator_of_mem h',Set.indicator_of_mem (show t∈Set.Iic (a s) from h)]
      change ENNReal.ofReal t*g |(s*t)/t|=g s*ENNReal.ofReal t
      rw [hratio,abs_of_pos hs0,mul_comm]
    · have h' : planarPoint (s*t) t∉C := fun hh ↦ h (hm.mp hh)
      dsimp only [F]
      rw [Set.indicator_of_notMem h',Set.indicator_of_notMem (show t∉Set.Iic (a s) from h),
        mul_zero,mul_zero]
  have hRowInt : (∫⁻ t in R, ∫⁻ x in R, J (x,t) ∂μ ∂μ) =
      ∫⁻ t in R, ∫⁻ s in R, Z (t,s) ∂μ ∂μ :=
    setLIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ hRow ht)
  have hSwap :
      (∫⁻ t in R, ∫⁻ s in R, Z (t,s) ∂μ ∂μ) = ∫⁻ s in R, ∫⁻ t in R, Z (t,s) ∂μ ∂μ :=
    lintegral_lintegral_swap hZ.aemeasurable
  have hCol (s : ℝ) :
      (∫⁻ t in R, Z (t,s) ∂μ) = (2:ℝ≥0∞)⁻¹*(g s*W s) := by
    simp_rw [hZvalue]
    have hm : Measurable (fun t ↦ (Set.Iic (a s)).indicator (fun t ↦ ENNReal.ofReal t) t) :=
      (show Measurable (fun t : ℝ ↦ ENNReal.ofReal t) from measurable_id.ennreal_ofReal).indicator measurableSet_Iic
    rw [lintegral_const_mul _ hm,
      slope_positive_linear_cutoff (inv_pos.mpr (planarStar_slope_positive s))]
    have hEq : ENNReal.ofReal ((a s)^2/2)=(2:ℝ≥0∞)⁻¹*W s := by
      unfold a W
      rw [inv_pow,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
      simp [div_eq_mul_inv,mul_comm]
    rw [hEq]
    ac_rfl
  rw [hProd,hRowInt,hSwap]
  simp_rw [hCol]
  have hGW : Measurable (fun s ↦ g s*W s) := hg.mul hW
  rw [lintegral_const_mul _ hGW,←mul_assoc,show (4:ℝ≥0∞)=2*2 by norm_num,
    mul_assoc (2:ℝ≥0∞) 2,ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by simp),mul_one]

/-- The true positive polar ray measure of the planar star body against any
nonnegative measurable function of the absolute slope. The vertical and
horizontal axes receive no extra atom. -/
theorem planarStar_polarRayWeight_abs_slope (K : SymmetricBody 2)
    (hK : (K.val : Set (Ambient 2)) = planarStarBody)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
    let b := polarUnitBallVolume 2
    (∫⁻ θ : polarUnitSphere 2,
      g |(θ : Ambient 2) 0 / (θ : Ambient 2) 1| ∂polarRayWeight h) =
      ENNReal.ofReal (2/b) *
        (∫⁻ s in Set.Ioi (0:ℝ), g s * ENNReal.ofReal (((planarStarSlopeSupport s)^2)⁻¹) ∂volume) := by
  let μ : Measure (Ambient 2) := volume
  let B := polarUnitBall 2
  let b := polarUnitBallVolume 2
  let h := fun θ : polarUnitSphere 2 ↦ convexBodySupport K (θ : Ambient 2)
  let F := (euclideanPolarBody K).indicator (fun ξ : Ambient 2 ↦ g |ξ 0 / ξ 1|)
  let G := fun θ : polarUnitSphere 2 ↦ g |(θ : Ambient 2) 0 / (θ : Ambient 2) 1|
  let I := ∫⁻ s in Set.Ioi (0:ℝ),
    g s * ENNReal.ofReal (((planarStarSlopeSupport s)^2)⁻¹) ∂volume
  let W := ∫⁻ θ : polarUnitSphere 2, G θ ∂polarRayWeight h
  change W = ENNReal.ofReal (2/b)*I
  have H1 := planar_polar_weight_eq_angular_volume K g hg
  have H2 := planar_polar_slope_chart K hK g hg
  change (∫⁻ ξ, F ξ ∂μ)=μ B*W at H1
  change (∫⁻ ξ, F ξ ∂μ)=2*I at H2
  have hb0 : μ B≠0 := (Metric.measure_closedBall_pos volume (0 : Ambient 2) zero_lt_one).ne'
  have hbtop : μ B≠∞ := measure_closedBall_lt_top.ne
  have hb : 0<b := ENNReal.toReal_pos hb0 hbtop
  have hbE : ENNReal.ofReal b=μ B := ENNReal.ofReal_toReal hbtop
  have hCoef : (μ B)⁻¹*2=ENNReal.ofReal (2/b) := by
    rw [ENNReal.ofReal_div_of_pos hb,hbE,div_eq_mul_inv,mul_comm]
    norm_num
  calc
    W = (μ B)⁻¹*(μ B*W) := by
      rw [←mul_assoc,mul_comm (μ B)⁻¹ (μ B),ENNReal.mul_inv_cancel hb0 hbtop,one_mul]
    _ = (μ B)⁻¹*(2*I) := by rw [←H1,H2]
    _ = _ := by rw [←mul_assoc,hCoef]
end TuranConvex
