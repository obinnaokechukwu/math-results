module

public import TuranConvex.Interface
import all TuranConvex.Interface
import TuranConvex.PolarBallMoments

public section

open MeasureTheory
open scoped ENNReal

namespace TuranConvex

private theorem polarDim_nontrivial {d : ℕ} (hd : 0 < d) : Nontrivial (Ambient d) :=
  Module.finrank_pos_iff.mp (by simpa [Ambient] using hd : 0 < Module.finrank ℝ (Ambient d))

private theorem toSphere_univ_eq_polarBall {d : ℕ} (hd : 0 < d) :
    ((volume : Measure (Ambient d)).toSphere) Set.univ =
      (d : ℝ≥0∞) * (volume : Measure (Ambient d)) (polarUnitBall d) := by
  let _ : Nontrivial (Ambient d) := polarDim_nontrivial hd
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, polarUnitBall,
    Measure.addHaar_closedBall_eq_addHaar_ball]

private theorem toSphere_eq_polarSphereProb {d : ℕ} (hd : 0 < d) :
    (volume : Measure (Ambient d)).toSphere =
      ((d : ℝ≥0∞) * (volume : Measure (Ambient d)) (polarUnitBall d)) •
        unitSphereHaarProb d := by
  let σ := (volume : Measure (Ambient d)).toSphere
  have hpos : σ Set.univ ≠ 0 := by
    change ((volume : Measure (Ambient d)).toSphere) Set.univ ≠ 0
    rw [toSphere_univ_eq_polarBall hd]
    exact mul_ne_zero (by exact_mod_cast Nat.ne_of_gt hd)
      (Metric.measure_closedBall_pos volume (0 : Ambient d) zero_lt_one).ne'
  have htop : σ Set.univ ≠ ∞ := measure_ne_top _ _
  change σ = ((d : ℝ≥0∞) * (volume : Measure (Ambient d)) (polarUnitBall d)) • _
  rw [← toSphere_univ_eq_polarBall hd]
  change σ = σ Set.univ • ((σ Set.univ)⁻¹ • σ)
  rw [smul_smul, ENNReal.mul_inv_cancel hpos htop, one_smul]

theorem lintegral_polar_unitSphereProb {d : ℕ} (hd : 0 < d)
    (F : Ambient d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : Ambient d, F x ∂volume) =
      ((d : ℝ≥0∞) * (volume : Measure (Ambient d)) (polarUnitBall d)) *
        ∫⁻ θ : polarUnitSphere d,
          (∫⁻ r : Set.Ioi (0 : ℝ), F (r.val • (θ : Ambient d))
            ∂Measure.volumeIoiPow (d - 1)) ∂unitSphereHaarProb d := by
  let _ : Nontrivial (Ambient d) := polarDim_nontrivial hd
  let μ : Measure (Ambient d) := volume
  let ρ := Measure.volumeIoiPow (d - 1)
  let e := homeomorphUnitSphereProd (Ambient d)
  let J := fun p : polarUnitSphere d × Set.Ioi (0 : ℝ) ↦ F (e.symm p : Ambient d)
  have hJ : Measurable J :=
    hF.comp (continuous_subtypeVal.comp e.symm.continuous).measurable
  have hP : MeasurePreserving e (μ.comap Subtype.val) (μ.toSphere.prod ρ) := by
    simpa only [ρ, e, finrank_euclideanSpace_fin] using μ.measurePreserving_homeomorphUnitSphereProd
  calc
    _ = ∫⁻ x : ({(0 : Ambient d)}ᶜ : Set (Ambient d)), F x.val ∂μ.comap Subtype.val := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ p, J p ∂μ.toSphere.prod ρ := by simpa [J] using hP.lintegral_comp hJ
    _ = ∫⁻ θ, (∫⁻ r, J (θ,r) ∂ρ) ∂μ.toSphere := lintegral_prod _ hJ.aemeasurable
    _ = _ := by
      change (∫⁻ θ, (∫⁻ r, J (θ,r) ∂ρ) ∂(volume : Measure (Ambient d)).toSphere) = _
      rw [toSphere_eq_polarSphereProb hd, lintegral_smul_measure, smul_eq_mul]
      simp [J, e, homeomorphUnitSphereProd_symm_apply_coe, ρ]

theorem lintegral_volumeIoiPow_div_pos (n : ℕ) (a : ℝ) (ha : 0 < a)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r : Set.Ioi (0 : ℝ), F (r.val / a) ∂Measure.volumeIoiPow n) =
      ENNReal.ofReal (a^(n+1)) *
        ∫⁻ r : Set.Ioi (0 : ℝ), F r.val ∂Measure.volumeIoiPow n := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let T := fun r : ℝ ↦ a⁻¹ * r
  let G := fun s : ℝ ↦ ENNReal.ofReal (s^n) * F s
  have hm : Measurable T := measurable_const_mul _
  have hg : Measurable G := (measurable_id.pow_const _).ennreal_ofReal.mul hF
  have hTpre : T ⁻¹' Set.Ioi 0 = Set.Ioi 0 := by
    ext x
    simp [T, mul_pos_iff_of_pos_left (inv_pos.mpr ha)]
  have hmap : μ.map T = ENNReal.ofReal a • μ := by
    dsimp [μ]
    rw [← hTpre, ← Measure.restrict_map hm measurableSet_Ioi]
    change ((volume : Measure ℝ).map (a⁻¹ * ·)).restrict _ = _
    rw [Real.map_volume_mul_left (inv_ne_zero ha.ne'), inv_inv, abs_of_pos ha,
      Measure.restrict_smul, hTpre]
  have hExpand (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
      (∫⁻ r : Set.Ioi (0 : ℝ), H r.val ∂Measure.volumeIoiPow n) =
        ∫⁻ r, ENNReal.ofReal (r^n) * H r ∂μ := by
    have hd : Measurable (fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val^n)) :=
      (measurable_subtypeVal.pow_const _).ennreal_ofReal
    have hh : Measurable (fun r : Set.Ioi (0 : ℝ) ↦ H r.val) := hH.comp measurable_subtypeVal
    have k := lintegral_subtype_comap (μ := (volume : Measure ℝ)) (s := Set.Ioi (0:ℝ))
      measurableSet_Ioi (fun r : ℝ ↦ ENNReal.ofReal (r^n) * H r)
    exact (lintegral_withDensity_eq_lintegral_mul (volume.comap Subtype.val) hd hh).trans
      (by simpa only [Pi.mul_apply] using k)
  have hFa : Measurable (fun r : ℝ ↦ F (r / a)) :=
    hF.comp (measurable_id.div_const _)
  rw [hExpand _ hFa, hExpand F hF]
  have he (r : ℝ) : ENNReal.ofReal (r^n) * F (r / a) =
      ENNReal.ofReal (a^n) * G (T r) := by
    have harg : T r = r / a := by simp [T, div_eq_mul_inv, mul_comm]
    have hmul : a * T r = r := by
      simp [T, ← mul_assoc, mul_inv_cancel₀ ha.ne']
    dsimp [G]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ha.le _), ← mul_pow, hmul, harg]
  simp_rw [he]
  have hgT : Measurable (fun r ↦ G (T r)) := hg.comp hm
  change (∫⁻ r, ENNReal.ofReal (a^n) * (fun t ↦ G (T t)) r ∂μ) = _
  rw [lintegral_const_mul _ hgT, ← lintegral_map hg hm, hmap,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg ha.le _), ← pow_succ]


private theorem lintegral_norm_eq_radial {d : ℕ} (hd : 0 < d) (H : ℝ → ℝ≥0∞)
    (hH : Measurable H) :
    (∫⁻ x : Ambient d, H ‖x‖ ∂volume) =
      ((d : ℝ≥0∞) * (volume : Measure (Ambient d)) (polarUnitBall d)) *
      ∫⁻ r : Set.Ioi (0 : ℝ), H r.val ∂Measure.volumeIoiPow (d-1) := by
  have hm : Measurable (fun x : Ambient d ↦ H ‖x‖) := hH.comp continuous_norm.measurable
  rw [lintegral_polar_unitSphereProb hd _ hm]
  congr 1
  have hnorm (θ : polarUnitSphere d) (r : Set.Ioi (0 : ℝ)) :
      ‖r.val • (θ : Ambient d)‖ = r.val := by
    have hr : 0 < r.val := r.property
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp θ.property, mul_one]
  simp_rw [hnorm, lintegral_const, (probHaar_normalizations hd).2.2, mul_one]

theorem lintegral_rescaledPolarProfile {d : ℕ} (hd : 0 < d)
    (h : polarUnitSphere d → ℝ) (hh : Continuous h) (hpos : ∀ θ, 0 < h θ)
    (F : Ambient d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ θ : polarUnitSphere d,
      (∫⁻ ξ : Ambient d, F ((‖ξ‖ / h θ) • (θ : Ambient d)) ∂volume)
        ∂polarRayWeight h) = ∫⁻ ξ : Ambient d, F ξ ∂volume := by
  let C := (d : ℝ≥0∞) * (volume : Measure (Ambient d)) (polarUnitBall d)
  let ρ := Measure.volumeIoiPow (d-1)
  let J := fun θ : polarUnitSphere d ↦ ∫⁻ r : Set.Ioi (0 : ℝ), F (r.val • (θ : Ambient d)) ∂ρ
  let G := fun (p : polarUnitSphere d × Ambient d) ↦ F ((‖p.2‖ / h p.1) • (p.1 : Ambient d))
  let W := fun θ ↦ ENNReal.ofReal (((h θ)^d)⁻¹)
  have hW : Measurable W := (hh.measurable.pow_const _).inv.ennreal_ofReal
  have hG : Measurable G := hF.comp (by
    exact ((continuous_norm.measurable.comp measurable_snd).div
      (hh.measurable.comp measurable_fst)).smul
      (measurable_subtypeVal.comp measurable_fst))
  have hJ : Measurable J := by
    have hj : Measurable (fun p : polarUnitSphere d × Set.Ioi (0:ℝ) ↦
        F (p.2.val • (p.1 : Ambient d))) :=
      hF.comp ((measurable_subtypeVal.comp measurable_snd).smul
        (measurable_subtypeVal.comp measurable_fst))
    exact hj.lintegral_prod_right'
  have hL (θ : polarUnitSphere d) :
      (∫⁻ ξ, G (θ, ξ) ∂volume) = C * (ENNReal.ofReal ((h θ)^d) * J θ) := by
    let g := fun r : ℝ ↦ F (r • (θ : Ambient d))
    have hg : Measurable g := hF.comp ((continuous_id.smul continuous_const).measurable)
    change (∫⁻ ξ : Ambient d, g (‖ξ‖ / h θ) ∂volume) = _
    have hgr : Measurable (fun r : ℝ ↦ g (r / h θ)) := hg.comp (measurable_id.div_const _)
    rw [lintegral_norm_eq_radial hd _ hgr,
      lintegral_volumeIoiPow_div_pos _ _ (hpos θ) _ hg,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))]
  have hD (θ : polarUnitSphere d) : W θ * ENNReal.ofReal ((h θ)^d) = 1 := by
    have hp : 0 < (h θ)^d := pow_pos (hpos θ) _
    change ENNReal.ofReal (((h θ)^d)⁻¹) * ENNReal.ofReal ((h θ)^d) = 1
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]
  change (∫⁻ θ, (∫⁻ ξ, G (θ, ξ) ∂volume) ∂(unitSphereHaarProb d).withDensity W) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hG.lintegral_prod_right']
  calc
    _ = ∫⁻ θ, C * J θ ∂unitSphereHaarProb d := by
      apply lintegral_congr
      intro θ
      change W θ * (∫⁻ ξ, G (θ, ξ) ∂volume) = _
      rw [hL, ← mul_assoc, mul_comm (W θ) C, mul_assoc C, ← mul_assoc (W θ), hD, one_mul]
    _ = C * ∫⁻ θ, J θ ∂unitSphereHaarProb d := lintegral_const_mul _ hJ
    _ = _ := (lintegral_polar_unitSphereProb hd F hF).symm

private theorem polarRayWeight_finite {d : ℕ} (hd : 0 < d)
    {h : polarUnitSphere d → ℝ} (hh : Continuous h) (hpos : ∀ θ, 0 < h θ) :
    IsFiniteMeasure (polarRayWeight h) := by
  let _ : CompactSpace (polarUnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : Continuous (fun θ ↦ ((h θ)^d)⁻¹) :=
    (hh.pow d).inv₀ (fun θ ↦ pow_ne_zero _ (hpos θ).ne')
  obtain ⟨C,hC⟩ := (isCompact_range hc).bddAbove
  apply isFiniteMeasure_withDensity
  refine ne_of_lt ((lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal
    (hC ⟨θ,rfl⟩)).trans_lt ?_)
  rw [lintegral_const, (probHaar_normalizations hd).2.2, mul_one]
  exact ENNReal.ofReal_lt_top

theorem integral_rescaledPolarLineCost {d : ℕ} (hd : 0 < d)
    (h : polarUnitSphere d → ℝ) (hh : Continuous h) (hpos : ∀ θ, 0 < h θ)
    (F : Ambient d → ℝ) (hF : Continuous F) (hFi : Integrable F)
    (hFpos : ∀ ξ, 0 ≤ F ξ) :
    (∀ᵐ θ ∂polarRayWeight h, Integrable (rescaledPolarProfile h F θ) volume) ∧
    Integrable (rescaledPolarLineCost h F) (polarRayWeight h) ∧
    (∫ θ : polarUnitSphere d, rescaledPolarLineCost h F θ ∂polarRayWeight h) =
      (polarUnitBallVolume d / (2 * Real.pi)^d) * (∫ ξ : Ambient d, F ξ) := by
  let κ := polarRayWeight h
  let _ : IsFiniteMeasure κ := polarRayWeight_finite hd hh hpos
  let G := fun (p : polarUnitSphere d × Ambient d) ↦ rescaledPolarProfile h F p.1 p.2
  have hC : Continuous G := by
    have hdv : Continuous (fun p : polarUnitSphere d × Ambient d ↦ ‖p.2‖ / h p.1) :=
      (continuous_norm.comp continuous_snd).div
        (hh.comp continuous_fst) (fun p ↦ (hpos p.1).ne')
    exact hF.comp (hdv.smul (continuous_subtypeVal.comp continuous_fst))
  have hGpos (p) : 0 ≤ G p := hFpos _
  have hL : (∫⁻ p, ENNReal.ofReal (G p) ∂κ.prod volume) =
      ∫⁻ x, ENNReal.ofReal (F x) ∂volume := by
    rw [lintegral_prod _ hC.measurable.ennreal_ofReal.aemeasurable]
    exact lintegral_rescaledPolarProfile hd h hh hpos _ hF.measurable.ennreal_ofReal
  have hGi : Integrable G (κ.prod volume) := by
    refine ⟨hC.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hGpos _), hL]
    have H := (hasFiniteIntegral_iff_norm F).1 hFi.hasFiniteIntegral
    simpa only [Real.norm_of_nonneg (hFpos _)] using H
  refine ⟨hGi.prod_right_ae, hGi.integral_prod_left.const_mul _, ?_⟩
  change (∫ θ, (polarUnitBallVolume d / (2 * Real.pi)^d) *
    (∫ ξ, G (θ, ξ) ∂volume) ∂κ) = _
  rw [integral_const_mul, ← integral_prod _ hGi,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hGpos) hC.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hFpos) hFi.aestronglyMeasurable, hL]

private theorem convexBodySupport_isGreatest {d : ℕ} (K : SymmetricBody d) (y : Ambient d) :
    IsGreatest ((fun x : Ambient d ↦ inner ℝ x y) '' (K.val : Set (Ambient d)))
      (convexBodySupport K y) := by
  have hc : IsCompact ((fun x : Ambient d ↦ inner ℝ x y) '' (K.val : Set (Ambient d))) :=
    K.val.isCompact.image (continuous_id.inner continuous_const)
  exact ⟨hc.sSup_mem (K.val.nonempty.image _), fun z hz ↦ le_csSup hc.bddAbove hz⟩

private theorem convexBodySupport_lower {d : ℕ} (K : SymmetricBody d) {x : Ambient d}
    (hx : x ∈ (K.val : Set (Ambient d))) (y : Ambient d) :
    inner ℝ x y ≤ convexBodySupport K y :=
  (convexBodySupport_isGreatest K y).2 ⟨x,hx,rfl⟩

private theorem center_interior_of_symmetricBody {d : ℕ} (K : SymmetricBody d) :
    (0 : Ambient d) ∈ interior (K.val : Set (Ambient d)) := by
  obtain ⟨x,hx⟩ := K.property.2
  let P := (fun z : Ambient d ↦ -z) ⁻¹' interior (K.val : Set (Ambient d))
  have ho : IsOpen P := isOpen_interior.preimage continuous_neg
  have hP : P ⊆ (K.val : Set (Ambient d)) := by
    intro z hz
    have hmem : -z ∈ interior (K.val : Set (Ambient d)) := hz
    have hzK : -z ∈ K.val := interior_subset hmem
    have hh := K.property.1 (-z) hzK
    rw [neg_neg] at hh
    exact hh
  have hxn : -x ∈ interior (K.val : Set (Ambient d)) := by
    apply interior_maximal hP ho
    change - -x ∈ interior (K.val : Set (Ambient d))
    simpa using hx
  simpa only [midpoint_self_neg] using K.val.convex.interior.midpoint_mem hx hxn

theorem convexBodySupport_continuous_pos {d : ℕ} (K : SymmetricBody d) :
    Continuous (convexBodySupport K) ∧
      ∀ θ : polarUnitSphere d, 0 < convexBodySupport K (θ : Ambient d) := by
  obtain ⟨R,hRpos,hR⟩ := K.val.isCompact.isBounded.subset_closedBall_lt 0 (0 : Ambient d)
  have hbound (y z : Ambient d) :
      convexBodySupport K y - convexBodySupport K z ≤ R * ‖y-z‖ := by
    obtain ⟨x,hx,hxy⟩ := (convexBodySupport_isGreatest K y).1
    have hxn : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    calc
      _ ≤ inner ℝ x y - inner ℝ x z := by rw [← hxy]; exact sub_le_sub_left (convexBodySupport_lower K hx z) _
      _ = inner ℝ x (y-z) := (inner_sub_right x y z).symm
      _ ≤ ‖x‖ * ‖y-z‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hxn (norm_nonneg _)
  constructor
  · have hLip : LipschitzWith (Real.toNNReal R) (convexBodySupport K) := by
      apply LipschitzWith.of_dist_le_mul
      intro y z
      rw [Real.dist_eq, Real.coe_toNNReal _ hRpos.le, dist_eq_norm]
      apply abs_le.mpr
      refine ⟨?_, hbound y z⟩
      have hz := hbound z y
      rw [norm_sub_rev z y] at hz
      linarith
    exact hLip.continuous
  · intro θ
    obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp (center_interior_of_symmetricBody K))
    have hn : ‖(θ : Ambient d)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    have ht : (ε/2) • (θ : Ambient d) ∈ (K.val : Set (Ambient d)) := by
      apply hs
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hn, mul_one]
      linarith
    have hm := convexBodySupport_lower K ht (θ : Ambient d)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hm
    exact (half_pos hε).trans_le hm

theorem smul_mem_euclideanPolarBody_iff {d : ℕ} (K : SymmetricBody d)
    (θ : polarUnitSphere d) (r : ℝ) (hr : 0 ≤ r) :
    r • (θ : Ambient d) ∈ euclideanPolarBody K ↔
      r ≤ (convexBodySupport K (θ : Ambient d))⁻¹ := by
  let y : Ambient d := θ
  have hpos : 0 < convexBodySupport K y := (convexBodySupport_continuous_pos K).2 θ
  have heq : convexBodySupport K (r • y) = r * convexBodySupport K y := by
    apply le_antisymm
    · obtain ⟨z,hz,hz'⟩ := (convexBodySupport_isGreatest K (r • y)).1
      change inner ℝ z (r • y) = convexBodySupport K (r • y) at hz'
      rw [← hz', real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (convexBodySupport_lower K hz y) hr
    · obtain ⟨z,hz,hz'⟩ := (convexBodySupport_isGreatest K y).1
      change inner ℝ z y = convexBodySupport K y at hz'
      rw [← hz', ← real_inner_smul_right]
      exact convexBodySupport_lower K hz _
  change convexBodySupport K (r • y) ≤ 1 ↔ _
  rw [heq, ← le_div_iff₀ hpos, one_div]

private theorem radial_volumeIoiPow_apply_Iic (n : ℕ) (a : Set.Ioi (0 : ℝ)) :
    Measure.volumeIoiPow n (Set.Iic a) = ENNReal.ofReal (a.val^(n+1)/(n+1)) := by
  let ρ := Measure.volumeIoiPow n
  have hz : ρ ({a} : Set (Set.Ioi (0:ℝ))) = 0 := by
    change Measure.volumeIoiPow n {a} = 0
    rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton _)]
    rw [setLIntegral_subtype measurableSet_Ioi _ (fun x : ℝ ↦ ENNReal.ofReal (x^n))]
    simp
  have hne : ∀ᵐ x ∂ρ, x ≠ a := by simpa [ae_iff] using hz
  have he : Set.Iic a =ᵐ[ρ] Set.Iio a := by
    filter_upwards [hne] with x hx
    simp [le_iff_lt_or_eq, hx]
  exact (measure_congr he).trans (Measure.volumeIoiPow_apply_Iio n a)

theorem integral_polarRayWeight_one_eq_polarVolume_div {d : ℕ} (hd : 0 < d)
    (K : SymmetricBody d) :
    let h := fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d)
    (volume : Measure (Ambient d)) (euclideanPolarBody K) ≠ ∞ ∧
    Integrable (fun _ : polarUnitSphere d ↦ (1 : ℝ)) (polarRayWeight h) ∧
    (∫ _θ : polarUnitSphere d, (1 : ℝ) ∂polarRayWeight h) =
      (volume : Measure (Ambient d)).real (euclideanPolarBody K) / polarUnitBallVolume d := by
  let h := fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d)
  let B := euclideanPolarBody K
  let μ : Measure (Ambient d) := volume
  let W := fun θ ↦ ENNReal.ofReal (((h θ)^d)⁻¹)
  let κ := polarRayWeight h
  let ρ := Measure.volumeIoiPow (d-1)
  have hc := convexBodySupport_continuous_pos K
  have hc' : Continuous h := hc.1.comp continuous_subtypeVal
  let _ : IsFiniteMeasure κ := polarRayWeight_finite hd hc' hc.2
  have hB : MeasurableSet B := (isClosed_le hc.1 continuous_const).measurableSet
  let F : Ambient d → ℝ≥0∞ := B.indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator hB
  have hn : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hnt : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hReal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hrad (θ : polarUnitSphere d) :
      (∫⁻ r : Set.Ioi (0 : ℝ), F (r.val • (θ : Ambient d)) ∂ρ) = (d : ℝ≥0∞)⁻¹ * W θ := by
    let a : Set.Ioi (0 : ℝ) := ⟨(h θ)⁻¹, inv_pos.mpr (hc.2 θ)⟩
    have he : (fun r : Set.Ioi (0 : ℝ) ↦ F (r.val • (θ : Ambient d))) =
        (Set.Iic a).indicator (fun _ ↦ 1) := by
      funext r
      have hr : 0 < r.val := r.property
      have hmem : r.val • (θ : Ambient d) ∈ B ↔ r ≤ a :=
        smul_mem_euclideanPolarBody_iff K θ r.val hr.le
      by_cases hr' : r ≤ a <;> simp [F, hmem, hr']
    rw [he, lintegral_indicator measurableSet_Iic, lintegral_one, Measure.restrict_apply_univ]
    change Measure.volumeIoiPow (d-1) (Set.Iic a) = _
    rw [radial_volumeIoiPow_apply_Iic, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))]
    have hdn : (↑(d-1) : ℝ) + 1 = (d : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
    rw [hdn]
    change ENNReal.ofReal (((h θ)⁻¹)^d / (d : ℝ)) =
      (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal (((h θ)^d)⁻¹)
    rw [inv_pow, ENNReal.ofReal_div_of_pos hReal, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  have hWm : Measurable W := (hc'.measurable.pow_const _).inv.ennreal_ofReal
  have hvol : μ B = μ (polarUnitBall d) * κ Set.univ := by
    calc
      _ = ∫⁻ x, F x ∂μ := by
        change μ B = ∫⁻ x, B.indicator (fun _ ↦ (1:ℝ≥0∞)) x ∂μ
        rw [lintegral_indicator hB, lintegral_one, Measure.restrict_apply_univ]
      _ = ((d : ℝ≥0∞) * μ (polarUnitBall d)) *
          (∫⁻ θ, (d : ℝ≥0∞)⁻¹ * W θ ∂unitSphereHaarProb d) := by
        rw [lintegral_polar_unitSphereProb hd F hF]
        congr 1
        exact lintegral_congr hrad
      _ = μ (polarUnitBall d) * ∫⁻ θ, W θ ∂unitSphereHaarProb d := by
        rw [lintegral_const_mul _ hWm]
        calc
          _ = μ (polarUnitBall d) * (((d : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹) *
                ∫⁻ θ, W θ ∂unitSphereHaarProb d) := by ac_rfl
          _ = _ := by rw [ENNReal.mul_inv_cancel hn hnt, one_mul]
      _ = _ := by
        change _ = μ (polarUnitBall d) * ((unitSphereHaarProb d).withDensity W) Set.univ
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change μ B ≠ ∞ ∧ Integrable (fun _ : polarUnitSphere d ↦ (1:ℝ)) κ ∧ _
  have hfinite : μ B ≠ ∞ := by
    rw [hvol]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne (measure_ne_top _ _)
  refine ⟨hfinite, integrable_const _, ?_⟩
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, measureReal_def, hvol, ENNReal.toReal_mul]
  have hb : polarUnitBallVolume d ≠ 0 := (probHaar_normalizations hd).1.ne'
  exact (mul_div_cancel_left₀ _ hb).symm

end TuranConvex
