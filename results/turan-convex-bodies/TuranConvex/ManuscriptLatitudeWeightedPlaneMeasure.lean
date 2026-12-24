module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TuranConvex.ManuscriptLatitudePlaneUnitCutMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set MeasureTheory
open scoped ENNReal

namespace TuranConvex

/-- Reweight a genuine measure-preserving chart by a measurable target
density, pulling exactly that density back on the source. -/
private theorem reweightLatitudeChart
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {F : X → Y}
    (hF : MeasurePreserving F μ ν) (w : Y → ℝ≥0∞) (hw : Measurable w) :
    MeasurePreserving F (μ.withDensity (w ∘ F)) (ν.withDensity w) := by
  refine ⟨hF.measurable,?_⟩
  ext t ht
  rw [Measure.map_apply hF.measurable ht,withDensity_apply _ (hF.measurable ht),
    withDensity_apply _ ht]
  calc
    _ = ∫⁻ x, (F ⁻¹' t).indicator (w ∘ F) x ∂μ :=
      (lintegral_indicator (hF.measurable ht) _).symm
    _ = ∫⁻ x, t.indicator w (F x) ∂μ := by
      apply lintegral_congr
      intro x
      by_cases hx : F x ∈ t
      · exact (indicator_of_mem (show x ∈ F ⁻¹' t from hx) (w ∘ F)).trans
          (indicator_of_mem hx w).symm
      · exact (indicator_of_notMem (show x ∉ F ⁻¹' t from hx) (w ∘ F)).trans
          (indicator_of_notMem hx w).symm
    _ = ∫⁻ y, t.indicator w y ∂ν := hF.lintegral_comp (hw.indicator ht)
    _ = _ := lintegral_indicator ht _

/-- The product separation of the actual latitude Jacobian times the
transverse Haar radial power. This is an equality of measures on the
literal open rectangle, so no Fubini integrability is silently assumed. -/
private theorem separateLatitudeDensities (m : ℕ) :
    let R := Ioo (0:ℝ) 1
    let Y := Ioo (-1:ℝ) 1
    let U := R ×ˢ Y
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let j := fun z : ℝ × ℝ => ENNReal.ofReal (z.1/k z.2)
    let g := fun z : ℝ × ℝ => ENNReal.ofReal ((z.1*k z.2)^m)
    let ρ := (volume.restrict R).withDensity (fun r => ENNReal.ofReal (r^(m+1)))
    let β := (volume.restrict Y).withDensity (fun y => ENNReal.ofReal ((k y)^m/k y))
    ((volume.restrict U).withDensity (j*g)) = ρ.prod β := by
  intro R Y U k j g ρ β
  let ν : Measure ℝ := volume
  have hk : Measurable k :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))
  have hρ : Measurable (fun r : ℝ => ENNReal.ofReal (r^(m+1))) :=
    (measurable_id.pow_const (m+1)).ennreal_ofReal
  have hβ : Measurable (fun y : ℝ => ENNReal.ofReal ((k y)^m/k y)) :=
    ((hk.pow_const m).div hk).ennreal_ofReal
  have hp : ρ.prod β = ((volume : Measure (ℝ × ℝ)).restrict U).withDensity
      (fun z => ENNReal.ofReal (z.1^(m+1))*ENNReal.ofReal ((k z.2)^m/k z.2)) := by
    have hp₀ := prod_withDensity (μ := ν.restrict R) (ν := ν.restrict Y) hρ hβ
    rw [Measure.prod_restrict] at hp₀
    exact hp₀
  rw [hp]
  apply withDensity_congr_ae
  have hU : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  filter_upwards [ae_restrict_mem hU] with z hz
  have hr : 0 < z.1 := hz.1.1
  have hy : (-1:ℝ) < z.2 := hz.2.1
  have hy' : z.2 < 1 := hz.2.2
  have hkpos : 0 < k z.2 := by
    have hpos : 0 < (1-z.2)*(1+z.2) := mul_pos (sub_pos.mpr hy') (by linarith only [hy])
    exact Real.sqrt_pos.2 (by nlinarith only [hpos])
  change ENNReal.ofReal (z.1/k z.2)*ENNReal.ofReal ((z.1*k z.2)^m) =
    ENNReal.ofReal (z.1^(m+1))*ENNReal.ofReal ((k z.2)^m/k z.2)
  rw [← ENNReal.ofReal_mul (div_nonneg hr.le hkpos.le),
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  apply congrArg ENNReal.ofReal
  rw [mul_pow,pow_succ]
  ring

/-- The actual latitude plane transformation from its separated radius
and latitude densities to the physical transverse Haar radial sector.
This is joint measure transport, not an iterated-integral identity. -/
public theorem manuscript_latitude_weighted_plane_measure (m : ℕ) :
    let R := Ioo (0:ℝ) 1
    let Y := Ioo (-1:ℝ) 1
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let F := fun z : ℝ × ℝ => (z.1*z.2,z.1*k z.2)
    let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
    let ρ := (volume.restrict R).withDensity (fun r => ENNReal.ofReal (r^(m+1)))
    let β := (volume.restrict Y).withDensity (fun y => ENNReal.ofReal ((k y)^m/k y))
    MeasurePreserving F (ρ.prod β) ((volume.restrict V).withDensity
      (fun z => ENNReal.ofReal (z.2^m))) := by
  intro R Y k F V ρ β
  let U := R ×ˢ Y
  let j := fun z : ℝ × ℝ => ENNReal.ofReal (z.1/k z.2)
  let w := fun z : ℝ × ℝ => ENNReal.ofReal (z.2^m)
  have hj : Measurable j := by
    have hk : Measurable k :=
      Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))
    exact (measurable_fst.div (hk.comp measurable_snd)).ennreal_ofReal
  have hw : Measurable w := (measurable_snd.pow_const m).ennreal_ofReal
  have hF : MeasurePreserving F ((volume.restrict U).withDensity j)
      (volume.restrict V) := manuscript_latitude_plane_unit_cut_measure
  have hW := reweightLatitudeChart hF w hw
  have hSource : (((volume : Measure (ℝ × ℝ)).restrict U).withDensity j).withDensity (w ∘ F)
      = ρ.prod β := by
    rw [← withDensity_mul _ hj (hw.comp hF.measurable)]
    exact separateLatitudeDensities m
  rw [hSource] at hW
  exact hW

end TuranConvex
