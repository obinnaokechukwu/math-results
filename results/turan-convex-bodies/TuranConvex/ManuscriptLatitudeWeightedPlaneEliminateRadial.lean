module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptLatitudeWeightedPlaneMeasure
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open Set MeasureTheory
open scoped ENNReal

namespace TuranConvex

/-- The exact unit-radial mass after splitting the actual latitude
density, including dimension two. -/
private theorem latitudeRadialMass (m : ℕ) :
    let ρ := (volume.restrict (Ioo (0:ℝ) 1)).withDensity
      (fun r : ℝ => ENNReal.ofReal (r^(m+1)))
    ρ univ = ENNReal.ofReal (1/((m:ℝ)+2)) ∧
      ρ.real univ = 1/((m:ℝ)+2) := by
  intro ρ
  let R := Ioi (0:ℝ)
  let a : R := ⟨1,zero_lt_one⟩
  let μ : Measure R := Measure.volumeIoiPow (m+1)
  let w := fun r : ℝ => ENNReal.ofReal (r^(m+1))
  have hEq : ρ univ = μ (Iio a) := by
    change ((volume.restrict (Ioo (0:ℝ) 1)).withDensity w) univ =
      (Measure.volumeIoiPow (m+1)) (Iio a)
    rw [withDensity_apply w MeasurableSet.univ,Measure.restrict_univ,
      Measure.volumeIoiPow,withDensity_apply _ measurableSet_Iio]
    rw [setLIntegral_subtype measurableSet_Ioi _ w,image_subtype_val_Ioi_Iio]
  have ha : ρ univ = ENNReal.ofReal (1/((m:ℝ)+2)) := by
    rw [hEq]
    change Measure.volumeIoiPow (m+1) (Iio a) = _
    rw [Measure.volumeIoiPow_apply_Iio]
    simp only [a,one_pow,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
  have hp : (0:ℝ) ≤ 1/((m:ℝ)+2) :=
    div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg m) (by exact zero_le_two))
  exact ⟨ha,by rw [measureReal_def,ha,ENNReal.toReal_ofReal hp]⟩

/-- The genuine unit half-disk weighted by the true transverse Haar
radial power has finite measure. This is a fixed physical set, not a
probability assumption on the later latitude coordinate. -/
private theorem latitudePhysicalSectorFinite (m : ℕ) :
    let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
    let η := (volume.restrict V).withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (z.2^m))
    IsFiniteMeasure η := by
  intro V η
  let ν : Measure (ℝ × ℝ) := volume
  let B := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  let w := fun z : ℝ × ℝ => ENNReal.ofReal (z.2^m)
  have hV : MeasurableSet V := by
    have hg : IsOpen {z : ℝ × ℝ | 0 < z.2} :=
      isOpen_lt continuous_const continuous_snd
    have hf : IsOpen {z : ℝ × ℝ | z.1^2+z.2^2 < 1} :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    exact (hg.inter hf).measurableSet
  have hA (z : ℝ × ℝ) (hz : z ∈ V) : z.2 ≤ 1 := by
    have hzq : z.1^2+z.2^2 < 1 := hz.2
    have hz0 : 0 < z.2 := hz.1
    by_contra hn
    have hn' : 1 < z.2 := lt_of_not_ge hn
    have h1 : 0 < (z.2-1)*(z.2+1) :=
      mul_pos (sub_pos.mpr hn') (add_pos hz0 zero_lt_one)
    nlinarith only [hzq,h1,sq_nonneg z.1]
  have hVB : V ⊆ B := by
    intro z hz
    have hzq : z.1^2+z.2^2 < 1 := hz.2
    have hb : z.1^2 < 1 := by nlinarith only [hzq,sq_nonneg z.2]
    have hb' : |z.1| < 1 := by
      apply (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp
      simpa only [sq_abs,one_pow] using hb
    exact ⟨⟨(abs_lt.mp hb').1.le,(abs_lt.mp hb').2.le⟩,
      ⟨(neg_lt_zero.mpr zero_lt_one).le.trans hz.1.le,hA z hz⟩⟩
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  refine ⟨?_⟩
  change ((ν.restrict V).withDensity w) univ < ∞
  rw [withDensity_apply w MeasurableSet.univ,Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _ : ℝ × ℝ, (1:ℝ≥0∞) ∂ν.restrict V := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hV] with z hz
      exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ hz.1.le (hA z hz))
    _ = ν V := by rw [lintegral_const,one_mul,Measure.restrict_apply_univ]
    _ ≤ ν B := measure_mono hVB
    _ < ∞ := hB.measure_lt_top

/-- Eliminate the true packed radial variable for an actual plane test
constant along the latitude rays. The stated integrability is that of
the true physical sector with its measured transverse density. -/
public theorem manuscript_latitude_weighted_plane_eliminate_radial
    (m : ℕ) (f : ℝ × ℝ → ℂ) (g : ℝ → ℂ) :
    let R := Ioo (0:ℝ) 1
    let Y := Ioo (-1:ℝ) 1
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let F := fun z : ℝ × ℝ => (z.1*z.2,z.1*k z.2)
    let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
    let η := (volume.restrict V).withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (z.2^m))
    let β := (volume.restrict Y).withDensity (fun y => ENNReal.ofReal ((k y)^m/k y))
    Integrable f η →
    (∀ r ∈ R, ∀ y ∈ Y, f (F (r,y)) = g y) →
    (∫ z, f z ∂η) = (1/((m:ℝ)+2)) • (∫ y, g y ∂β) := by
  intro R Y k F V η β hi h
  let ρ := (volume.restrict R).withDensity (fun r => ENNReal.ofReal (r^(m+1)))
  have hMP : MeasurePreserving F (ρ.prod β) η :=
    manuscript_latitude_weighted_plane_measure m
  have hR : ∀ᵐ r ∂ρ, r ∈ R :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hY : ∀ᵐ y ∂β, y ∈ Y :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hR₁ : ∀ᵐ z ∂ρ.prod β, z.1 ∈ R :=
    (Measure.quasiMeasurePreserving_fst (μ := ρ) (ν := β)).ae hR
  have hY₁ : ∀ᵐ z ∂ρ.prod β, z.2 ∈ Y :=
    (Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := β)).ae hY
  have hEq : (fun z : ℝ × ℝ => f (F z)) =ᵐ[ρ.prod β] fun z => g z.2 := by
    filter_upwards [hR₁,hY₁] with z hz₁ hz₂
    exact h z.1 hz₁ z.2 hz₂
  have hg : AEStronglyMeasurable f (Measure.map F (ρ.prod β)) := by
    rw [hMP.map_eq]
    exact hi.aestronglyMeasurable
  have hMass : ρ.real univ = 1/((m:ℝ)+2) := (latitudeRadialMass m).2
  calc
    _ = ∫ z, f z ∂Measure.map F (ρ.prod β) := by rw [hMP.map_eq]
    _ = ∫ z, f (F z) ∂(ρ.prod β) := integral_map hMP.measurable.aemeasurable hg
    _ = ∫ z, g z.2 ∂(ρ.prod β) := integral_congr_ae hEq
    _ = _ := by rw [integral_fun_snd,hMass]

/-- The true angular latitude measure is finite, including the
inverse-square-root endpoint singularity when m=0. This is deduced
from the exact measured chart and the strictly positive radial mass. -/
public theorem manuscript_latitude_angular_measure_finite (m : ℕ) :
    let Y := Ioo (-1:ℝ) 1
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let β := (volume.restrict Y).withDensity (fun y => ENNReal.ofReal ((k y)^m/k y))
    IsFiniteMeasure β := by
  intro Y k β
  let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
  let η := (volume.restrict V).withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (z.2^m))
  let R := Ioo (0:ℝ) 1
  let ρ := (volume.restrict R).withDensity (fun r : ℝ => ENNReal.ofReal (r^(m+1)))
  let F := fun z : ℝ × ℝ => (z.1*z.2,z.1*k z.2)
  let _ : IsFiniteMeasure η := latitudePhysicalSectorFinite m
  have hMP : MeasurePreserving F (ρ.prod β) η := manuscript_latitude_weighted_plane_measure m
  have hMass : ρ univ = ENNReal.ofReal (1/((m:ℝ)+2)) :=
    (latitudeRadialMass m).1
  have hR : ρ univ ≠ 0 := by
    rw [hMass,← pos_iff_ne_zero,ENNReal.ofReal_pos]
    exact div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_two)
  have hUniv : ρ univ*β univ = η univ := by
    rw [← Measure.prod_prod,Set.univ_prod_univ,← hMP.map_eq,
      Measure.map_apply hMP.measurable MeasurableSet.univ,preimage_univ]
  refine ⟨lt_top_iff_ne_top.mpr ?_⟩
  intro ht
  rw [ht,ENNReal.mul_top hR] at hUniv
  exact (measure_ne_top η univ) hUniv.symm

end TuranConvex
