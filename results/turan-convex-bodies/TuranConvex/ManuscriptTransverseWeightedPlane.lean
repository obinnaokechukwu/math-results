module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.MeasurableSpace.Prod

open Set MeasureTheory
open scoped ENNReal NNReal

namespace TuranConvex

/-- The literal positive transverse-radius Haar density seen in actual
two-dimensional Lebesgue coordinates. This also transports the
integrability needed for the next genuine chart change. -/
public theorem manuscript_transverse_weighted_plane (m : ℕ) (f : ℝ × ℝ → ℂ) :
    let R := Ioi (0:ℝ)
    let H := fun z : ℝ × R => f (z.1,z.2.val)
    let J := fun z : ℝ × ℝ => z.2^m • f z
    let V := (univ : Set ℝ) ×ˢ R
    let ρ := (volume : Measure ℝ).prod (Measure.volumeIoiPow m)
    (Integrable H ρ ↔ IntegrableOn J V) ∧
    (∫ z, H z ∂ρ) = ∫ z in V, J z := by
  intro R H J V ρ
  let ν : Measure ℝ := volume
  let μR : Measure R := ν.comap Subtype.val
  let μ0 : Measure (ℝ × R) := ν.prod μR
  let w : ℝ × R → ℝ≥0 := fun z => Real.toNNReal (z.2.val^m)
  have hw : Measurable w :=
    ((measurable_subtypeVal.comp measurable_snd).pow_const m).real_toNNReal
  have hDen : ρ = μ0.withDensity (fun z => (w z : ℝ≥0∞)) := by
    have hW : Measurable (fun r : R => ENNReal.ofReal (r.val^m)) :=
      (measurable_subtypeVal.pow_const m).ennreal_ofReal
    exact prod_withDensity_right (μ := ν) (ν := μR) hW
  have hMeasR : MeasurableSet R := measurableSet_Ioi
  let L : ℝ × R → ℝ × ℝ := Prod.map id Subtype.val
  have hSub : MeasurePreserving (Subtype.val : R → ℝ) μR (ν.restrict R) :=
    ⟨measurable_subtypeVal,map_comap_subtypeVal hMeasR ν⟩
  have hL : MeasurePreserving L μ0 ((volume : Measure (ℝ × ℝ)).restrict V) := by
    have hP := (MeasurePreserving.id ν).prod hSub
    have hM : ν.prod (ν.restrict R) = (ν.prod ν).restrict V := by
      rw [← Measure.prod_restrict,Measure.restrict_univ]
    exact hM ▸ hP
  have he : MeasurableEmbedding L :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal hMeasR)
  have hEq : (fun z => w z • H z) = J ∘ L := by
    funext z
    change Real.toNNReal (z.2.val^m) • f (z.1,z.2.val) =
      (z.2.val^m) • f (z.1,z.2.val)
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg z.2.property.out.le _)]
  constructor
  · rw [hDen,integrable_withDensity_iff_integrable_smul hw,hEq]
    exact hL.integrable_comp_emb he
  · rw [hDen,integral_withDensity_eq_integral_smul hw,hEq]
    exact hL.integral_comp he J

end TuranConvex
