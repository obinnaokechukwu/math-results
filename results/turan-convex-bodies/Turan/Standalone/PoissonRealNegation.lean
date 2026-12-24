module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set

namespace TuranLiteralPoisson

public theorem real_integral_split_by_negation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E)
    (hp : IntegrableOn f (Ioi 0)) (hn : IntegrableOn (fun x : ℝ => f (-x)) (Ioi 0)) :
    Integrable f ∧
      (∫ x, f x) = (∫ x in Ioi (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f (-x) := by
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
    ext x
    change (0 < -x) ↔ x < 0
    exact neg_pos
  have hneg : MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) volume := by
    refine ⟨continuous_neg.measurable, ?_⟩
    simpa only [neg_one_mul, abs_neg, abs_one, ENNReal.ofReal_one, one_smul] using
      (Real.smul_map_volume_mul_left (a := -1) (neg_ne_zero.mpr one_ne_zero))
  have hrev : MeasurePreserving (fun x : ℝ => -x)
      (volume.restrict (Iio 0)) (volume.restrict (Ioi 0)) := by
    simpa only [hpre] using
      hneg.restrict_preimage
        (s := Ioi 0) measurableSet_Ioi
  let e := (Homeomorph.neg ℝ).toMeasurableEquiv
  have hmap : MeasurePreserving (fun x : ℝ => -x)
      (volume.restrict (Ioi 0)) (volume.restrict (Iio 0)) :=
    MeasurePreserving.symm e hrev
  have hemb : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).measurableEmbedding
  have hnegI : IntegrableOn f (Iio 0) := (hmap.integrable_comp_emb hemb).mp hn
  have hpoint : (volume : Measure ℝ) {(0 : ℝ)} = 0 := measure_singleton 0
  have hn' : IntegrableOn f (Iic 0) :=
    hnegI.congr_set_ae (Iio_ae_eq_Iic' hpoint).symm
  have hfull : Integrable f := by
    simpa only [← compl_Ioi, union_compl_self, integrableOn_univ] using hp.union hn'
  refine ⟨hfull, ?_⟩
  calc
    (∫ x, f x) = (∫ x in Ioi (0 : ℝ), f x) + ∫ x in Iic (0 : ℝ), f x := by
      simpa only [compl_Ioi] using
        (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hfull).symm
    _ = _ := by rw [integral_Iic_eq_integral_Iio, ← hmap.integral_comp hemb f]
end TuranLiteralPoisson
