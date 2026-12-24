module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import TuranConvex.CompareShapeVariationZonalKernelChordalBounds

public section
open MeasureTheory Set Metric Filter

namespace TuranConvex

/-- True normalized zonal-kernel concentration at a center. Invariance of
the cap mass is supplied by the separate physical sphere transport. -/
theorem compareShapeVariation_zonalKernel_capConcentration
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (σ : Measure (sphere (0:E) 1))
    [IsProbabilityMeasure σ] [Measure.IsOpenPosMeasure σ]
    (x : sphere (0:E) 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    let K := fun y : sphere (0:E) 1 => ((1+inner ℝ (x:E) (y:E))/2)^n
    let Z := ∫ y, K y ∂σ
    0 < Z ∧
      (∫ y in (ball x δ)ᶜ, K y ∂σ)/Z ≤
        ((1-δ^2/4)/(1-δ^2/16))^n / σ.real (ball x (δ/2)) := by
  let K := fun y : sphere (0:E) 1 => ((1+inner ℝ (x:E) (y:E))/2)^n
  let Z := ∫ y, K y ∂σ
  let A := ball x (δ/2)
  let O := (ball x δ)ᶜ
  let c := σ.real A
  let l : ℝ := 1-δ^2/16
  let u : ℝ := 1-δ^2/4
  change 0 < Z ∧ ((∫ y in O, K y ∂σ)/Z ≤ (u/l)^n/c)
  have hδsq : δ^2 ≤ 1 := pow_le_one₀ hδ.le hδ1.le
  have hl : 0 < l := by dsimp only [l]; linarith only [hδsq]
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hδsq]
  have hK : Continuous K :=
    ((continuous_const.add (continuous_const.inner continuous_subtypeVal)).div_const _).pow _
  let T := sphere (0:E) 1
  have : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hKi : Integrable K σ := hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace K)
  have hnonneg (y : sphere (0:E) 1) : 0 ≤ K y :=
    (compareShapeVariation_zonalKernel_chordalBounds x y δ hδ hδ1 n).1
  have hc : 0 < c := by
    change 0 < (σ A).toReal
    exact ENNReal.toReal_pos
      (isOpen_ball.measure_pos σ ⟨x,mem_ball_self (half_pos hδ)⟩).ne'
      (measure_ne_top σ A)
  have hlow : c*l^n ≤ Z := by
    calc
      _ = ∫ y in A, l^n ∂σ := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ y in A, K y ∂σ := by
        apply setIntegral_mono_on (integrable_const _).integrableOn hKi.integrableOn measurableSet_ball
        intro y hy
        have hy' : dist (x:E) (y:E) ≤ δ/2 := by
          have hy0 : dist y x < δ/2 := mem_ball.mp hy
          change dist (y:E) (x:E) < δ/2 at hy0
          rw [dist_comm] at hy0
          exact hy0.le
        exact (compareShapeVariation_zonalKernel_chordalBounds x y δ hδ hδ1 n).2.2.2 hy'
      _ ≤ Z := setIntegral_le_integral hKi (Filter.Eventually.of_forall hnonneg)
  have hUp : (∫ y in O, K y ∂σ) ≤ u^n := by
    calc
      _ ≤ ∫ y in O, u^n ∂σ := by
        apply setIntegral_mono_on hKi.integrableOn (integrable_const _).integrableOn measurableSet_ball.compl
        intro y hy
        have hy0 : ¬dist y x < δ := fun hh => hy (mem_ball.mpr hh)
        have hy' : δ ≤ dist (x:E) (y:E) := by
          change ¬dist (y:E) (x:E) < δ at hy0
          rw [dist_comm] at hy0
          exact le_of_not_gt hy0
        exact (compareShapeVariation_zonalKernel_chordalBounds x y δ hδ hδ1 n).2.2.1 hy'
      _ = σ.real O * u^n := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ u^n := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (measureReal_le_one (μ := σ) (s := O)) (pow_nonneg hu _)
  have hpos : 0 < c*l^n := mul_pos hc (pow_pos hl _)
  have hZ : 0 < Z := hpos.trans_le hlow
  refine ⟨hZ,?_⟩
  calc
    _ ≤ u^n/Z := div_le_div_of_nonneg_right hUp hZ.le
    _ ≤ u^n/(c*l^n) := div_le_div_of_nonneg_left (pow_nonneg hu _) hpos hlow
    _ = _ := by rw [div_mul_eq_div_div_swap,div_pow]

end TuranConvex
