module
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TuranConvex.CompareShapeVariationFixedUnitConeBoundary

public section
open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace TuranConvex

/-- Prove the normalization against the literal exposed body of stock toSphere.
No alternative sphere-law declaration is introduced. -/
theorem compareShapeVariation_manuscriptUnitConeBinding_expandedSphereBody
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 0 < Module.finrank ℝ E)
    (A : Set (sphere (0:E) 1)) (hA : MeasurableSet A) :
    let η : Measure (sphere (0:E) 1) :=
      Module.finrank ℝ E •
        ((μ.comap (Subtype.val ∘ (homeomorphUnitSphereProd E).symm)).restrict
          (univ ×ˢ Iio (⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0:ℝ)))).fst
    μ {x : E | ∃ θ ∈ A, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ x = r • (θ:E)} =
      μ (closedBall (0:E) 1) * ((η univ)⁻¹ • η) A := by
  let d := Module.finrank ℝ E
  let b := μ (closedBall (0:E) 1)
  let e := homeomorphUnitSphereProd E
  let k : sphere (0:E) 1 × Ioi (0:ℝ) → E := Subtype.val ∘ e.symm
  let D : Set (sphere (0:E) 1 × Ioi (0:ℝ)) :=
    univ ×ˢ Iio (⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0:ℝ))
  let raw := ((μ.comap k).restrict D).fst
  let η : Measure (sphere (0:E) 1) := d • raw
  let cone := fun S : Set (sphere (0:E) 1) =>
    {x : E | ∃ θ ∈ S, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ x = r • (θ:E)}
  change μ (cone A) = b * ((η univ)⁻¹ • η) A
  have hk : MeasurableEmbedding k :=
    (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0:E)).compl).comp
      (Homeomorph.measurableEmbedding e.symm)
  have hkval (p : sphere (0:E) 1 × Ioi (0:ℝ)) : k p = p.2.val • p.1.val :=
    by simp only [k,e,Function.comp_apply,homeomorphUnitSphereProd_symm_apply_coe]
  have hRaw (S : Set (sphere (0:E) 1)) (hS : MeasurableSet S) :
      raw S = μ (Ioo (0:ℝ) 1 • ((↑) '' S) : Set E) := by
    change ((μ.comap k).restrict D).fst S = _
    rw [Measure.fst_apply hS, Measure.restrict_apply (measurable_fst hS), hk.comap_apply]
    congr 1
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      change (p.1 ∈ S ∧ True ∧ p.2.val < 1) at hp
      exact ⟨p.2.val,⟨p.2.property,hp.2.2⟩,(p.1:E),⟨p.1,hp.1,rfl⟩,(hkval p).symm⟩
    · rintro ⟨r,hr,y,⟨ω,hω,rfl⟩,rfl⟩
      let p : sphere (0:E) 1 × Ioi (0:ℝ) := (ω,⟨r,hr.1⟩)
      refine ⟨p,?_,hkval p⟩
      change ω ∈ S ∧ True ∧ r < 1
      exact ⟨hω,trivial,hr.2⟩
  have : Nontrivial E := Module.finrank_pos_iff.mp hd
  have hRawUniv : raw univ = b := by
    rw [hRaw univ MeasurableSet.univ, image_univ, Subtype.range_coe,
      Ioo_smul_sphere_zero (a := (0:ℝ)) (b := (1:ℝ)) (r := (1:ℝ)) le_rfl one_pos,
      one_mul, zero_mul, closedBall_zero, measure_sdiff_null (measure_singleton (0:E))]
    exact (Measure.addHaar_unitClosedBall_eq_addHaar_unitBall μ).symm
  have hb0 : b ≠ 0 := by
    change μ (closedBall (0:E) 1) ≠ 0
    rw [Measure.addHaar_unitClosedBall_eq_addHaar_unitBall μ]
    exact (measure_ball_pos μ (0:E) zero_lt_one).ne'
  have hbtop : b ≠ ∞ := measure_closedBall_lt_top.ne
  have hd0 : (d:ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hp0 : (d:ℝ≥0∞)*b ≠ 0 := mul_ne_zero hd0 hb0
  have hptop : (d:ℝ≥0∞)*b ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hbtop
  have hη (S : Set (sphere (0:E) 1)) : η S = (d:ℝ≥0∞) * raw S := by
    change (d • raw) S = _
    rw [smul_apply, nsmul_eq_mul]
  have hηA : η A = (d:ℝ≥0∞) * μ (cone A) := by
    rw [hη A, hRaw A hA]
    exact congrArg ((d:ℝ≥0∞) * ·) (compareShapeVariation_fixedUnitCone_closed_eq_open μ A).symm
  rw [smul_apply, smul_eq_mul, hηA, hη univ, hRawUniv]
  symm
  calc
    b * (((d:ℝ≥0∞)*b)⁻¹ * ((d:ℝ≥0∞)*μ (cone A))) =
        (((d:ℝ≥0∞)*b)⁻¹ * ((d:ℝ≥0∞)*b)) * μ (cone A) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hp0 hptop, one_mul]

end TuranConvex
