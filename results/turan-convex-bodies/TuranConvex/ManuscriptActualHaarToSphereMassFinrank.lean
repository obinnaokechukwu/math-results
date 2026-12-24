module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Metric Set MeasureTheory
namespace TuranConvex

/-- Genuine unnormalized Haar-to-sphere mass in a real Hilbert space
depends only on dimension. In particular it gives one uniform
constant for all actual transverse unit spheres. -/
public theorem manuscript_actual_haar_toSphere_mass_finrank
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] :
    (volume : Measure W).toSphere.real univ =
      (Module.finrank ℝ W : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ W)))).real
          (ball 0 1) := by
  let B := stdOrthonormalBasis ℝ W
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
  let f : W ≃ₗᵢ[ℝ] V := B.repr
  have hf : MeasurePreserving f (volume : Measure W) (volume : Measure V) :=
    B.measurePreserving_repr
  have hB : f ⁻¹' (ball (0:V) 1)=ball (0:W) 1 := by
    ext x
    change f x ∈ ball (0:V) 1 ↔ x ∈ ball (0:W) 1
    simp only [mem_ball_zero_iff,f.norm_map]
  have hVolume : (volume : Measure W) (ball 0 1)=(volume : Measure V) (ball 0 1) := by
    rw [← hB,← Measure.map_apply hf.measurable isOpen_ball.measurableSet,hf.map_eq]
  rw [Measure.toSphere_real_apply_univ]
  exact congrArg (fun a : ℝ => (Module.finrank ℝ W : ℝ)*a)
    (congrArg ENNReal.toReal hVolume)

end TuranConvex
