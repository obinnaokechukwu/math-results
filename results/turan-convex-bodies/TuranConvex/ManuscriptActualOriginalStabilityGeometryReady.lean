module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalGlobalOmegaL2AndMass
import TuranConvex.ManuscriptActualOriginalBodyVolumePositive

open MeasureTheory Set Metric

namespace TuranConvex

@[expose] public noncomputable def manuscriptStabilityKappa (d : ℕ) : ℝ :=
  ((2*Real.pi)^(d+1))⁻¹

@[expose] public noncomputable def manuscriptStabilityBallVolume (d : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real (closedBall 0 1)

@[expose] public noncomputable def manuscriptStabilitySupportValue {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (y : EuclideanSpace ℝ (Fin (d+1))) : ℝ :=
  sSup ((fun z => inner ℝ z y) '' K)

@[expose] public noncomputable def manuscriptStabilityPolarMass {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d+1)))) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real {y | manuscriptStabilitySupportValue K y ≤ 1}
    / manuscriptStabilityBallVolume d ^ 2

@[expose] public noncomputable def manuscriptStabilityOmega {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (ξ : EuclideanSpace ℝ (Fin (d+1))) : ℝ :=
  ‖Complex.ofReal (manuscriptStabilityBallVolume d)⁻¹ *
    compareShapeVariation_manuscriptLiteralFourier
      ((closedBall 0 1).indicator (fun _ => (1 : ℂ)))
      (manuscriptStabilitySupportValue K ξ • EuclideanSpace.basisFun (Fin (d+1)) ℝ 0)‖

public structure ManuscriptStabilityGeometryReady {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d+1)))) : Prop where
  kappa_pos : 0 < manuscriptStabilityKappa d
  body_volume_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K
  polar_mass_nonneg : 0 ≤ manuscriptStabilityPolarMass K
  omega_square : MemLp (manuscriptStabilityOmega K) 2 volume
  omega_mass : manuscriptStabilityKappa d *
    (∫ x, (manuscriptStabilityOmega K x)^2) = manuscriptStabilityPolarMass K

public theorem manuscript_actual_original_stability_geometry_ready
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hEven : ∀ x ∈ K, -x ∈ K) (hInt : (interior K).Nonempty) :
    ManuscriptStabilityGeometryReady K := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ : Measure E := volume
  have hκ : 0 < manuscriptStabilityKappa d :=
    inv_pos.mpr (pow_pos (mul_pos zero_lt_two Real.pi_pos) _)
  have hV : 0 < μ.real K := manuscript_actual_original_body_volume_positive K hK hInt
  have hm : 0 ≤ manuscriptStabilityPolarMass K := div_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have H := manuscript_actual_original_global_Omega_L2_and_mass K hK hConv hEven hInt
  exact ⟨hκ,hV,hm,H.2.1,H.2.2⟩

end TuranConvex
