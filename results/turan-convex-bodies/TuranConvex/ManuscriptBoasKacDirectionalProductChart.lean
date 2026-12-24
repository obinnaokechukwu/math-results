module
public import TuranConvex.ManuscriptPwsOrientedOrthonormalChart
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_directional_product_chart
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1) :
    ∃ B : (ℝ × (Fin d → ℝ)) ≃ᵐ (EuclideanSpace ℝ (Fin (d+1))),
      MeasurePreserving B volume volume ∧
      ∀ p : ℝ × (Fin d → ℝ), inner ℝ e (B p) = p.1 := by
  obtain ⟨b, _, hCoord, hVol⟩ := manuscript_pws_exists_oriented_orthonormal_chart e he
  let A := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) (0 : Fin (d+1))
  let C := b.measurableEquiv.trans (TuranLiteralPoisson.poissonCoordinates (d+1))
  let B := (C.trans A).symm
  have hA : MeasurePreserving A volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) (0 : Fin (d+1))
  have hC : MeasurePreserving C volume volume := hVol
  refine ⟨B, (hA.comp hC).symm (C.trans A), ?_⟩
  intro p
  rw [← hCoord (B p)]
  have h := congrArg Prod.fst ((C.trans A).apply_symm_apply p)
  change b.repr (B p) 0 = p.1 at h
  exact h

end TuranConvex
