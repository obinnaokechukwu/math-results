module
public import TuranConvex.ManuscriptPwsOrientedOrthonormalChart
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_directional_transverse_product_geometry
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1) :
    ∃ B : (ℝ × (Fin d → ℝ)) ≃ᵐ (EuclideanSpace ℝ (Fin (d+1))),
      MeasurePreserving B volume volume ∧ Continuous B ∧
      (∀ p : ℝ × (Fin d → ℝ), inner ℝ e (B p) = p.1) ∧
      ∀ (p : ℝ × (Fin d → ℝ)) (j : Fin d), |p.2 j| ≤ ‖B p‖ := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let Y := ℝ × (Fin d → ℝ)
  let i : Fin (d+1) := 0
  obtain ⟨b, _, hCoord, hVol⟩ := manuscript_pws_exists_oriented_orthonormal_chart e he
  let A := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i
  let C := b.measurableEquiv.trans (TuranLiteralPoisson.poissonCoordinates (d+1))
  let B := (C.trans A).symm
  let J (p : Y) : Fin (d+1) → ℝ := @Fin.insertNth d (fun _ : Fin (d+1) => ℝ) i p.1 p.2
  have hA : MeasurePreserving A volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i
  have hC : MeasurePreserving C volume volume := hVol
  have hJ : Continuous J := by
    change Continuous (fun p : Y => @Fin.insertNth d (fun _ : Fin (d+1) => ℝ) i p.1 p.2)
    exact Continuous.finInsertNth (A := fun _ : Fin (d+1) => ℝ) i
      (f := fun p : Y => p.1) (g := fun p : Y => p.2) continuous_fst continuous_snd
  have hBc : Continuous B := by
    change Continuous (fun p : Y => b.repr.symm (WithLp.toLp 2 (J p)))
    exact b.repr.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp hJ)
  refine ⟨B, MeasurePreserving.symm (C.trans A) (hA.comp hC), hBc, ?_, ?_⟩
  · intro p
    rw [← hCoord (B p)]
    have h := congrArg Prod.fst ((C.trans A).apply_symm_apply p)
    change b.repr (B p) 0 = p.1 at h
    exact h
  · intro p j
    have hrepr : b.repr (B p) = (WithLp.toLp 2 (J p) : E) := by
      change b.repr (b.repr.symm (WithLp.toLp 2 (J p))) = _
      exact b.repr.apply_symm_apply _
    have hxy : (b.repr (B p)) (i.succAbove j) = p.2 j := by
      rw [hrepr]
      change J p (i.succAbove j) = _
      exact @Fin.insertNth_apply_succAbove d (fun _ : Fin (d+1) => ℝ) i p.1 p.2 j
    calc
      |p.2 j| = ‖(b.repr (B p)) (i.succAbove j)‖ :=
        ((Real.norm_eq_abs _).trans (congrArg abs hxy)).symm
      _ ≤ ‖b.repr (B p)‖ := PiLp.norm_apply_le _ _
      _ = ‖B p‖ := b.repr.norm_map (B p)

end TuranConvex
