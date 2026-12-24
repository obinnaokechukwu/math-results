module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory

namespace TuranConvex

public theorem manuscript_pi_integral_zero_of_oriented_slices
    {d : ℕ} (e : Fin (d+1)) (F : (Fin (d+1) → ℝ) → ℂ)
    (hF : Integrable F)
    (hSlice : ∀ y : Fin d → ℝ, (∫ s : ℝ, F (e.insertNth s y)) = 0) :
    (∫ x, F x) = 0 := by
  let A := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) e
  have hA := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) e).symm
  have hF' : Integrable (F ∘ A.symm) := (hA.integrable_comp_emb A.symm.measurableEmbedding).2 hF
  calc
    _ = ∫ p : ℝ × (Fin d → ℝ), (F ∘ A.symm) p := (hA.integral_comp' F).symm
    _ = ∫ y : Fin d → ℝ, ∫ s : ℝ, (F ∘ A.symm) (s, y) :=
      integral_prod_symm _ hF'
    _ = 0 := by
      have H (y : Fin d → ℝ) : (∫ s : ℝ, (F ∘ A.symm) (s, y)) = 0 := by
        change (∫ s : ℝ, F (e.insertNth s y)) = 0
        exact hSlice y
      simp only [H, integral_zero]

end TuranConvex
