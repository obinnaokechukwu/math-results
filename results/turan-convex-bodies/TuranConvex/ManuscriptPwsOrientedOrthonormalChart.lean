module
public import Turan.Standalone.PoissonEuclideanCoordinates
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_pws_exists_oriented_orthonormal_chart
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (d+1)) ℝ (EuclideanSpace ℝ (Fin (d+1))),
      b 0 = e ∧
      (∀ x, b.repr x 0 = inner ℝ e x) ∧
      MeasurePreserving (b.measurableEquiv.trans
        (TuranLiteralPoisson.poissonCoordinates (d+1))) volume volume := by
  classical
  let I := Fin (d+1)
  let s : Set I := {0}
  let v : I → EuclideanSpace ℝ (Fin (d+1)) := fun _ => e
  let _ : Subsingleton s := by
    refine ⟨fun i j => Subtype.ext ?_⟩
    have hi : i.val = 0 := mem_singleton_iff.mp i.property
    have hj : j.val = 0 := mem_singleton_iff.mp j.property
    exact hi.trans hj.symm
  have hv : Orthonormal ℝ (s.domRestrict v) :=
    orthonormal_subsingleton_iff.mpr fun _ => he
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d+1))) = Fintype.card I := by
    simp [I]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  have he₀ : b 0 = e := hb 0 (mem_singleton 0)
  refine ⟨b, he₀, ?_, ?_⟩
  · intro x
    rw [b.repr_apply_apply, he₀]
  · exact (TuranLiteralPoisson.poissonCoordinates_measurePreserving (d+1)).comp
      b.measurePreserving_measurableEquiv

end TuranConvex
