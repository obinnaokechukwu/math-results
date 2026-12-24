module
public import TuranConvex.ManuscriptRealTuranAdmissible
import all TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set
open scoped Pointwise ComplexConjugate

namespace TuranConvex

public theorem manuscript_original_real_admissible_linear_transport
    {d : ℕ} (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ManuscriptRealTuranAdmissible K f) :
    ManuscriptRealTuranAdmissible (L '' K) (fun x => f (L.symm x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let g := fun x : E => f (L.symm x)
  obtain ⟨hC,hPD,h0,hSupp⟩ := hf
  have hPD' : ManuscriptRealPositiveDefinite g := by
    intro n x c
    have H := hPD n (fun i => L.symm (x i)) c
    simpa only [g,map_sub] using H
  have hg0 : g 0 = 1 := by
    change f (L.symm 0) = 1
    rw [map_zero,h0]
  have hgS : Function.support g ⊆ (2 : ℝ) • (L '' K) := by
    intro x hx
    have hpre : L.symm x ∈ Function.support f := hx
    obtain ⟨y,hy,hxy⟩ := hSupp hpre
    refine ⟨L y,⟨y,hy,rfl⟩,?_⟩
    have H := congrArg L hxy
    simpa only [map_smul,L.apply_symm_apply] using H
  exact ⟨hC.comp L.symm.continuous,hPD',hg0,hgS⟩

end TuranConvex
