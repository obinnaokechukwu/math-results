module
public import TuranConvex.ManuscriptBoasKacTransverseProductGeometry
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptBoasKacProjectionTransverseDCT
import TuranConvex.ManuscriptBoasKacProjectedLineSupport

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_actual_compact_projected_line_continuous_and_closed_support
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (h : ℝ) (hh : 0 < h)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hz : ∀ x, 2*h < |inner ℝ e x| → f x = 0) :
    ∃ B : (ℝ × (Fin d → ℝ)) ≃ᵐ (EuclideanSpace ℝ (Fin (d+1))),
      MeasurePreserving B volume volume ∧
      (∀ p : ℝ × (Fin d → ℝ), inner ℝ e (B p) = p.1) ∧
      let φ := fun s : ℝ => h • ∫ y : Fin d → ℝ, f (B (h*s,y))
      Continuous φ ∧ ∀ s, 2 ≤ |s| → φ s = 0 := by
  obtain ⟨B,hB,hBc,hB₀,hBt⟩ := manuscript_actual_directional_transverse_product_geometry e he
  obtain ⟨M,hM⟩ := hComp.exists_bound_of_continuous hf
  have hCompact : IsCompact (tsupport f) := hComp
  have hNormC : ContinuousOn (fun x : EuclideanSpace ℝ (Fin (d+1)) => ‖x‖) (tsupport f) :=
    continuous_norm.continuousOn
  obtain ⟨R,hR₀⟩ := hCompact.exists_bound_of_continuousOn hNormC
  have hR (x : EuclideanSpace ℝ (Fin (d+1))) (hx : x ∈ tsupport f) : ‖x‖ ≤ R := by
    simpa only [Real.norm_of_nonneg (norm_nonneg x)] using hR₀ x hx
  let S : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Icc (-R) R)
  have hSc : IsCompact S := isCompact_univ_pi (fun _ => isCompact_Icc)
  have H (r : ℝ) (y : Fin d → ℝ) (hy : y ∉ S) : f (B (r,y)) = 0 := by
    by_contra hne
    have hs : B (r,y) ∈ tsupport f :=
      subset_closure (Function.mem_support.mpr hne)
    have hnorm : ‖B (r,y)‖ ≤ R := hR _ hs
    apply hy
    exact Set.mem_pi.mpr (fun j _ => abs_le.mp ((hBt (r,y) j).trans hnorm))
  have hBase := manuscript_compact_transverse_integral_continuous volume S
    hSc.isClosed.measurableSet hSc.measure_lt_top.ne
    (fun p => f (B p)) (hf.comp hBc) M (fun r y => hM (B (r,y))) H
  have hScale : Continuous (fun s : ℝ => h * s) :=
    (continuous_id : Continuous (id : ℝ → ℝ)).const_mul h
  have hComp : Continuous (fun s : ℝ => ∫ y : Fin d → ℝ, f (B (h*s,y))) :=
    hBase.comp hScale
  have hP : Continuous (fun s : ℝ => h • ∫ y : Fin d → ℝ, f (B (h*s,y))) :=
    hComp.const_smul h
  refine ⟨B,hB,hB₀,hP,?_⟩
  exact manuscript_projected_line_zero_including_endpoints _ hP
    (fun s hs => manuscript_projected_line_zero_strict_outside e h hh f B hB₀ hz s hs)

end TuranConvex
