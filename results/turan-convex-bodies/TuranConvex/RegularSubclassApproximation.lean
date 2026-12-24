module

public import TuranConvex.PhysicalPositiveBoundary
public import TuranConvex.StripPolynomialOrientedLevel
public import TuranConvex.SymmetricVPolytope
import all TuranConvex.SymmetricVPolytope

/-! # Approximation by actual regular boundaries, and strict subclass density -/

public section

open scoped ContDiff RealInnerProductSpace

namespace TuranConvex

/-- Actual symmetric bodies with smooth positive-curvature boundary approximate
every actual symmetric body in the true Hausdorff distance. -/
theorem exists_symmetric_positiveCurvature_approximation {d : ℕ}
    (hd : 2 ≤ d) (L : SymmetricBody d) {r : ℝ} (hr : 0 < r) :
    ∃ K : SymmetricBody d, StrictConvex ℝ (K.1 : Set (Ambient d)) ∧
      HasPhysicalPositiveCurvatureBoundary K ∧ dist K L < r := by
  obtain ⟨R₀,hR₀⟩ := L.1.isCompact.bddAbove_image
    (continuous_norm.continuousOn :
      ContinuousOn (fun x : Ambient d ↦ ‖x‖) (L.1 : Set (Ambient d)))
  let R := max 1 R₀
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hRbound (w : Ambient d) (hw : w ∈ (L.1 : Set (Ambient d))) : ‖w‖ ≤ R :=
    (hR₀ (Set.mem_image_of_mem _ hw)).trans (le_max_right _ _)
  let η := min (1/2 : ℝ) ((r/2) / R)
  have hη : 0 < η := lt_min (by norm_num) (div_pos (half_pos hr) hR)
  have hη₁ : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hηR : η * R ≤ r/2 :=
    (le_div_iff₀ hR).mp (min_le_right _ _)
  obtain ⟨M,ell,k,ε,μ,K,hk,hε,_,_,_,hK,_,_,_,_,hFront,hconv,hHaus⟩ :=
    exists_symmetric_strip_polynomial_approximation hd L η hη hη₁
  have hReal : HasPhysicalPositiveCurvatureBoundary K :=
    hasPhysicalPositiveCurvatureBoundary_of_oriented_level K
      (symmetricStripPolynomial_oriented_level_witness K ell k hk ε hε hK hFront)
  exact ⟨K,hconv,hReal,((hHaus R hR.le hRbound).trans hηR).trans_lt (half_lt_self hr)⟩

/-- Conditional final density transfer; the genuine ambient strict density
hypothesis is the missing creased Fourier conclusion, not a chart premise. -/
theorem dense_strict_regular_subclasses_of_dense_turanStrictLocus {d : ℕ}
    (hd : 2 ≤ d) (hStrict : Dense (turanStrictLocus d)) :
    Dense (turanStrictLocus d ∩ {K | HasPhysicalPositiveCurvatureBoundary K}) ∧
      Dense (turanStrictLocus d ∩ {K | IsSymmetricVPolytope K}) := by
  have hOpen : IsOpen (turanStrictLocus d) := isOpen_turan_strict_locus d
  have transfer (C : Set (SymmetricBody d))
      (hC : ∀ (L : SymmetricBody d) (r : ℝ), 0 < r →
        ∃ K ∈ C, dist K L < r) : Dense (turanStrictLocus d ∩ C) := by
    apply Metric.dense_iff.mpr
    intro L r hr
    obtain ⟨Q,hQL,hQs⟩ := Metric.dense_iff.mp hStrict L (r/2) (half_pos hr)
    obtain ⟨ρ,hρ,hBall⟩ := Metric.isOpen_iff.mp hOpen Q hQs
    obtain ⟨K,hKC,hKQ⟩ := hC Q (min (r/2) ρ) (lt_min (half_pos hr) hρ)
    refine ⟨K,?_,?_,hKC⟩
    · apply Metric.mem_ball.mpr
      calc
        dist K L ≤ dist K Q + dist Q L := dist_triangle _ _ _
        _ < r/2 + r/2 :=
          add_lt_add (hKQ.trans_le (min_le_left _ _)) (Metric.mem_ball.mp hQL)
        _ = r := by ring
    · exact hBall (Metric.mem_ball.mpr (hKQ.trans_le (min_le_right _ _)))
  constructor
  · apply transfer
    intro L r hr
    obtain ⟨K,_,hK,hKL⟩ := exists_symmetric_positiveCurvature_approximation hd L hr
    exact ⟨K,hK,hKL⟩
  · apply transfer
    intro L r hr
    obtain ⟨K,hK,_,hKL⟩ := exists_inner_symmetricVPolytope L hr
    exact ⟨K,hK,hKL⟩

end TuranConvex
