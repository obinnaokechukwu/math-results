module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.ManuscriptActualFourfoldOvalSupportArea

public section

namespace TuranPublished
open Set Metric MeasureTheory
public theorem manuscript_actual_fourfold_oval_support_area
    (s : ℝ) (hs : |s|<1/15) :
    let h := fun t : ℝ => 1+s*Real.cos (4*t)
    let hp := fun t : ℝ => -4*s*Real.sin (4*t)
    let hpp := fun t : ℝ => -16*s*Real.cos (4*t)
    let K := {z : ℝ×ℝ | ∀ φ : ℝ, z.1*Real.cos φ+z.2*Real.sin φ≤h φ}
    (∀ t : ℝ, HasDerivAt h (hp t) t) ∧
      (∀ t : ℝ, HasDerivAt hp (hpp t) t) ∧
      (∀ t : ℝ, 0<h t+hpp t) ∧
      IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      (∀ z∈K, -z∈K) ∧
      (∀ t : ℝ, sSup ((fun z : ℝ×ℝ => z.1*Real.cos t+z.2*Real.sin t) '' K)=h t) ∧
      (volume : Measure (ℝ×ℝ)).real K=Real.pi*(1-15*s^2/2) := by
  exact TuranConvex.manuscript_actual_fourfold_oval_support_area s hs
end TuranPublished
