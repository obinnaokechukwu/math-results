module

public import TuranConvex.CreasedUpperTipAsymptotics
public import TuranConvex.CreasedSixTipFourier
public import TuranConvex.CreasedConditionalDensity
public import TuranConvex.RegularSubclassApproximation
import all TuranConvex.CreasedConditionalDensity
import all TuranConvex.CreasedSixTipFourier
import all TuranConvex.CreasedSections

import all TuranConvex.CreasedTipCutoffs

/-! # Unconditional generic strict Turán excess in dimension at least two -/

public section
open Filter
open scoped ContDiff Topology

namespace TuranConvex

/-- The certified polynomial crease construction has its literal bounded-window
Fourier model. All analytic estimates are supplied by the construction. -/
theorem allCreasedTipPhysicalWindows {d : ℕ} (hd : 2 ≤ d) :
    AllCreasedTipPhysicalWindows d := by
  classical
  intro K M ell k ε b v h κ a zLower zUpper hk hε hs
  let Φ := symmetricStripPolynomial ell k ε
  have hΦ : ContDiff ℝ ∞ Φ := (symmetricStripPolynomial_properties ell k hk ε hε).1
  obtain ⟨r,δ,g,hg⟩ := exists_creased_upper_tip_graphs Φ hΦ b v h κ a K zLower zUpper hs
  obtain ⟨ρ,hρ,_hρr,_hρδ,hUpper⟩ :=
    exists_creaseActualUpperTipAsymptotic hd Φ b v h κ a K zLower zUpper hs r δ g hg
  let p := creaseUpperTip b v h a zUpper
  let U (i : Fin 3) := Metric.ball (p i) ρ
  have hU (i : Fin 3) : IsOpen (U i) := Metric.isOpen_ball
  have hUi (i : Fin 3) : p i ∈ U i := Metric.mem_ball_self hρ
  obtain ⟨χ,χoff,hχ,_hχsep,_hχopp,hχoff,hχoffc,hTip,hPart⟩ :=
    exists_creased_tip_cutoffs b v h κ a K zLower zUpper hs U hU hUi
  let c := creaseUpperTipCoefficient Φ b v h κ a zUpper
  refine creased_boundedWindowModel_of_upper_tip_asymptotics ell k hk ε hε b v h κ a K
    zLower zUpper hs χ χoff c (fun i ↦ ⟨(hχ i).1.continuous,(hχ i).2.1⟩)
    hχoff hχoffc hTip hPart ?_
  intro i R hR
  obtain ⟨C,hC,hC'⟩ :=
    hUpper i (χ i) (hχ i).1 (hχ i).2.1 (hχ i).2.2.1
      ((hχ i).2.2.2.self_of_nhds) R hR
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  exact hC' L hL

/-- The normalized Turán volume formula is strict on an open dense subset
of origin-symmetric convex bodies in each dimension at least two. -/
theorem isOpen_dense_turanStrictLocus {d : ℕ} (hd : 2 ≤ d) :
    IsOpen (turanStrictLocus d) ∧ Dense (turanStrictLocus d) := by
  exact isOpen_dense_turanStrictLocus_of_creased_physical_windows hd
    (allCreasedTipPhysicalWindows hd)

/-- Strict Turán gain is Hausdorff dense among all symmetric bodies even
when the approximants are required to have an actual smooth positive-curvature
boundary, or are required to be actual symmetric V-polytopes. -/
theorem dense_strict_regular_subclasses {d : ℕ} (hd : 2 ≤ d) :
    Dense (turanStrictLocus d ∩ {K | HasPhysicalPositiveCurvatureBoundary K}) ∧
      Dense (turanStrictLocus d ∩ {K | IsSymmetricVPolytope K}) := by
  exact dense_strict_regular_subclasses_of_dense_turanStrictLocus hd
    (isOpen_dense_turanStrictLocus hd).2

end TuranConvex
