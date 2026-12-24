module
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Cauchy
import TuranConvex.ManuscriptBoasKacActualConvexTailChoices
import TuranConvex.ManuscriptBoasKacTailMidpointDistance
import TuranConvex.ManuscriptBoasKacTailEnergyCauchy

open Set Filter
open scoped Topology

namespace TuranConvex

public theorem manuscript_boaskac_tail_hulls_have_common_strong_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℕ → E)
    (hPar : ∀ x y : E, ‖x+y‖^2 + ‖x-y‖^2 = 2 * (‖x‖^2 + ‖y‖^2))
    (R : ℝ) (hR : ∀ n, ‖p n‖ ≤ R) :
    ∃ x : E, ∀ A : Set E, IsClosed A → Convex ℝ A →
      (∀ᶠ n in atTop, p n ∈ A) → x ∈ A := by
  let K := manuscript_boaskac_convex_tail p
  obtain ⟨v,hv,hMin,hNest,hInherit⟩ := manuscript_boaskac_choose_actual_tail_minimizers p hPar
  have hIn (n : ℕ) : p n ∈ K n :=
    subset_closure (subset_convexHull ℝ _ ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩)
  have hConv (n : ℕ) : Convex ℝ (K n) := (convex_convexHull ℝ _).closure
  have hClosed (n : ℕ) : IsClosed (K n) := isClosed_closure
  let e (n : ℕ) := ‖v n‖^2
  have hMono : Monotone e :=
    fun i j hij => pow_le_pow_left₀ (norm_nonneg _) (hMin i (v j) (hNest i j hij (hv j))) 2
  have hBdd : BddAbove (range e) := by
    refine ⟨R^2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) ((hMin n (p n) (hIn n)).trans (hR n)) 2
  have hDiff (i j : ℕ) (hij : i ≤ j) : ‖v i-v j‖^2 ≤ 2*(e j-e i) :=
    manuscript_boaskac_nested_minimizers_midpoint_distance_sq hPar (hConv i)
      (hv i) (hNest i j hij (hv j)) (hMin i)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete
    (manuscript_boaskac_bounded_monotone_energy_controls_cauchy v e hMono hBdd hDiff)
  have hStay (n : ℕ) : x ∈ K n :=
    (hClosed n).mem_of_tendsto hx (eventually_atTop.mpr
      ⟨n,fun j hj => hNest n j hj (hv j)⟩)
  refine ⟨x,?_⟩
  intro A hA hAC hp
  obtain ⟨n,hn⟩ := eventually_atTop.mp hp
  exact hInherit A hA hAC n hn (hStay n)

end TuranConvex
