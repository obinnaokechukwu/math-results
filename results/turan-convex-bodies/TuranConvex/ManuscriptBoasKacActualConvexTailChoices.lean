module
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Cauchy
import TuranConvex.ManuscriptBanachMidpointMinimizer

open Set

namespace TuranConvex

@[expose] public def manuscript_boaskac_convex_tail {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (u : ℕ → E) (N : ℕ) : Set E :=
  closure (convexHull ℝ (u '' Ici N))

public theorem manuscript_boaskac_choose_actual_tail_minimizers
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℕ → E)
    (hPar : ∀ x y : E, ‖x+y‖^2 + ‖x-y‖^2 = 2 * (‖x‖^2 + ‖y‖^2)) :
    ∃ v : ℕ → E,
      (∀ n, v n ∈ manuscript_boaskac_convex_tail p n) ∧
      (∀ n x, x ∈ manuscript_boaskac_convex_tail p n → ‖v n‖ ≤ ‖x‖) ∧
      (∀ i j, i ≤ j → manuscript_boaskac_convex_tail p j ⊆ manuscript_boaskac_convex_tail p i) ∧
      (∀ (A : Set E), IsClosed A → Convex ℝ A → ∀ n,
        (∀ j, n ≤ j → p j ∈ A) → manuscript_boaskac_convex_tail p n ⊆ A) := by
  let K := manuscript_boaskac_convex_tail p
  have hIn (n : ℕ) : p n ∈ K n :=
    subset_closure (subset_convexHull ℝ _ ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩)
  have hClosed (n : ℕ) : IsClosed (K n) := isClosed_closure
  have hConv (n : ℕ) : Convex ℝ (K n) := (convex_convexHull ℝ _).closure
  have hex (n : ℕ) : ∃ x ∈ K n, ∀ y ∈ K n, ‖x‖ ≤ ‖y‖ := by
    let _ : Nonempty (K n) := ⟨⟨p n,hIn n⟩⟩
    obtain ⟨x,hx,hMin⟩ := manuscript_exists_norm_eq_iInf_of_complete_convex_of_parallelogram
      hPar ⟨p n,hIn n⟩ (hClosed n).isComplete (hConv n) (0 : E)
    refine ⟨x,hx,?_⟩
    intro y hy
    have hB : BddBelow (range fun w : K n => ‖(0 : E) - w‖) := by
      refine ⟨0, ?_⟩
      intro z hz
      obtain ⟨w, hw⟩ := hz
      exact hw ▸ norm_nonneg ((0 : E) - (w : E))
    have H : ‖(0 : E) - x‖ ≤ ‖(0 : E) - y‖ :=
      hMin.trans_le (ciInf_le hB (⟨y,hy⟩ : K n))
    simpa only [zero_sub,norm_neg] using H
  choose v hv hmin using hex
  refine ⟨v,hv,hmin,?_,?_⟩
  · intro i j hij
    exact closure_mono (convexHull_mono (image_mono (Ici_subset_Ici.mpr hij)))
  · intro A hA hAC n hpn
    have hSub : p '' Ici n ⊆ A := by
      rintro _ ⟨j,hj,rfl⟩
      exact hpn j hj
    exact closure_minimal (convexHull_min hSub hAC) hA

end TuranConvex
