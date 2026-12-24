module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Sequences
import TuranConvex.ManuscriptBoasKacCountableCoordinateCompact
import TuranConvex.ManuscriptBoasKacActualConvexTailCommonLimit
import TuranConvex.ManuscriptBoasKacConvexTailCoordinatePreservation

open Filter
open scoped Topology

namespace TuranConvex

public theorem manuscript_boaskac_countable_fourier_modulus_limit_from_bounded_vectors
    {E ι : Type*} [Countable ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℕ → E)
    (hPar : ∀ x y : E, ‖x+y‖^2 + ‖x-y‖^2 = 2 * (‖x‖^2 + ‖y‖^2))
    (R : ℝ) (hR : ∀ n, ‖p n‖ ≤ R)
    (L : ι → (E →L[ℝ] ℂ)) (W : ι → ℝ)
    (hW : ∀ i, Tendsto (fun n => ‖L i (p n)‖^2) atTop (𝓝 (W i))) :
    ∃ x : E, ∀ i, ‖L i x‖^2 = W i := by
  have hCoordBound (n : ℕ) (i : ι) : ‖L i (p n)‖ ≤ ‖L i‖ * R :=
    ((L i).le_opNorm (p n)).trans (mul_le_mul_of_nonneg_left (hR n) (norm_nonneg _))
  obtain ⟨c,σ,hσ,hc⟩ :=
    manuscript_boaskac_countable_complex_coordinate_subsequence (fun n i => L i (p n))
      (fun i => ‖L i‖ * R) hCoordBound
  obtain ⟨x,hx⟩ := manuscript_boaskac_tail_hulls_have_common_strong_limit (p ∘ σ) hPar
    R (fun n => hR (σ n))
  have hEq (i : ι) : L i x = c i :=
    manuscript_boaskac_closed_convex_tail_limit_preserves_complex_coordinate
      (p ∘ σ) x hx (L i) (c i) (hc i)
  refine ⟨x,?_⟩
  intro i
  have hMaster : Tendsto (fun n => ‖L i (p (σ n))‖^2) atTop (𝓝 (W i)) :=
    (hW i).comp hσ.tendsto_atTop
  have hSub : Tendsto (fun n => ‖L i (p (σ n))‖^2) atTop (𝓝 (‖c i‖^2)) :=
    (hc i).norm.pow 2
  rw [hEq i]
  exact tendsto_nhds_unique hSub hMaster

end TuranConvex
