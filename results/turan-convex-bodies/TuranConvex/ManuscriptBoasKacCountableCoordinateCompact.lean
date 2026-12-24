module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Compactness.Compact

open Set Filter
open scoped Topology

namespace TuranConvex

public theorem manuscript_boaskac_countable_complex_coordinate_subsequence
    {ι : Type*} [Countable ι] (u : ℕ → ι → ℂ)
    (R : ι → ℝ) (hR : ∀ n i, ‖u n i‖ ≤ R i) :
    ∃ v : ι → ℂ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ i, Tendsto (fun n => u (σ n) i) atTop (𝓝 (v i)) := by
  let K : Set (ι → ℂ) := Set.pi Set.univ (fun i => Metric.closedBall (0 : ℂ) (R i))
  have hK : IsCompact K := isCompact_univ_pi fun i => isCompact_closedBall _ _
  have hu (n : ℕ) : u n ∈ K := by
    intro i _
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hR n i)
  obtain ⟨v,_,σ,hσ,hlim⟩ := hK.isSeqCompact hu
  exact ⟨v,σ,hσ,fun i => tendsto_pi_nhds.1 hlim i⟩

end TuranConvex
