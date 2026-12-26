module
public import SharpSparseBases.AlgorithmMachineRoundFeedbackSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RoundFeedbackKernel
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource ClearedRound
open Turing ConditionalTM2
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem canonical_nodup (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hn:∀i,(order i).Nodup):
    (GreedyBox.canonicalOrder (R:=R) (N:=N) order).Nodup:=by
  let l:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
  have he:l.toFinset=Finset.univ:=by ext x;simp [l,canonical_complete order ho x]
  have hlen:l.length=Fintype.card (Recount.Label R N Z):=by
    rw [canonical_length,axisSizes_list]
    simp [Recount.Label,Fintype.card_sigma,List.sum_ofFn,order_length_card order ho hn]
  have hc:l.toFinset.card=l.length:=by rw [he,Finset.card_univ,hlen]
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp hc


theorem retained_incidence_exact (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)):
    ∀c x,x∈ThinScan.sourceRetained inc c↔x∈orderedThin inc c:=by
  intro c x;rw [←ThinScan.sourceRetained_finset inc c,List.mem_toFinset]
theorem actual_source_facts (order:∀i,List (Z i)) (ho:∀i z,z∈order i)
    (seed:∀i,Z i) (hN:0<N) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hE:∀c,(inc c).toFinset.Nonempty) (costMid:Fin d→ℚ) (costLast:ℚ)
    (r:Finset (Fin C)):
    let ts:=sourceGenerator order ho seed inc N hN costMid costLast r
    (∀t∈ts,t.cost=gridBoxCost costMid costLast t.box ∧
      ∀a,a∈t.marks↔a∈r ∧ boxCovers (orderedThin inc) t.box a) ∧
    (r.Nonempty→∃t∈ts,0<(newlyServed r t).card):=by
  intro ts
  refine ⟨?_,?_⟩
  · intro t ht
    exact allSourceTrials_sound order ho seed (orderedThin inc) N (actualA (sourceVolume (R:=R) (Z:=Z)) (orderedThin inc))
      hN costMid costLast r t ht
  · exact sourceGenerator_fallback order ho seed inc hE N hN costMid costLast r
end SharpSparseBases.Algorithm.Binary.RoundFeedbackKernel
