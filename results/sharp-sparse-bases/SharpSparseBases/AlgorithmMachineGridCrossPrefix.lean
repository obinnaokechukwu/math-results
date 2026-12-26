module
public import SharpSparseBases.AlgorithmMachineGridCrossCursorGeometry
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridGeometryAlias
open Turing ConditionalTM2 GridJobs

theorem distinct_all_eq {K:ℕ} (rank:Fin K→ℕ):
    (∀j:Fin (Fintype.card (GridJobs.allDistinctPair K)),rank (GridJobs.distinctPairs K j).val.1≠rank (GridJobs.distinctPairs K j).val.2)↔Function.Injective rank:=by
  constructor
  · intro h i j he
    by_contra hn
    let q:GridJobs.allDistinctPair K:=⟨(i,j),hn⟩
    have hh:=h (Fintype.equivFin (GridJobs.allDistinctPair K) q)
    unfold GridJobs.distinctPairs at hh
    rw [Equiv.symm_apply_apply] at hh
    exact hh he
  · intro h j he
    exact (GridJobs.distinctPairs K j).property (h he)

theorem cross_prefix {d R N a:ℕ} {b:Fin d→ℕ}
    (axis:Fin d) (x:∀j:Fin (2+a*(d+(d+1))),Fin (rankedBlockRadix (crossRadix b N) R 2 a j))
    (par:GridJobIteration.Bank d (a*2) (2+a*(d+(d+1)))→List Bool)
    (hpar:∀i,par (cursorSlot i)=RowLookup.tokens (x i).val)
    (U:ℕ) (hU:b axis≤U) (r:Reg):
    let z:=crossRankEquiv b R N a x
    ∃ t≤Fintype.card (GridJobs.allDistinctPair (a*2))*(4*U+5)+2,
      Ticks (TM2.step (prefixMachine (crossWhich axis) (crossWhich_inj axis)
        (GridDistinctLoop.machine (GridJobs.distinctPairs (a*2))))) t
        (cfg (some (.run (GridDistinctLoop.start (Fintype.card (GridJobs.allDistinctPair (a*2)))))) r par (crossWhich axis) (fun _=>[]))
        (cfg none (some (geometry (.inr (.inr (z.1,z.2.1,axis,z.2.2))))) par (crossWhich axis) (fun _=>[])):=by
  dsimp only
  let z:=crossRankEquiv b R N a x
  let rank:=crossSlotRanks axis z.2.2
  have hval:∀j,rank j≤U:=by
    intro j;unfold rank crossSlotRanks;dsimp only;split <;> exact (Fin.isLt _).le.trans hU
  obtain ⟨t,ht,hc⟩:=GridDistinctLoop.encoded (distinctPairs (a*2)) rank r U hval
  have he:decide (∀j:Fin (Fintype.card (allDistinctPair (a*2))),rank (distinctPairs (a*2) j).val.1≠rank (distinctPairs (a*2) j).val.2)=
      geometry (.inr (.inr (z.1,z.2.1,axis,z.2.2))) :=by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,distinct_all_eq]
    exact cross_rank_injective axis z.2.2
  rw [he] at hc
  let child:=GridDistinctLoop.owners rank
  have hf:∀j,match crossWhich axis j with | some i=>par (cursorSlot i)=child j | none=>[]=child j:=by
    intro j
    cases he:crossWhich axis j with
    | some i=>change par (cursorSlot i)=child j;rw [hpar];exact crossWhich_exact axis x j i he
    | none=>cases j with
      | value j=>simp [crossWhich] at he
      | scratch j=>rfl
  refine ⟨t+1,by omega,?_⟩
  apply prefix_encoded (d:=d) (J:=a*2) (M:=2+a*(d+(d+1))) (G:=GridDistinctLoop.Bank (a*2))
    (P:=GridDistinctLoop.Phase (Fintype.card (allDistinctPair (a*2)))) (crossWhich axis) (crossWhich_inj axis)
    (GridDistinctLoop.machine (distinctPairs (a*2))) (GridDistinctLoop.start _) r _ t par (fun _=>[]) child
  · intro j;have h:=hf j;cases e:crossWhich axis j <;> rw [e] at h <;> exact h
  · exact hc

end SharpSparseBases.Algorithm.Binary.GridGeometryAlias
