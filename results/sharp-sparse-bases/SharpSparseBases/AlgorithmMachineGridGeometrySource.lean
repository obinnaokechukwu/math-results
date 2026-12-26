module
public import SharpSparseBases.AlgorithmMachineGridPairLoop
public import SharpSparseBases.AlgorithmMachineLocalGridJobs
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {X Y:Type u}

-- Pair schedule for a literal list of endpoint slot ranks, with
-- distinct finite tags. If two slot ranks agree, unequal tags reject.
abbrev allDistinctPair (L:ℕ):={p:Fin L×Fin L // p.1≠p.2}
noncomputable def distinctPairs (L:ℕ):Fin (Fintype.card (allDistinctPair L))→GridPairLoop.Pair L:=fun j=>(Fintype.equivFin (allDistinctPair L)).symm j

theorem pair_distinct_true {L:ℕ} (s:Fin L→ℕ):
    GridPairLoop.all (distinctPairs L) s Fin.val=true ↔ Function.Injective s :=by
  rw [GridPairLoop.all_true]
  constructor
  · intro h i j he
    by_contra hne
    let p:allDistinctPair L:=⟨(i,j),hne⟩
    have hh:=h (Fintype.equivFin (allDistinctPair L) p)
    unfold distinctPairs at hh
    rw [Equiv.symm_apply_apply] at hh
    exact hne (Fin.ext (hh he))
  · intro h j he
    exact congrArg Fin.val (h he)

def crossSlotRanks (i:Fin d) (p:Fin a→CrossIndex b Y):Fin (a*2)→ℕ :=
  fun j=>let z:Fin a×Fin 2:=finProdFinEquiv.symm j
    if z.2=0 then ((p z.1).1 i).val else ((p z.1).2.1 i).val

theorem cross_rank_injective (i:Fin d) (p:Fin a→CrossIndex b Y):
    Function.Injective (crossSlotRanks i p) ↔ distinctAxis i p=true :=by
  simp only [distinctAxis,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro j k he
      have hh:=h (a₁:=finProdFinEquiv (j,0)) (a₂:=finProdFinEquiv (k,0))
        (by unfold crossSlotRanks;rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply];simp [he])
      exact congrArg Prod.fst (finProdFinEquiv.injective hh)
    · intro j k he
      have hh:=h (a₁:=finProdFinEquiv (j,1)) (a₂:=finProdFinEquiv (k,1))
        (by unfold crossSlotRanks;rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply];simp [he])
      exact congrArg Prod.fst (finProdFinEquiv.injective hh)
    · intro j k he
      have hh:=h (a₁:=finProdFinEquiv (j,0)) (a₂:=finProdFinEquiv (k,1))
        (by unfold crossSlotRanks;rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply];simp [he])
      have hz:=congrArg Prod.snd (finProdFinEquiv.injective hh)
      exact (by decide : (0:Fin 2)≠1) hz
  · rintro ⟨h₁,h₂,h₃⟩ j k he
    apply finProdFinEquiv.symm.injective
    rcases hJ:finProdFinEquiv.symm j with ⟨j0,j1⟩
    rcases hK:finProdFinEquiv.symm k with ⟨k0,k1⟩
    unfold crossSlotRanks at he
    rw [hJ,hK] at he
    fin_cases j1 <;> fin_cases k1 <;> simp at he ⊢
    · exact h₁ _ _ (Fin.ext he)
    · exact False.elim (h₃ _ _ (Fin.ext he))
    · exact False.elim (h₃ _ _ (Fin.ext he.symm))
    · exact h₂ _ _ (Fin.ext he)

theorem encoded_cross_geometry (i:Fin d) (p:Fin a→CrossIndex b Y) (U:ℕ) (hU:b i≤U)
    (ha:2*a≤U) (reg:GridPairLoop.Reg):
    ∃ t≤Fintype.card (allDistinctPair (a*2))*(8*U+12)+1,
      ConditionalTM2.Ticks (Turing.TM2.step (GridPairLoop.machine (distinctPairs (a*2)))) t
        (GridPairLoop.cfg (some (GridPairLoop.start true)) reg (crossSlotRanks i p) Fin.val)
        (GridPairLoop.cfg none (some (distinctAxis i p)) (crossSlotRanks i p) Fin.val):=by
  have hs (j:Fin (a*2)):crossSlotRanks i p j≤U:=by
    unfold crossSlotRanks;dsimp only;split <;> exact (Fin.isLt _).le.trans hU
  have ht (j:Fin (a*2)):j.val≤U:=by have hj:=j.isLt;omega
  obtain ⟨t,ht,h⟩:=GridPairLoop.encoded (distinctPairs (a*2)) (crossSlotRanks i p) Fin.val U hs ht reg
  have he:GridPairLoop.all (distinctPairs (a*2)) (crossSlotRanks i p) Fin.val=distinctAxis i p:=
    Bool.eq_iff_iff.mpr ((pair_distinct_true _).trans (cross_rank_injective i p))
  rw [he] at h
  exact ⟨t,ht,h⟩

end SharpSparseBases.Algorithm.Binary.GridJobs
