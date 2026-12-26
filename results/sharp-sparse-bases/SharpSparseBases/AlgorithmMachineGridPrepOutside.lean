module
public import SharpSparseBases.AlgorithmMachineGridPrepFrame
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridPrep
open GridSourceMaster GridSharedScore GridDynamicOwners GridOnline GridInitCommand GridCandidateMaster
theorem unchanged_outside {d a:ℕ} (b sizes:Fin d→ℕ) (R N w B RT:ℕ) (data:List Bool) (k:Host d a)
    (h:∀ i:Index d a,dest i≠k):
    rawFrame b sizes R N w B RT data k=prepared b sizes R N a w B RT data k:=by
  cases k with
  | inr k=>cases k <;> rfl
  | inl k=>cases k with
    | inr k=>cases k <;> rfl
    | inl k=>cases k with
      | inr k=>cases k with
        | choose k=>cases k with
          | inl k=>cases k <;> try rfl
                   rename_i k;cases k <;> rfl
          | inr k=>cases k <;> rfl
        | write k=>cases k with
          | inl k=>cases k <;> rfl
          | inr k=>cases k <;> rfl
        | reset k=>rfl
        | copy k=>rfl
      | inl k=>cases k with
        | inl k=>cases k with
          | support i=>exact False.elim (h (.inl i) rfl)
          | ledger p c=>cases p with
            | false=>exact False.elim (h (.inr (.inl c)) rfl)
            | true=>rfl
          | radix i=>rfl
          | data=>rfl
          | B=>rfl
          | RT=>rfl
          | zero=>rfl
          | one=>rfl
        | inr k=>rcases k with ⟨i,k⟩
                 change []=prepared b sizes R N a w B RT data (loc i k)
                 rw [prepared_local]
                 cases e:classifyLocal i k with
                 | none=>rfl
                 | some v=>
                   have hv:=classify_some i k v e
                   symm;apply rawInitLocal_other
                   intro j hj
                   have hh:dest (.inr (.inr ⟨i,j⟩))=loc i k:=by
                     change loc i (embedLocal i (rawTarget j))=loc i k
                     rw [hv,hj]
                   exact h (.inr (.inr ⟨i,j⟩)) hh
theorem init_exact {d a:ℕ} (b sizes:Fin d→ℕ) (R N w B RT U:ℕ) (data:List Bool)
    (hR:R≤U) (hN:N≤U) (hb:∀ i,b i≤U) (hw:w≤U):
    ∃ t≤Fintype.card (Index d a)*(2*U+5)+1,
      ConditionalTM2.Ticks (Turing.TM2.step (GridInitPlan.machine (commands d a))) t
        (GridInitPlan.cfg (some (GridInitPlan.atIndex (commands d a) 0)) none (rawFrame b sizes R N w B RT data))
        (GridInitPlan.cfg none none (prepared b sizes R N a w B RT data)):=by
  classical
  apply GridInitPlan.encoded_plan
  · exact dest_inj.comp (indexOrder d a).injective
  · intro i j;exact dest_ne_source _ _
  · intro i;exact raw_dest_empty b sizes R N w B RT data _
  · intro i;exact raw_valid b sizes R N w B RT data _
  · intro i;exact destination_value b sizes R N w B RT data _
  · intro k hk
    apply unchanged_outside b sizes R N w B RT data k
    intro i hi
    exact hk ((indexOrder d a).symm i) (by simpa [commands,command] using hi)
  · intro i;exact raw_source_bound b sizes R N w B RT U data hR hN hb hw _
end SharpSparseBases.Algorithm.Binary.GridPrep
