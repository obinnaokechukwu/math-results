module
public import SharpSparseBases.AlgorithmMachineGridCandidateWords
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCandidateMaster
open Turing ConditionalTM2 StackLinker GridSharedScore GridDynamicOwners GridOnline
def resetInput (w:ℕ) (L:Ledger):GridLedgerReset.Bank→List Bool
  | .zero=>bits w 0
  | .one=>bits w 1
  | .ledger b c=>L b c
  | .work=>[]
theorem reset_project {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (idx cur best:ℕ) (P N':List Bool):
    project (resetLayout d a) (words b R N a w B RT rad data sup L idx cur best P N')=resetInput w L:=by
  funext j
  change (words b R N a w B RT rad data sup L idx cur best P N' (resetSlot j)).map id=_
  rw [List.map_id];cases j <;> rfl
theorem reset_final (w:ℕ) (L:Ledger):
    GridLedgerReset.final (resetInput w L)=resetInput w (ledgerWords w zero false):=by
  funext k;rw [GridLedgerReset.final_frame]
  cases k with
  | ledger b c=>cases b <;> cases c <;> rfl
  | _=>rfl
theorem reset_after {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (idx cur best:ℕ) (P N':List Bool):
    stageAfter (resetLayout d a) (words b R N a w B RT rad data sup L idx cur best P N')
      (GridLedgerReset.final (resetInput w L))=
      words b R N a w B RT rad data sup (ledgerWords w zero false) idx cur best P N':=by
  apply match_stage _ _ _ _ (fun _=>rfl)
  · rw [reset_project,reset_final]
  · intro j hj
    cases j with
    | inr j=>rfl
    | inl j=>cases j with
      | inr j=>rfl
      | inl j=>cases j with
        | ledger p c=>exact False.elim (hj (.ledger p c) rfl)
        | _=>rfl
theorem restore_project {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (idx cur best:ℕ) (P N':List Bool) (i:Fin d):
    project (restoreLayout d a i) (words b R N a w B RT rad data sup L idx cur best P N')=
      GridSupportReplace.owners (RowLookup.tokens idx) [] (UnaryRecordLookup.wire (sup i)) [] []:=by
  funext j
  change (words b R N a w B RT rad data sup L idx cur best P N' (restoreSlot i j)).map id=_
  rw [List.map_id]
  cases j <;> rfl
theorem restore_after {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (idx cur best:ℕ) (P N':List Bool) (i:Fin d) (v:List ℕ):
    stageAfter (restoreLayout d a i) (words b R N a w B RT rad data sup L idx cur best P N')
      (GridSupportReplace.owners (RowLookup.tokens idx) [] (UnaryRecordLookup.wire v) [] [])=
      words b R N a w B RT rad data (Function.update sup i v) L idx cur best P N':=by
  apply match_stage _ _ _ _ (fun _=>rfl)
  · rw [restore_project,Function.update_self]
  · intro j hj
    rw [update_support_words]
    apply Function.update_of_ne
    exact hj .source
end SharpSparseBases.Algorithm.Binary.GridCandidateMaster
