module
public import SharpSparseBases.AlgorithmMachineGridCandidateWords
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCandidateMaster
open Turing ConditionalTM2 StackLinker GridSharedScore GridDynamicOwners GridOnline
theorem choose_project {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (s:State) (p:Bool) (idx cur best oldP oldN:ℕ):
    project (chooseLayout d a p) (words b R N a w B RT rad data sup (ledgerWords w s p) idx cur best (bits w oldP) (bits w oldN))=
      (GridSelectRank.input w s.pos s.neg oldP oldN cur best).stk:=by
  funext j
  change (words b R N a w B RT rad data sup (ledgerWords w s p) idx cur best (bits w oldP) (bits w oldN) (chooseSlot p j)).map id=_
  rw [List.map_id]
  cases j with
  | inr j=>cases j <;> rfl
  | inl j=>cases j with
    | arg j=>cases j <;> cases p <;> rfl
    | ratio j=>rfl
    | saved=>rfl
    | scratch=>rfl
theorem choose_output_project {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (s:State) (p keep:Bool) (idx cur best oldP oldN:ℕ):
    project (chooseLayout d a p) (words b R N a w B RT rad data sup (afterCompare (ledgerWords w s p) p keep)
      idx cur (if keep then best else cur) (if keep then bits w oldP else []) (if keep then bits w oldN else []))=
      GridSelectRank.owners (CrossSumChoose.terminalOwners w s.pos s.neg oldP oldN keep)
        (RowLookup.tokens cur) (RowLookup.tokens (if keep then best else cur)):=by
  funext j
  change (words b R N a w B RT rad data sup (afterCompare (ledgerWords w s p) p keep)
      idx cur (if keep then best else cur) (if keep then bits w oldP else []) (if keep then bits w oldN else [])
      (chooseSlot p j)).map id=_
  rw [List.map_id]
  cases j with
  | inr j=>cases j <;> rfl
  | inl j=>cases j with
    | arg j=>cases j <;> cases p <;> cases keep <;> rfl
    | ratio j=>rfl
    | saved=>rfl
    | scratch=>rfl
theorem choose_after {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (s:State) (p keep:Bool) (idx cur best oldP oldN:ℕ):
    stageAfter (chooseLayout d a p) (words b R N a w B RT rad data sup (ledgerWords w s p) idx cur best (bits w oldP) (bits w oldN))
      (GridSelectRank.owners (CrossSumChoose.terminalOwners w s.pos s.neg oldP oldN keep)
        (RowLookup.tokens cur) (RowLookup.tokens (if keep then best else cur)))=
      words b R N a w B RT rad data sup (afterCompare (ledgerWords w s p) p keep)
      idx cur (if keep then best else cur) (if keep then bits w oldP else []) (if keep then bits w oldN else []):=by
  apply match_stage _ _ _ _ (fun _=>rfl) (choose_output_project b R N a w B RT rad data sup s p keep idx cur best oldP oldN)
  intro k hk
  cases k with
  | inr k=>
    cases k with
    | choose k=>cases k with
      | inr k=>cases k with
        | best=>exact False.elim (hk (.inr .best) rfl)
        | _=>rfl
      | inl k=>cases k with
        | arg k=>cases k with
          | c=>exact False.elim (hk (.inl (.arg .c)) rfl)
          | d=>exact False.elim (hk (.inl (.arg .d)) rfl)
          | _=>rfl
        | _=>rfl
    | write k=>cases k with
      | inl k=>cases k <;> rfl
      | inr k=>cases k <;> rfl
    | _=>rfl
  | inl k=>cases k with
    | inr k=>rfl
    | inl k=>cases k with
      | ledger q c=>
        by_cases e:q=p
        · subst q;cases c with
          | den=>cases p <;> cases keep <;> rfl
          | pos=>exact False.elim (hk (.inl (.arg .a)) rfl)
          | neg=>exact False.elim (hk (.inl (.arg .b)) rfl)
        · cases p <;> cases q <;> cases keep <;> cases c <;> simp_all [words,scoreWords,GridSharedMaster.initial,afterCompare]
      | _=>rfl
theorem copy_project {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (p:Bool) (idx cur best:ℕ) (P N':List Bool):
    project (copyLayout d a p) (words b R N a w B RT rad data sup L idx cur best P N')=
      GridBestCopy.owners
      (fun f=>match f with | .pos=>L p .pos | .neg=>L p .neg | .rank=>RowLookup.tokens cur)
      (fun f=>match f with | .pos=>P | .neg=>N' | .rank=>RowLookup.tokens best):=by
  funext j
  change (words b R N a w B RT rad data sup L idx cur best P N' (copySlot p j)).map id=_
  rw [List.map_id]
  cases j with
  | current j=>cases j <;> rfl
  | best j=>cases j <;> rfl
  | work=>rfl
theorem copy_after {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (p:Bool) (idx cur best:ℕ) (P N':List Bool) (first:Bool):
    stageAfter (copyLayout d a p) (words b R N a w B RT rad data sup L idx cur best P N')
      (GridBestCopy.owners
        (fun f=>match f with | .pos=>L p .pos | .neg=>L p .neg | .rank=>RowLookup.tokens cur)
        (fun f=>match f with | .pos=>L p .pos | .neg=>L p .neg | .rank=>RowLookup.tokens (if first then cur else best)))=
      words b R N a w B RT rad data sup L idx (cur) (if first then cur else best) (L p .pos) (L p .neg):=by
  apply match_stage _ _ _ _ (fun _=>rfl) (copy_project b R N a w B RT rad data sup L p idx cur (if first then cur else best) (L p .pos) (L p .neg))
  intro k hk
  cases k with
  | inl k=>rfl
  | inr k=>
    cases k with
    | choose k=>cases k with
      | inr k=>cases k with
        | best=>exact False.elim (hk (.best .rank) rfl)
        | _=>rfl
      | inl k=>cases k with
        | arg k=>cases k with
          | c=>exact False.elim (hk (.best .pos) rfl)
          | d=>exact False.elim (hk (.best .neg) rfl)
          | _=>rfl
        | _=>rfl
    | write k=>cases k with
      | inl k=>cases k <;> rfl
      | inr k=>cases k <;> rfl
    | _=>rfl
end SharpSparseBases.Algorithm.Binary.GridCandidateMaster
