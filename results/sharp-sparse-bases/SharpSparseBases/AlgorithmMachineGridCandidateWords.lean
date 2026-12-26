module
public import SharpSparseBases.AlgorithmMachineGridCandidateStageRun
public import SharpSparseBases.AlgorithmMachineGridCandidateSupportFrame
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCandidateMaster
open Turing ConditionalTM2 StackLinker GridSharedScore GridDynamicOwners GridOnline
abbrev Ledger:=Bool→Component→List Bool
def ledgerWords (w:ℕ) (s:State) (p:Bool):Ledger:=
  fun b c=>if b=p then match c with | .den=>bits w s.den | .pos=>bits w s.pos | .neg=>bits w s.neg else []
def afterCompare (L:Ledger) (p keep:Bool):Ledger:=
  fun b c=>if keep && (b==p) && (c != .den) then [] else L b c
noncomputable def scoreWords {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger):GridSourceMaster.Bank d a→List Bool:=
  GridSharedMaster.initial (fun j=>match j with | .ledger p c=>L p c | k=>sharedWords w B RT zero rad data sup false k)
    (GridSourceMaster.localInitial b R N a w B RT rad data sup)
def extras (idx cur best:ℕ) (P N:List Bool):Extra→List Bool
  | .choose (.inl (.arg .c))=>P
  | .choose (.inl (.arg .d))=>N
  | .choose (.inr .current)=>RowLookup.tokens cur
  | .choose (.inr .best)=>RowLookup.tokens best
  | .write (.inl .index)=>RowLookup.tokens idx
  | _=>[]
noncomputable def words {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (idx cur best:ℕ) (P N':List Bool):Bank d a→List Bool
  | .inl k=>scoreWords b R N a w B RT rad data sup L k
  | .inr k=>extras idx cur best P N' k
theorem scoreWords_exact {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (s:State) (p:Bool):
    scoreWords b R N a w B RT rad data sup (ledgerWords w s p)=
    GridSharedMaster.initial (sharedWords w B RT s rad data sup p) (GridSourceMaster.localInitial b R N a w B RT rad data sup):=by
  funext k
  cases k with
  | inl k=>cases k <;> rfl
  | inr k=>rfl
theorem score_project {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (idx cur best:ℕ) (P N':List Bool):
    project (scoreLayout d a) (words b R N a w B RT rad data sup L idx cur best P N')=
      scoreWords b R N a w B RT rad data sup L:=by
  funext k;change (scoreWords b R N a w B RT rad data sup L k).map id=_;simp
theorem match_stage {K H:Type} (e:Layout (fun _:K=>Bool) (fun _:H=>Bool)) (s z:H→List Bool)
    (child:K→List Bool) (he:∀k,e.symbols k=Equiv.refl Bool) (hp:project e z=child)
    (hf:∀j,(∀k,j≠e.slot k)→z j=s j):stageAfter e s child=z:=
  (relocated_after e s z child he hp hf).symm
theorem score_after {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L M:Ledger) (idx cur best:ℕ) (P N':List Bool):
    stageAfter (scoreLayout d a) (words b R N a w B RT rad data sup L idx cur best P N')
      (scoreWords b R N a w B RT rad data sup M)=words b R N a w B RT rad data sup M idx cur best P N':=by
  apply match_stage _ _ _ _ (fun _=>rfl) (score_project _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  intro j h
  cases j with
  | inl j=>exact False.elim (h j rfl)
  | inr j=>rfl
theorem words_ledger {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (idx cur best:ℕ) (P N':List Bool) (p:Bool) (c:Component):
    words b R N a w B RT rad data sup L idx cur best P N' (ledger p c)=L p c:=rfl
theorem words_support {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (idx cur best:ℕ) (P N':List Bool) (i:Fin d):
    words b R N a w B RT rad data sup L idx cur best P N' (support i)=UnaryRecordLookup.wire (sup i):=rfl
theorem write_project {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (idx cur best:ℕ) (P N':List Bool) (i:Fin d) (commit:Bool):
    project (writeLayout d a i commit) (words b R N a w B RT rad data sup L idx cur best P N')=
      GridSelectedSupportWrite.owners idx (sup i) (rad i.castSucc.succ) (if commit then best else cur) 0:=by
  funext k
  change (words b R N a w B RT rad data sup L idx cur best P N' (writeSlot i commit k)).map id=_
  rw [List.map_id]
  cases k with
  | inl k=>cases k <;> rfl
  | inr k=>cases k <;> cases commit <;> rfl
theorem update_support_words {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (idx cur best:ℕ) (P N':List Bool) (i:Fin d) (v:List ℕ):
    words b R N a w B RT rad data (Function.update sup i v) L idx cur best P N'=
      Function.update (words b R N a w B RT rad data sup L idx cur best P N') (support i) (UnaryRecordLookup.wire v):=by
  funext k
  cases k with
  | inr k=>simp [words,support,Function.update_of_ne]
  | inl k=>cases k with
    | inr k=>
      have e:=GridSourceMaster.localInitial_support b R N a w B RT rad data (Function.update sup i v) sup
      simp [words,scoreWords,GridSharedMaster.initial,e,support,Function.update_of_ne]
    | inl k=>
      cases k with
      | support j=>by_cases e:j=i
                   · subst j;simp [words,scoreWords,GridSharedMaster.initial,sharedWords,support]
                   · simp [words,scoreWords,GridSharedMaster.initial,sharedWords,support,e,Function.update_of_ne]
      | _=>simp [words,scoreWords,GridSharedMaster.initial,sharedWords,support]
theorem write_after {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (L:Ledger) (idx cur best:ℕ) (P N':List Bool) (i:Fin d) (commit:Bool) (v:List ℕ):
    stageAfter (writeLayout d a i commit) (words b R N a w B RT rad data sup L idx cur best P N')
      (GridSelectedSupportWrite.owners idx v (rad i.castSucc.succ) (if commit then best else cur) 0)=
      words b R N a w B RT rad data (Function.update sup i v) L idx cur best P N':=by
  apply match_stage _ _ _ _ (fun _=>rfl)
  · rw [write_project,Function.update_self]
  · intro j hj
    rw [update_support_words]
    apply Function.update_of_ne
    exact hj (.inl .source)
end SharpSparseBases.Algorithm.Binary.GridCandidateMaster
