module
public import SharpSparseBases.AlgorithmMachineGridSlotsState
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSlotsLoop
open GridJobs GridCandidateMaster GridOnline GridDynamicOwners GridSupportLookup
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
def axisSlots (b:Fin d→ℕ) (i:Fin d):List (GridSlot b):=List.ofFn fun j:Fin (b i)=>⟨i,j⟩
noncomputable def axisState (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (i:Fin d) (k:ℕ):Packed Z b:=
  ((axisSlots b i).take k).foldl (chooseStep L F alphabet) s
omit [∀i,Fintype (Z i)] in
theorem axisState_next (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (i:Fin d) (j:Fin (b i)):
    axisState L F alphabet s i (j.val+1)=chooseStep L F alphabet (axisState L F alphabet s i j.val) ⟨i,j⟩:=by
  unfold axisState
  rw [List.take_succ_eq_append_getElem (by simp [axisSlots]),List.foldl_append]
  simp only [axisSlots,List.getElem_ofFn,List.foldl_cons,List.foldl_nil]
theorem axisState_shape (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (i:Fin d) (k:ℕ) (h:FullOrSingleton s.1):
    FullOrSingleton (axisState L F alphabet s i k).1:=fold_shape L F alphabet s _ h
theorem axis_slot_fresh (b:Fin d→ℕ) (i:Fin d) (j:Fin (b i)): (⟨i,j⟩:GridSlot b)∉(axisSlots b i).take j.val:=by
  intro h
  obtain ⟨k,hk,he⟩:=List.mem_iff_getElem.mp h
  have hk':k<j.val:=by rw [List.length_take] at hk;exact hk.trans_le (Nat.min_le_left _ _)
  rw [List.getElem_take] at he
  simp only [axisSlots,List.getElem_ofFn] at he
  have hEq:=congrArg (fun s:GridSlot b=>s.2.val) he
  change k=j.val at hEq
  omega
theorem axisState_full (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (i:Fin d) (j:Fin (b i)) (h:∀j:Fin (b i),s.1 ⟨i,j⟩=Finset.univ):
    (axisState L F alphabet s i j.val).1 ⟨i,j⟩=Finset.univ:=
  (fold_other L F alphabet s _ ⟨i,j⟩ (axis_slot_fresh b i j)).trans (h j)
noncomputable def stateWords (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (idx:ℕ):GridCandidateMaster.Bank d a→List Bool:=
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  words b R N a L.w L.B L.RT rad data (supportCodes s.1 alphabet s.2) (ledgerWords L.w zero false) idx 0 0 [] []
def childIndex {d a:ℕ}:GridCandidateMaster.Bank d a:=.inr (.write (.inl .index))
theorem stateWords_index (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (idx:ℕ):
    stateWords L F alphabet s idx childIndex=RowLookup.tokens idx:=rfl
theorem stateWords_update_index (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (idx n:ℕ):
    Function.update (stateWords L F alphabet s idx) childIndex (RowLookup.tokens n)=stateWords L F alphabet s n:=by
  funext k
  cases k with
  | inl k=>simp [stateWords,childIndex,words]
  | inr k=>cases k with
    | write k=>cases k with
      | inl k=>cases k <;> simp [stateWords,childIndex,words,extras]
      | inr k=>cases k <;> simp [stateWords,childIndex,words,extras]
    | choose k=>
      cases k with
      | inr k=>cases k <;> simp [stateWords,childIndex,words,extras]
      | inl k=>cases k with
        | arg k=>cases k <;> simp [stateWords,childIndex,words,extras]
        | _=>simp [stateWords,childIndex,words,extras]
    | _=>simp [stateWords,childIndex,words,extras]
end SharpSparseBases.Algorithm.Binary.GridSlotsLoop
