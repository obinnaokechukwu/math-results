module
public import SharpSparseBases.AlgorithmMachineGridSlotsAxisState
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSlotsLoop
open GridJobs GridCandidateMaster GridOnline
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
def outerSlots (b:Fin d→ℕ) (i:ℕ):List (GridSlot b):=((List.ofFn (axisSlots b)).take i).flatten
noncomputable def outerState (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (i:ℕ):Packed Z b:=(outerSlots b i).foldl (chooseStep L F alphabet) s
theorem outerSlots_next (b:Fin d→ℕ) (i:Fin d):outerSlots b (i.val+1)=outerSlots b i++axisSlots b i:=by
  unfold outerSlots
  rw [List.take_succ_eq_append_getElem (by simp only [List.length_ofFn];exact i.isLt),List.flatten_append]
  simp only [List.getElem_ofFn,List.flatten_cons,List.flatten_nil,List.append_nil]
omit [∀i,Fintype (Z i)] in
theorem outerState_next (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (i:Fin d):
    outerState L F alphabet s (i.val+1)=axisState L F alphabet (outerState L F alphabet s i.val) i (b i):=by
  unfold outerState axisState
  rw [outerSlots_next,List.foldl_append,List.take_of_length_le (by simp [axisSlots])]
theorem outerState_shape (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (i:ℕ) (h:FullOrSingleton s.1):
    FullOrSingleton (outerState L F alphabet s i).1:=fold_shape L F alphabet s _ h
theorem outer_fresh (b:Fin d→ℕ) (i:Fin d) (j:Fin (b i)):(⟨i,j⟩:GridSlot b)∉outerSlots b i.val:=by
  intro h
  unfold outerSlots at h
  obtain ⟨l,hl,hmem⟩:=List.mem_flatten.mp h
  obtain ⟨k,hk,he⟩:=List.mem_iff_getElem.mp hl
  have hk':k < i.val:=by rw [List.length_take] at hk;exact hk.trans_le (Nat.min_le_left _ _)
  rw [List.getElem_take,List.getElem_ofFn] at he
  rw [←he] at hmem
  obtain ⟨v,hv⟩:=List.mem_ofFn.mp hmem
  have e:=congrArg Sigma.fst hv
  have hval:=congrArg Fin.val e
  change k=i.val at hval
  omega
theorem outerState_full (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (i:Fin d) (j:Fin (b i))
    (h:∀k,s.1 k=Finset.univ):
    (outerState L F alphabet s i.val).1 ⟨i,j⟩=Finset.univ:=
  (fold_other L F alphabet s _ _ (outer_fresh b i j)).trans (h _)
theorem outerSlots_final (b:Fin d→ℕ):outerSlots b d=slotsOrder b:=by
  unfold outerSlots slotsOrder
  rw [List.take_of_length_le (by simp),List.flatMap_def,List.map_ofFn]
  rfl
omit [∀i,Fintype (Z i)] in
theorem outerState_single (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (k:GridSlot b):
    (outerState L F alphabet s d).1 k={((outerState L F alphabet s d).2 k).val}:=by
  apply fold_single
  rw [outerSlots_final]
  exact slotsOrder_complete b k
omit [∀i,Fintype (Z i)] in
theorem outerState_values (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (k:GridSlot b):
    ((outerState L F alphabet s d).2 k).val=
      ((chooseAll (fun t:GridSlot b=>List.ofFn (alphabet t.1).symm)
        (fun S p=>gridEvaluate F S p a L.B L.RT) s.1 s.2 (slotsOrder b)) k).val:=by
  unfold outerState
  rw [outerSlots_final]
  exact chooseAll_values L F alphabet s _ k
end SharpSparseBases.Algorithm.Binary.GridSlotsLoop
