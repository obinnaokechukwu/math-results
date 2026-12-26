module
public import SharpSparseBases.AlgorithmMachineGridRankLoopComplete
public import SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSlotsLoop
open GridJobs GridCandidateMaster GridOnline
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
abbrev Packed (Z:Fin d→Type) (b:Fin d→ℕ):Type:=Σ S:GridSupports Z b,SupportAssignment S
noncomputable def chooseStep (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (k:GridSlot b):Packed Z b:=
  match chooseCoordinate (fun t:GridSlot b=>List.ofFn (alphabet t.1).symm)
    (fun S p=>gridEvaluate F S p a L.B L.RT) s.1 k s.2 with
  | none=>s
  | some z=>⟨fixSupport s.1 k z,fixedBase s.1 k z s.2⟩
omit [∀i,Fintype (Z i)] in
theorem chooseStep_some (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (k:GridSlot b):
    ∃ z,chooseCoordinate (fun t:GridSlot b=>List.ofFn (alphabet t.1).symm)
      (fun S p=>gridEvaluate F S p a L.B L.RT) s.1 k s.2=some z:=by
  unfold chooseCoordinate
  apply argmax_some
  have hm:s.2 k∈supportedList (s.1 k) (List.ofFn (alphabet k.1).symm):=
    supportedList_mem _ _ _ (List.mem_ofFn.mpr ⟨alphabet k.1 (s.2 k).val,by simp⟩)
  intro h
  change supportedList (I:=GridSlot b) (α:=fun s=>Z s.1) (i:=k) (s.1 k) (List.ofFn (alphabet k.1).symm)=[] at h
  change s.2 k∈supportedList (I:=GridSlot b) (α:=fun s=>Z s.1) (i:=k) (s.1 k) (List.ofFn (alphabet k.1).symm) at hm
  rw [h] at hm;contradiction
theorem chooseStep_shape (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (k:GridSlot b) (h:FullOrSingleton s.1):
    FullOrSingleton (chooseStep L F alphabet s k).1:=by
  obtain ⟨z,hz⟩:=chooseStep_some L F alphabet s k
  unfold chooseStep;rw [hz];exact fix_support_shape h k z
omit [∀i,Fintype (Z i)] in
theorem chooseStep_other (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (k j:GridSlot b) (h:j≠k):
    (chooseStep L F alphabet s k).1 j=s.1 j:=by
  obtain ⟨z,hz⟩:=chooseStep_some L F alphabet s k
  unfold chooseStep;rw [hz];simp [fixSupport,h]
omit [∀i,Fintype (Z i)] in
theorem chooseStep_single (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (k:GridSlot b):
    (chooseStep L F alphabet s k).1 k={((chooseStep L F alphabet s k).2 k).val}:=by
  obtain ⟨z,hz⟩:=chooseStep_some L F alphabet s k
  unfold chooseStep;rw [hz]
  simp [fixSupport,fixedBase]
theorem fold_shape (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (xs:List (GridSlot b)) (h:FullOrSingleton s.1):
    FullOrSingleton (xs.foldl (chooseStep L F alphabet) s).1:=by
  induction xs generalizing s with
  | nil=>exact h
  | cons x xs ih=>exact ih _ (chooseStep_shape L F alphabet s x h)
omit [∀i,Fintype (Z i)] in
theorem fold_other (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (xs:List (GridSlot b)) (k:GridSlot b) (h:k∉xs):
    (xs.foldl (chooseStep L F alphabet) s).1 k=s.1 k:=by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.mem_cons,not_or] at h
    rw [List.foldl_cons,ih _ h.2,chooseStep_other L F alphabet s x k h.1]
omit [∀i,Fintype (Z i)] in
theorem fold_single (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (xs:List (GridSlot b)) (k:GridSlot b) (h:k∈xs):
    (xs.foldl (chooseStep L F alphabet) s).1 k={((xs.foldl (chooseStep L F alphabet) s).2 k).val}:=by
  induction xs generalizing s with
  | nil=>simp at h
  | cons x xs ih=>
    by_cases hx:k∈xs
    · exact ih _ hx
    · have e:k=x:=(List.mem_cons.mp h).resolve_right hx
      subst x
      let q:=xs.foldl (chooseStep L F alphabet) (chooseStep L F alphabet s k)
      let y:=((chooseStep L F alphabet s k).2 k).val
      have he:q.1 k={y}:=(fold_other L F alphabet (chooseStep L F alphabet s k) xs k hx).trans (chooseStep_single L F alphabet s k)
      have hb:(q.2 k).val∈({y}:Finset (Z k.1)):=he ▸ (q.2 k).property
      have e:=Finset.mem_singleton.mp hb
      exact he.trans (congrArg (fun a:Z k.1=>({a}:Finset (Z k.1))) e.symm)
omit [∀i,Fintype (Z i)] in
theorem chooseAll_values (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (xs:List (GridSlot b)) (k:GridSlot b):
    ((xs.foldl (chooseStep L F alphabet) s).2 k).val=
      ((chooseAll (fun t:GridSlot b=>List.ofFn (alphabet t.1).symm)
        (fun S p=>gridEvaluate F S p a L.B L.RT) s.1 s.2 xs) k).val:=by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=chooseStep_some L F alphabet s x
    rw [List.foldl_cons]
    unfold chooseStep
    rw [hz,chooseAll,hz]
    exact ih ⟨fixSupport s.1 x z,fixedBase s.1 x z s.2⟩
end SharpSparseBases.Algorithm.Binary.GridSlotsLoop
