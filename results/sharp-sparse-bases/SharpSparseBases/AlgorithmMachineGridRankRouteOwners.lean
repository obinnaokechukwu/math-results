module
public import SharpSparseBases.AlgorithmMachineGridDynamicRankRoute
public import SharpSparseBases.AlgorithmMachineGridDynamicJobSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridDynamicOwners
open Turing ConditionalTM2 StackLinker GridJobs

def keyValue {d J:ℕ} (slots:Fin (L d J)→ℕ) (rowLast:Fin (J*2)→ℕ):DestKey d J→ℕ
  | .inl i=>slots i
  | .inr (j,b)=>rowLast (finProdFinEquiv (j,b))

theorem combined_key {d J:ℕ} (slots fixed high:Fin (L d J)→ℕ) (rowLast:Fin (J*2)→ℕ)
    (rad:Fin (K d)→ℕ) (data:List Bool) (w:ℕ) (support:Fin d→List ℕ) (flags:List Bool)
    (j:DestKey d J):
    combined slots fixed high rowLast rad data w support flags (keySlot j)=tok (keyValue slots rowLast j):=by
  cases j with
  | inl j=>rfl
  | inr j=>
    rcases j with ⟨j,b⟩
    simp [keySlot,keyValue,combined,owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,
                GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,GridOccurrenceStep.vals,constants]
    rfl

theorem keySlot_surj_on_dest {d J:ℕ} (k:DestKey d J):
    ∃ j:Fin (J*K d),destSlot d J j=keySlot k:=by
  cases k with
  | inl i=>
    let z:Fin J×Fin d:=finProdFinEquiv.symm i
    refine ⟨finProdFinEquiv (z.1,z.2.castSucc.succ),?_⟩
    rw [destSlot_mid]
    exact congrArg (fun j=>supportSlot (.slot j)) (Equiv.apply_symm_apply _ _)
  | inr z=>
    rcases z with ⟨j,b⟩
    refine Fin.cases ?_ (fun k=>?_) b
    · exact ⟨finProdFinEquiv (j,0),destSlot_row d J j⟩
    · have hk:k=0:=Subsingleton.elim _ _
      subst k
      exact ⟨finProdFinEquiv (j,(Fin.last d).succ),destSlot_last d J j⟩

set_option maxHeartbeats 1200000 in
theorem route_outside {d J:ℕ} (slots0 slots1 fixed high:Fin (L d J)→ℕ)
    (rl0 rl1:Fin (J*2)→ℕ) (rad:Fin (K d)→ℕ) (data:List Bool) (w:ℕ)
    (support:Fin d→List ℕ) (flags:List Bool) (j:Bank d J)
    (h:∀i:Fin (J*K d),j≠destSlot d J i):
    combined slots0 fixed high rl0 rad data w support flags j=
      combined slots1 fixed high rl1 rad data w support flags j:=by
  have hkey:∀k:DestKey d J,j≠keySlot k:=by
    intro k
    obtain ⟨i,hi⟩:=keySlot_surj_on_dest k
    rw [←hi];exact h i
  clear h
  cases j with
  | inr j=>cases j <;> rfl
  | inl j=>cases j with
    | inr j=>cases j with
      | word b=>cases b <;> rfl
      | work=>rfl
    | inl j=>cases j with
      | inr i=>rfl
      | inl j=>cases j with
        | inr j=>cases j with
          | slot i=>exact False.elim (hkey (.inl i) rfl)
          | scratch _=>rfl
          | num=>rfl
          | den=>rfl
        | inl j=>cases j with
          | inr j=>cases j <;> rfl
          | inl j=>cases j with
            | dest j=>rfl
            | work=>rfl
            | source j=>
              revert hkey
              refine Fin.addCases (fun i=>?_) (fun i=>?_) j
              · intro hkey
                simp [combined,owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridOccurrenceStep.owners,
                  LocalRoutedAtom.owners,LocalRouteCopy.owners,GridOccurrenceStep.vals,GridOccurrenceLoop.digits,stateOf]
              · refine Fin.addCases (fun c=>?_) (fun c=>?_) i
                · intro hkey
                  simp [combined,owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridOccurrenceStep.owners,
                    LocalRoutedAtom.owners,LocalRouteCopy.owners,GridOccurrenceStep.vals,constants]
                · intro hkey
                  let z:Fin J×Fin 2:=finProdFinEquiv.symm c
                  have he:finProdFinEquiv z=c:=Equiv.apply_symm_apply _ _
                  exact False.elim (hkey (.inr z) (by simp [keySlot,he]))

end SharpSparseBases.Algorithm.Binary.GridDynamicOwners
