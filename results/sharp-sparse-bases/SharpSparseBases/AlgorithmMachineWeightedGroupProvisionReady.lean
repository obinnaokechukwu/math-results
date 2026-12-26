module
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionCopy
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
noncomputable section
variable {d a:ℕ}
theorem seed_not_dest (j:Dest d):
    seedL (a:=a)≠destSlot j ∧ seedK (a:=a)≠destSlot j ∧ seedT (a:=a)≠destSlot j ∧
    seedTrips (a:=a)≠destSlot j ∧ seedCycle (a:=a)≠destSlot j:=by
  cases j <;> simp [destSlot,seedL,seedK,seedT,seedTrips,seedCycle,WeightedThresholdMaster.queueOwner,WeightedGroup.sizeOwner,WeightedGroup.countC]
theorem seed_empty (src:Source d→List Bool) (out:List Bool):
    let s:=copied src (parked (a:=a) out)
    s seedL=[] ∧ s seedK=[] ∧ s seedT=[] ∧ s seedTrips=[] ∧ s seedCycle=[]:=by
  intro s
  have hL:=copied_other src (parked (a:=a) out) seedL (fun j=>(seed_not_dest (a:=a) j).1)
  have hK:=copied_other src (parked (a:=a) out) seedK (fun j=>(seed_not_dest (a:=a) j).2.1)
  have hT:=copied_other src (parked (a:=a) out) seedT (fun j=>(seed_not_dest (a:=a) j).2.2.1)
  have hp:=copied_other src (parked (a:=a) out) seedTrips (fun j=>(seed_not_dest (a:=a) j).2.2.2.1)
  have hc:=copied_other src (parked (a:=a) out) seedCycle (fun j=>(seed_not_dest (a:=a) j).2.2.2.2)
  exact ⟨hL,hK,hT,hp,hc⟩
theorem dest_seeded (src:Source d→List Bool) (out:List Bool) (j:Dest d):
    seeded (copied src (parked (a:=a) out)) (destSlot j)=(src (sourceOf j)).map (symbolMap j):=by
  have h:=seed_not_dest (a:=a) j
  unfold seeded
  rw [Function.update_of_ne h.2.2.2.2.symm,Function.update_of_ne h.2.2.2.1.symm,
    Function.update_of_ne h.2.2.1.symm,Function.update_of_ne h.2.1.symm,Function.update_of_ne h.1.symm,copied_at]

open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
variable {R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)]
def rawSource (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (T r mult:ℕ):Source d→List Bool
 | .axis i=>List.replicate (LocalGridLookup.rad d R N z i) false
 | .count i=>List.replicate (b i) true
 | .B=>bits Lims.w Lims.B | .RT=>bits Lims.w Lims.RT
 | .zero=>bits Lims.w 0 | .one=>bits Lims.w 1
 | .dense=>LocalDense.table (classPredicate rz F) (List.ofFn (sizes rz (R:=R) (N:=N)))
 | .incidence=>Recount.recountWire (rawRequests rz incidence)
 | .C=>List.replicate C true | .quota=>List.replicate T true
 | .residual=>List.replicate r true | .mult=>List.replicate mult true

def rawChild (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (T r mult:ℕ) (out:List Bool):WeightedGroup.Bank d a→List Bool:=
  (WeightedGroup.input (WeightedGroup.rawGrid Lims rz F incidence T) C r mult out).stk

theorem actual_dest (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (T r mult:ℕ) (out:List Bool) (j:Dest d):
    rawChild Lims rz F incidence T r mult out (destSlot j)=
      (rawSource Lims rz F incidence T r mult (sourceOf j)).map (symbolMap j):=by
  cases j <;> (simp only [rawSource,sourceOf,symbolMap,List.map_id,List.map_replicate]; rfl)

theorem other_raw (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (T r mult:ℕ) (out:List Bool) (j:WeightedGroup.Bank d a)
    (hd:∀k,j≠destSlot k) (hL:j≠seedL) (hK:j≠seedK) (hT:j≠seedT) (hp:j≠seedTrips) (hc:j≠seedCycle) (hq:j≠queue):
    rawChild Lims rz F incidence T r mult out j=[]:=by
  cases j with
  | middle j=>rfl
  | guardSaved=>rfl
  | grid j=>cases j with
    | inr j=>cases j with
      | grid j=>rfl
      | prep j=>cases j <;> first | rfl | exact (hd .incidence rfl).elim | exact (hd .C rfl).elim | exact (hd .quota rfl).elim
    | inl j=>cases j with
      | inr j=>rfl
      | inl j=>cases j with
        | inr j=>cases j with
          | count i=>exact (hd (.count i) rfl).elim
          | _=>rfl
        | inl j=>cases j with
          | inr j=>cases j <;> rfl
          | inl j=>cases j with
            | inr j=>rfl
            | inl j=>cases j with
              | inr j=>rfl
              | inl j=>cases j with
                | support i=>rfl
                | ledger p c=>rfl
                | radix i=>exact (hd (.axis i) rfl).elim
                | B=>exact (hd .B rfl).elim
                | RT=>exact (hd .RT rfl).elim
                | zero=>exact (hd .zero rfl).elim
                | one=>exact (hd .one rfl).elim
                | data=>exact (hd .dense rfl).elim
  | threshold j=>cases j with
    | out=>exact (hq rfl).elim
    | reverseTemp j=>rfl
    | triples j=>cases j with
      | lRem=>exact (hd .residual rfl).elim
      | mult=>exact (hd .mult rfl).elim
      | out=>exact (hp rfl).elim
      | value f=>cases f with
        | l=>exact (hL rfl).elim
        | k=>exact (hK rfl).elim
        | t=>exact (hT rfl).elim
      | _=>rfl
    | cycle j=>cases j with
      | inr j=>cases j <;> rfl
      | inl j=>cases j with
        | source i=>fin_cases i <;> first | rfl | exact (hd .thresholdC rfl).elim
        | work=>rfl
        | child j=>
          by_cases h:j=.out
          · subst j;exact (hc rfl).elim
          · change WeightedRawAttemptRearm.parked [false] j=[]
            simp [WeightedRawAttemptRearm.parked,h]

theorem source_ready (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (T r mult:ℕ) (out:List Bool):
    seeded (copied (rawSource Lims rz F incidence T r mult) (parked (a:=a) out))=
      rawChild Lims rz F incidence T r mult out:=by
  funext j
  by_cases hd:∃ k,j=destSlot k
  · obtain ⟨k,rfl⟩:=hd
    rw [dest_seeded,actual_dest]
  · have hD:∀k,j≠destSlot k:=fun k h=>hd ⟨k,h⟩
    unfold seeded
    -- Each seed was actually emitted; all other words are blank or the prior queue.
    by_cases hL:j=seedL
    · subst j
      simp only [Function.update,seedL,seedK,seedT,seedTrips,seedCycle,WeightedThresholdMaster.queueOwner]
      rfl
    by_cases hK:j=seedK
    · subst j
      simp only [Function.update,seedL,seedK,seedT,seedTrips,seedCycle,WeightedThresholdMaster.queueOwner]
      rfl
    by_cases hT:j=seedT
    · subst j
      simp only [Function.update,seedL,seedK,seedT,seedTrips,seedCycle,WeightedThresholdMaster.queueOwner]
      rfl
    by_cases hp:j=seedTrips
    · subst j
      simp only [Function.update,seedL,seedK,seedT,seedTrips,seedCycle,WeightedThresholdMaster.queueOwner]
      rfl
    by_cases hc:j=seedCycle
    · subst j
      simp only [Function.update,seedL,seedK,seedT,seedTrips,seedCycle,WeightedThresholdMaster.queueOwner]
      rfl
    by_cases hq:j=queue
    · rw [Function.update_of_ne hc,Function.update_of_ne hp,Function.update_of_ne hT,Function.update_of_ne hK,Function.update_of_ne hL,copied_other _ _ j hD]
      subst j
      simp only [parked]
      rfl
    rw [Function.update_of_ne hc,Function.update_of_ne hp,Function.update_of_ne hT,Function.update_of_ne hK,Function.update_of_ne hL]
    rw [copied_other _ _ j hD,parked,ite_eq_right hq,other_raw Lims rz F incidence T r mult out j hD hL hK hT hp hc hq]

end
end SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
