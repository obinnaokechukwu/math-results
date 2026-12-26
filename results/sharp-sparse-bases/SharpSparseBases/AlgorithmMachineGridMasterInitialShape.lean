module
public import SharpSparseBases.AlgorithmMachineGridSlotsComplete
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open GridDynamicOwners GridJobIteration GridSharedScore GridOnline
def highBank {d J M:ℕ} (i:Fin M):GridJobIteration.Bank d J M:=.inr (.inl i)
def wordBank {d J M:ℕ} (p:Bool):GridJobIteration.Bank d J M:=.inl (.inl (GridJobScoreJoin.countBank p))
def rawInitLocal {d J M:ℕ} (w:ℕ) (r:Fin M→ℕ):GridJobIteration.Bank d J M→List Bool
  | .inr (.inl i)=>RowLookup.tokens (r i-1)
  | .inl (.inl (.inl (.inl (.inr (.word _)))))=>bits w 0
  | _=>[]
theorem nonshared_init {d J M:ℕ} (w B RT:ℕ) (rad:Fin (K d)→ℕ) (data:List Bool)
    (sup:Fin d→List ℕ) (r:Fin M→ℕ) (k:GridJobIteration.Bank d J M)
    (h:GridSharedScore.select false k=none):
    GridJobIteration.owners false (cycleOwners (J:=J) w B RT zero rad data sup r 0)
      (LocalOdometer.initialState r).2 k=rawInitLocal w r k:=by
  have nh (j:Shared d):GridSharedScore.localHome (J:=J) (M:=M) j≠k:=by
    intro e
    have hh:GridSharedScore.select false k=some j:=(select_spec false k j).mpr (by cases j <;> exact e)
    rw [h] at hh;contradiction
  cases k with
  | inr k=>cases k with
    | inl i=>rfl
    | inr u=>cases u;rfl
  | inl k=>cases k with
    | inr k=>cases k with
      | inl k=>cases k with
        | inl k=>
          cases k <;> try rfl
          all_goals first | exact False.elim (nh .B rfl) | exact False.elim (nh .RT rfl) | exact False.elim (nh .zero rfl) | exact False.elim (nh .one rfl)
        | inr k=>rfl
      | inr k=>cases k with
        | inr k=>rfl
        | inl k=>
          cases k <;> try rfl
          all_goals first | exact False.elim (nh (.ledger false .den) rfl) | exact False.elim (nh (.ledger false .pos) rfl) | exact False.elim (nh (.ledger false .neg) rfl)
    | inl k=>cases k with
      | inr k=>cases k with
        | inl i=>rfl
        | inr i=>cases i;rfl
      | inl k=>cases k with
        | inr k=>
          cases k <;> try rfl
          rename_i i;exact False.elim (nh (.support i) rfl)
        | inl k=>cases k with
          | inr k=>cases k with
            | word p=>cases p <;> rfl
            | work=>rfl
          | inl k=>cases k with
            | inr i=>rfl
            | inl k=>cases k with
              | inr k=>cases k <;> rfl
              | inl k=>cases k with
                | inr k=>
                  cases k <;> try rfl
                  all_goals first | exact False.elim (nh .data rfl) | (rename_i i;exact False.elim (nh (.radix i) rfl))
                | inl k=>cases k with
                  | dest i=>rfl
                  | work=>rfl
                  | source i=>
                    simp [cycleOwners,GridJobIteration.owners,
                      GridLedgerParity.paritySlot,inputFrame,GridJobScoreJoin.separate,GridRankRouteJoin.owners,
                      combined,GridDynamicOwners.owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,
                      stateOf,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,
                      GridOccurrenceStep.vals,RowLookup.tokens,GridOccurrenceStep.tok,rawInitLocal]
                    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
                    · simp [GridOccurrenceLoop.digits,LocalUnaryAddress.tokens]
                    · simp [constants,LocalUnaryAddress.tokens];refine Fin.addCases (fun i=>?_) (fun i=>?_) j <;> simp
end SharpSparseBases.Algorithm.Binary.GridSourceMaster
