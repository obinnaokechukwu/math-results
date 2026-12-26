module
public import SharpSparseBases.AlgorithmMachineGridSupportInitSource
public import SharpSparseBases.AlgorithmMachineGridJobBinary
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridDynamicOwners
open Turing ConditionalTM2 StackLinker GridJobs GridLocalPlan
abbrev L (d J:ℕ):ℕ:=J*d
abbrev C (d J:ℕ):ℕ:=constCount (L d J) J
abbrev K (d:ℕ):ℕ:=d+2
inductive Extra (d:ℕ) | axis (i:Fin d) | used | saved | work | flags
deriving DecidableEq,Fintype,Repr
abbrev Bank (d J:ℕ):=GridOccurrenceBinary.Bank (L d J) (C d J) J (K d)⊕Extra d
abbrev Alphabet {d J:ℕ} (_:Bank d J):=Bool
def supportSlot {d J:ℕ}:GridSupportInitLoop.Bank d (L d J)→Bank d J
  | .axis i=>.inr (.axis i)
  | .size i=>.inl (.inl (.inl (.inl (.inr (.radix i.castSucc.succ)))))
  | .slot j=>.inl (.inl (.inl (.inr (.slot j))))
  | .constant j=>.inl (.inl (.inl (.inl (.inl (.source (Fin.natAdd (L d J) (Fin.castAdd (J*2) j)))))))
  | .high j=>.inl (.inl (.inr j))
  | .used=>.inr .used | .saved=>.inr .saved | .work=>.inr .work | .flags=>.inr .flags
def supportLayout (d J:ℕ):Layout (GridSupportInitLoop.Alphabet (D:=d) (L:=L d J)) (Alphabet (d:=d) (J:=J)):=
  ⟨⟨supportSlot,by intro i j h;cases i <;> cases j <;> simp_all [supportSlot]⟩,fun _=>Equiv.refl Bool⟩
def occLayout (d J:ℕ):Layout (GridOccurrenceBinary.Alphabet (L:=L d J) (C:=C d J) (J:=J) (K:=K d))
    (Alphabet (d:=d) (J:=J)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
abbrev tok:=RowLookup.tokens
def constants {d J:ℕ} (fixed:Fin (L d J)→ℕ) (rowLast:Fin (J*2)→ℕ):Fin (C d J)→ℕ:=
  Fin.addCases fixed rowLast
def stateOf {d J:ℕ} (high:Fin (L d J)→ℕ):LocalOdometer.State (L d J):=
  (fun _=>[],fun j=>tok (high j))
def owners {d J:ℕ} (oc:GridOccurrenceBinary.Bank (L d J) (C d J) J (K d)→List Bool)
    (support:Fin d→List ℕ) (flags:List Bool):Bank d J→List Bool
  | .inl j=>oc j
  | .inr (.axis i)=>UnaryRecordLookup.wire (support i)
  | .inr .flags=>flags
  | .inr .used | .inr .saved | .inr .work=>[]
def combined {d J:ℕ} (slots fixed high:Fin (L d J)→ℕ) (rowLast:Fin (J*2)→ℕ)
    (rad:Fin (K d)→ℕ) (data:List Bool) (w:ℕ) (support:Fin d→List ℕ) (flags:List Bool):Bank d J→List Bool:=
  owners (GridOccurrenceBinary.owners (stateOf high) slots (constants fixed rowLast) rad data 0 0 w 0 0) support flags

theorem support_projection {d J:ℕ} (slots fixed high:Fin (L d J)→ℕ) (rowLast:Fin (J*2)→ℕ)
    (rad:Fin (K d)→ℕ) (data:List Bool) (w:ℕ) (support:Fin d→List ℕ) (flags:List Bool):
    project (supportLayout d J) (combined slots fixed high rowLast rad data w support flags)=
      Function.update (GridSupportInitLoop.owners (fun i=>rad i.castSucc.succ) support slots fixed high) .flags flags:=by
  funext j
  cases j <;> simp [project,supportLayout,supportSlot,combined,owners,GridSupportInitLoop.owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,stateOf,constants,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,GridOccurrenceStep.vals]
  all_goals rfl

set_option maxHeartbeats 1200000 in
theorem unchanged_outside {d J:ℕ} (slots f0 f1 h0 h1:Fin (L d J)→ℕ) (rowLast:Fin (J*2)→ℕ)
    (rad:Fin (K d)→ℕ) (data:List Bool) (w:ℕ) (support:Fin d→List ℕ) (flags0 flags1:List Bool)
    (j:Bank d J) (h:∀k:GridSupportInitLoop.Bank d (L d J),j≠supportSlot k):
    combined slots f0 h0 rowLast rad data w support flags0 j=
      combined slots f1 h1 rowLast rad data w support flags1 j:=by
  cases j with
  | inr j=>cases j with
    | flags=>exact False.elim (h .flags rfl)
    | axis i=>rfl
    | used=>rfl
    | saved=>rfl
    | work=>rfl
  | inl j=>cases j with
    | inr j=>cases j with
      | word b=>cases b <;> rfl
      | work=>rfl
    | inl j=>cases j with
      | inr i=>exact False.elim (h (.high i) rfl)
      | inl j=>cases j with
        | inr j=>cases j <;> rfl
        | inl j=>cases j with
          | inr j=>cases j <;> rfl
          | inl j=>cases j with
            | dest j=>rfl
            | work=>rfl
            | source j=>
              revert h
              refine Fin.addCases (fun i=>?_) (fun i=>?_) j
              · intro h
                simp [combined,owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridOccurrenceLoop.digits,stateOf,
                  GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,GridOccurrenceStep.vals]
              · refine Fin.addCases (fun c=>?_) (fun c=>?_) i
                · intro h;exact False.elim (h (.constant c) rfl)
                · intro h
                  simp [combined,owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridOccurrenceStep.owners,
                    LocalRoutedAtom.owners,LocalRouteCopy.owners,GridOccurrenceStep.vals,constants]

end SharpSparseBases.Algorithm.Binary.GridDynamicOwners
