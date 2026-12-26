module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualFitPrefixFailed {k : Nat} (m : Nat) (used head : Fin k→Nat) (done : Nat) : Bool :=
  (List.finRange k).any (fun j=>decide (j.val<done ∧ ¬(2*m+used j≤head j∧head j≤4*m+used j)))

theorem texOriginalActualFitPrefixFailedRead {k : Nat} (m : Nat) (used head : Fin k→Nat) (done : Nat) :
    texOriginalActualFitPrefixFailed m used head done=true ↔
      ∃ j : Fin k,j.val<done ∧ ¬(2*m+used j≤head j∧head j≤4*m+used j) := by
  unfold texOriginalActualFitPrefixFailed
  rw [List.any_eq_true]
  constructor
  · intro h
    obtain ⟨j,_,hj⟩:=h
    exact ⟨j,decide_eq_true_eq.mp hj⟩
  · intro h
    obtain ⟨j,hj⟩:=h
    exact ⟨j,List.mem_finRange j,decide_eq_true_eq.mpr hj⟩

theorem texOriginalActualFitPrefixFailedStep {k : Nat} (m : Nat) (used head : Fin k→Nat) (j : Fin k) :
    texOriginalActualFitPrefixFailed m used head (j.val+1)=
      (texOriginalActualFitPrefixFailed m used head j.val || !decide (2*m+used j≤head j∧head j≤4*m+used j)) := by
  have forward : (∃ l : Fin k,l.val<j.val+1 ∧ ¬(2*m+used l≤head l∧head l≤4*m+used l)) ↔
      ((∃ l : Fin k,l.val<j.val ∧ ¬(2*m+used l≤head l∧head l≤4*m+used l)) ∨
        ¬(2*m+used j≤head j∧head j≤4*m+used j)) := by
    constructor
    · intro h
      obtain ⟨l,lt,bad⟩:=h
      by_cases same:l=j
      · subst l; exact Or.inr bad
      · exact Or.inl ⟨l,by have neq:l.val≠j.val:=fun e=>same (Fin.ext e); omega,bad⟩
    · intro h
      rcases h with old|bad
      · obtain ⟨l,lt,bad⟩:=old; exact ⟨l,by omega,bad⟩
      · exact ⟨j,by omega,bad⟩
  apply Bool.eq_iff_iff.mpr
  rw [texOriginalActualFitPrefixFailedRead,Bool.or_eq_true,texOriginalActualFitPrefixFailedRead]
  have flip : (!decide (2*m+used j≤head j∧head j≤4*m+used j))=true ↔
      ¬(2*m+used j≤head j∧head j≤4*m+used j) := by
    by_cases fit : 2*m+used j≤head j∧head j≤4*m+used j <;> simp [fit]
  rw [flip]
  exact forward

end TwoTapes.Physical.Preparation
