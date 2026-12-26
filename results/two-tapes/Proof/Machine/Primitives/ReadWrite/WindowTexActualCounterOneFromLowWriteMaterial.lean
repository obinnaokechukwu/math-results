module
public import WindowTexCounterActualArbitrarySlotDecision
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Same true bounded arithmetic strip: value zero and one actual
low digit write produces value one. All high digits are held. -/
theorem texActualCounterOneFromLowWriteMaterial (u : Nat) (positive : 0<u)
    (old new : Nat→Bool) (zero : texSlotCounterValue u old=0)
    (head : new 0=true) (tail : ∀ i<u,0<i → new i=old i) :
    texSlotCounterValue u new=1 :=by
  cases u with
  | zero => omega
  | succ n =>
    rw [texSlotCounterValue] at zero ⊢
    have oldTail : texSlotCounterValue n (fun i=>old (i+1))=0:=by
      cases h:old 0 <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at zero <;> omega
    have same : texSlotCounterValue n (fun i=>new (i+1))=texSlotCounterValue n (fun i=>old (i+1)):=
      texSlotCounterValueCongr n _ _ (fun i hi=>tail (i+1) (by omega) (by omega))
    rw [head,same,oldTail]
    decide

end TwoTapes.Physical.Preparation
