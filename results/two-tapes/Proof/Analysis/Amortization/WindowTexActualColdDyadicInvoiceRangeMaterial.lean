module
public import UpperPhysicalConcreteActualDyadicNormalizedLedger
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Same original natural invoice recurrence; the distinguished name
does not import the retired encoding-dependent outer table. -/
def texConcreteEpochInvoiceFrom (cost:Nat→Nat):Nat→Nat→Nat
  | _,0=>0
  | j,n+1=>cost j+texConcreteEpochInvoiceFrom cost (j+1) n

theorem texConcreteEpochInvoiceFromEqOn (f g:Nat→Nat):
    ∀ n j,(∀ i,j≤i→i<j+n→f i=g i)→texConcreteEpochInvoiceFrom f j n=texConcreteEpochInvoiceFrom g j n:=by
  intro n
  induction n with
  | zero=>intros;rfl
  | succ n ih=>
    intro j eq
    change f j+texConcreteEpochInvoiceFrom f (j+1) n=g j+texConcreteEpochInvoiceFrom g (j+1) n
    rw [eq j (by omega) (by omega),ih (j+1) (fun i lo hi=>eq i (by omega) (by omega))]

/-- Exact original chronological invoice = ordinary finite range.
The distinguished recursion has the same literal addition order,
and no retired encoded outer table is imported. -/
theorem texConcreteEpochInvoiceFromRange (cost:Nat→Nat):
    ∀ n j,(Finset.range j).sum cost+texConcreteEpochInvoiceFrom cost j n=
      (Finset.range (j+n)).sum cost:=by
  intro n
  induction n with
  | zero=>intro j;simp only [texConcreteEpochInvoiceFrom,Nat.add_zero]
  | succ n ih=>
    intro j
    have h:=ih (j+1)
    rw [Finset.sum_range_succ] at h
    have eq:j+1+n=j+(n+1):=by omega
    rw [eq] at h
    simpa only [texConcreteEpochInvoiceFrom,Nat.add_assoc] using h

/-- Actual cold16 + actual first unit13 + its fixed boundary allowance
is inserted exactly at zero. Every positive entry is the actual
same selected tree's elapsed invoice plus the fixed boundary price. -/
theorem texConcreteColdDyadicInvoiceRange (price:Nat)(tree:Nat→TwoTapes.Schedule.ClockTree)(S:Nat):
    16+13+price+texConcreteEpochInvoiceFrom (fun i=>(tree i).elapsed+price*2^i) 1 S=
      (Finset.range (1+S)).sum (TwoTapes.Schedule.texConcreteEpochWholeCost price tree):=by
  let cost:=TwoTapes.Schedule.texConcreteEpochWholeCost price tree
  have e:=texConcreteEpochInvoiceFromRange cost S 1
  have rest:texConcreteEpochInvoiceFrom cost 1 S=
      texConcreteEpochInvoiceFrom (fun i=>(tree i).elapsed+price*2^i) 1 S:=by
    apply texConcreteEpochInvoiceFromEqOn
    intro i il _
    simp [cost,TwoTapes.Schedule.texConcreteEpochWholeCost,Nat.ne_of_gt (show 0<i by omega)]
  rw [rest] at e
  have head : (Finset.range 1).sum cost=16+13+price := by
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,Nat.zero_add,
      cost,TwoTapes.Schedule.texConcreteEpochWholeCost,ite_true]
  rw [head] at e
  exact e

end TwoTapes.Physical.Preparation
