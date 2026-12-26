module
public import UpperPhysicalClockTreeOriginalCanonicalTags
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace TwoTapes.Schedule

/-- The finite set of actual internal recursive nodes, derived from
the literal census with proved no duplicate physical paths. -/
def ClockTree.texOriginalNodes (t : ClockTree) : Finset TexOriginalClockNode :=
  (t.texOriginalNodeRows [] 0 0).toFinset

theorem ClockTree.texOriginalNodesDebit (t : ClockTree) :
    t.texOriginalNodes.sum TexOriginalClockNode.debit=t.debit := by
  unfold ClockTree.texOriginalNodes
  rw [List.sum_toFinset _ (t.texOriginalNodeRowsNodup [] 0 0)]
  exact t.texOriginalNodeRowsDebit [] 0 0

/-- These are precisely the tag-injection and bounded-row clauses
the existing normalized canonical theorem expects, for the actual
finite set from the actual scheduled ClockTree. -/
theorem ClockTree.TexCanonicalShape.texOriginalNodesTagAndGeometry
    {H : Nat} {width arity rows : Nat→Nat} {t : ClockTree}
    (shape : ClockTree.TexCanonicalShape H width arity 0 t)
    (root : 0<rows 0) (recurrence : ∀ level<H,rows (level+1)=rows level*arity level) :
    Set.InjOn texOriginalClockNodeTag (↑t.texOriginalNodes : Set TexOriginalClockNode) ∧
    (∀ x∈t.texOriginalNodes,
      x.level<H ∧ x.row<rows x.level ∧ x.width=width x.level ∧ x.arity=arity x.level) := by
  obtain ⟨geometry,injective⟩ := shape.texOriginalNodeTagAndGeometry root recurrence
  constructor
  · intro x hx y hy eq
    change x∈t.texOriginalNodes at hx
    change y∈t.texOriginalNodes at hy
    exact injective x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) eq
  · intro x hx
    exact geometry x (List.mem_toFinset.mp hx)

/-- Exact debit sum in the normalized theorem's real coefficient
convention, with actual node arity and width identified by the
genuine scheduled geometry. No separate arbitrary debit array. -/
theorem ClockTree.TexCanonicalShape.texOriginalNodesRealDebit
    {H : Nat} {width arity rows : Nat→Nat} {t : ClockTree}
    (shape : ClockTree.TexCanonicalShape H width arity 0 t)
    (root : 0<rows 0) (recurrence : ∀ level<H,rows (level+1)=rows level*arity level) :
    (t.debit:ℝ)=t.texOriginalNodes.sum
      (fun node=>if node.failed then ((arity node.level*width node.level:Nat):ℝ) else 0) := by
  have eq := t.texOriginalNodesDebit
  rw [←eq,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro node member
  obtain ⟨_,_,hw,ha⟩ := (shape.texOriginalNodesTagAndGeometry root recurrence).2 node member
  unfold TexOriginalClockNode.debit
  rw [hw,ha]
  cases node.failed <;> simp

end TwoTapes.Schedule
