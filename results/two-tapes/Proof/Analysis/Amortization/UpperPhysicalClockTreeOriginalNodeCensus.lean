module
public import UpperPhysicalClockTreeFold
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Schedule

/-- A literal visited internal node from the already measured
recursive ClockTree. Its path is retained as a physical subtree
identity, while the level and row are the canonical ordered
mixed-radix coordinates. -/
structure TexOriginalClockNode where
  path : List Nat
  level : Nat
  row : Nat
  width : Nat
  arity : Nat
  failed : Bool
  deriving DecidableEq

def TexOriginalClockNode.debit (node : TexOriginalClockNode) : Nat :=
  if node.failed then node.arity*node.width else 0

/-- Ordered concatenation of the literal b child census lists. -/
def texClockNodeLists (rows : Nat→List TexOriginalClockNode) : Nat→List TexOriginalClockNode
  | 0 => []
  | n+1 => texClockNodeLists rows n++rows n

/-- Traverse the actual tree, recording precisely its internal-node
failure bits and actual widths and arities. This is data derived from
the same recursive tree, not a separately supplied failure set. -/
def ClockTree.texOriginalNodeRows (path : List Nat) (level row : Nat) : ClockTree→List TexOriginalClockNode
  | .leaf _ _ => []
  | .fork _ _ L b failed kids =>
    ⟨path,level,row,L,b,failed⟩ ::
      texClockNodeLists (fun j=>if hj : j<b then
        (kids ⟨j,hj⟩).texOriginalNodeRows (path++[j]) (level+1) (row*b+j) else []) b

def texOriginalNodeDebitSum (rows : List TexOriginalClockNode) : Nat :=
  (rows.map TexOriginalClockNode.debit).sum

theorem texOriginalNodeDebitSumAppend (a b : List TexOriginalClockNode) :
    texOriginalNodeDebitSum (a++b)=texOriginalNodeDebitSum a+texOriginalNodeDebitSum b := by
  simp only [texOriginalNodeDebitSum,List.map_append,List.sum_append]

theorem texClockNodeListsDebitSum (rows : Nat→List TexOriginalClockNode) (n : Nat) :
    texOriginalNodeDebitSum (texClockNodeLists rows n)=
      clockSum (fun j=>texOriginalNodeDebitSum (rows j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [texClockNodeLists,texOriginalNodeDebitSumAppend,ih,clockSum]

/-- The actual ClockTree's recursive debit is precisely the census
sum of its literal recorded internal failure charges. No failure
can be added or lost at a recursive node or structural fold. -/
theorem ClockTree.texOriginalNodeRowsDebit (t : ClockTree) :
    ∀ (path : List Nat) (level row : Nat),
      texOriginalNodeDebitSum (t.texOriginalNodeRows path level row)=t.debit := by
  induction t with
  | leaf u v =>
    intros
    rfl
  | fork u v L b failed kids ih =>
    intro path level row
    let childRows : Nat→List TexOriginalClockNode := fun j=>if hj : j<b then
      (kids ⟨j,hj⟩).texOriginalNodeRows (path++[j]) (level+1) (row*b+j) else []
    let childDebit : Nat→Nat := fun j=>if hj : j<b then (kids ⟨j,hj⟩).debit else 0
    have equal : ∀ j<b,texOriginalNodeDebitSum (childRows j)=childDebit j := by
      intro j hj
      simp only [childRows,childDebit,dite_eq_left hj]
      exact ih ⟨j,hj⟩ (path++[j]) (level+1) (row*b+j)
    have equalSum : clockSum (fun j=>texOriginalNodeDebitSum (childRows j)) b=clockSum childDebit b := by
      apply Nat.le_antisymm
      · apply clockSum_mono
        intro j hj
        exact Nat.le_of_eq (equal j hj)
      · apply clockSum_mono
        intro j hj
        exact Nat.le_of_eq (equal j hj).symm
    change (if failed then b*L else 0)+texOriginalNodeDebitSum (texClockNodeLists childRows b)=
      (if failed then b*L else 0)+clockSum childDebit b
    rw [texClockNodeListsDebitSum,equalSum]

/-- Every member of the ordered child concatenation belongs to a
literal child index j<b. This is used by the subsequent exact tag
injectivity/geometry proof, not by a probabilistic counting bound. -/
theorem texClockNodeListsMember (rows : Nat→List TexOriginalClockNode) :
    ∀ n node,node∈texClockNodeLists rows n↔∃ j<n,node∈rows j := by
  intro n
  induction n with
  | zero =>
    intro node
    simp [texClockNodeLists]
  | succ n ih =>
    intro node
    rw [texClockNodeLists,List.mem_append,ih]
    constructor
    · intro h
      rcases h with earlier|last
      · obtain ⟨j,hj,inRows⟩ := earlier
        exact ⟨j,by omega,inRows⟩
      · exact ⟨n,by omega,last⟩
    · intro h
      obtain ⟨j,hj,inRows⟩ := h
      by_cases last : j=n
      · subst j
        exact Or.inr inRows
      · exact Or.inl ⟨j,by omega,inRows⟩

end TwoTapes.Schedule
