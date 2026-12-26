module
public import UpperPhysicalClockTreeOriginalNodeCensus
import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Operations
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Schedule

/-- Each literal internal node extends its real ancestral child path;
the actual path length is its level. This is a census fact for the
actual tree, independent of its scheduled numerical arity. -/
theorem ClockTree.texOriginalNodeRowsPath (t : ClockTree) :
    ∀ (path : List Nat) (level row : Nat) (node : TexOriginalClockNode),
      node∈t.texOriginalNodeRows path level row →
      ∃ suffix : List Nat,node.path=path++suffix ∧ node.level=level+suffix.length := by
  induction t with
  | leaf u v =>
    intro path level row node mem
    simp [ClockTree.texOriginalNodeRows] at mem
  | fork u v L b failed kids ih =>
    intro path level row node mem
    rw [ClockTree.texOriginalNodeRows,List.mem_cons] at mem
    rcases mem with root|later
    · subst node
      exact ⟨[],by simp,by simp⟩
    · obtain ⟨j,hj,child⟩ := (texClockNodeListsMember _ b node).1 later
      simp only [dite_eq_left hj] at child
      obtain ⟨suffix,hp,hl⟩ := ih ⟨j,hj⟩ (path++[j]) (level+1) (row*b+j) node child
      refine ⟨j::suffix,?_,?_⟩
      · simpa only [List.append_assoc,List.singleton_append] using hp
      · rw [hl,List.length_cons]
        omega

/-- Pairwise distinct real child paths across the literal concatenation
of disjoint child lists. No count/rarity argument is used. -/
theorem texClockNodeListsPairwisePaths (rows : Nat→List TexOriginalClockNode) :
    ∀ n,
      (∀ j<n,(rows j).Pairwise (fun a b=>a.path≠b.path)) →
      (∀ j<n,∀ i<n,j≠i→∀ a∈rows j,∀ b∈rows i,a.path≠b.path) →
      (texClockNodeLists rows n).Pairwise (fun a b=>a.path≠b.path) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact List.Pairwise.nil
  | succ n ih =>
    intro inside across
    rw [texClockNodeLists,List.pairwise_append]
    refine ⟨ih (fun j hj=>inside j (by omega))
      (fun j hj i hi hn a ma b mb=>across j (by omega) i (by omega) hn a ma b mb),inside n (by omega),?_⟩
    intro a ma b mb
    obtain ⟨j,hj,inChild⟩ := (texClockNodeListsMember rows n a).1 ma
    exact across j (by omega) n (by omega) (by omega) a inChild b mb

/-- No internal node path is repeated in the actual recursive census:
a root is not its proper descendant, and different child branches
have different first physical child indices. -/
theorem ClockTree.texOriginalNodeRowsDistinctPaths (t : ClockTree) :
    ∀ (path : List Nat) (level row : Nat),
      (t.texOriginalNodeRows path level row).Pairwise (fun a b=>a.path≠b.path) := by
  induction t with
  | leaf u v =>
    intros
    exact List.Pairwise.nil
  | fork u v L b failed kids ih =>
    intro path level row
    let childRows : Nat→List TexOriginalClockNode := fun j=>if hj : j<b then
      (kids ⟨j,hj⟩).texOriginalNodeRows (path++[j]) (level+1) (row*b+j) else []
    change (⟨path,level,row,L,b,failed⟩::texClockNodeLists childRows b).Pairwise (fun a b=>a.path≠b.path)
    have childPath : ∀ j<b,∀ x∈childRows j,∃ suf : List Nat,x.path=path++(j::suf) := by
      intro j hj x hx
      dsimp only [childRows] at hx
      simp only [dite_eq_left hj] at hx
      obtain ⟨suf,hp,_⟩ := (kids ⟨j,hj⟩).texOriginalNodeRowsPath
        (path++[j]) (level+1) (row*b+j) x hx
      exact ⟨suf,by simpa only [List.append_assoc,List.singleton_append] using hp⟩
    have internal : ∀ j<b,(childRows j).Pairwise (fun a b=>a.path≠b.path) := by
      intro j hj
      dsimp only [childRows]
      rw [dite_eq_left hj]
      exact ih ⟨j,hj⟩ (path++[j]) (level+1) (row*b+j)
    have disjoint : ∀ j<b,∀ i<b,j≠i→∀ x∈childRows j,∀ y∈childRows i,x.path≠y.path := by
      intro j hj i hi ne x hx y hy eq
      obtain ⟨s,hx'⟩ := childPath j hj x hx
      obtain ⟨t,hy'⟩ := childPath i hi y hy
      rw [hx',hy'] at eq
      exact ne (List.cons.inj (List.append_cancel_left eq)).1
    refine List.pairwise_cons.mpr ⟨?_,texClockNodeListsPairwisePaths childRows b internal disjoint⟩
    intro x hx eq
    obtain ⟨j,hj,member⟩ := (texClockNodeListsMember childRows b x).1 hx
    obtain ⟨s,hp⟩ := childPath j hj x member
    change path=x.path at eq
    rw [hp] at eq
    have len := congrArg List.length eq
    simp only [List.length_append,List.length_cons] at len
    omega

theorem ClockTree.texOriginalNodeRowsNodup (t : ClockTree) (path : List Nat) (level row : Nat) :
    (t.texOriginalNodeRows path level row).Nodup :=
  (t.texOriginalNodeRowsDistinctPaths path level row).imp (fun h eq=>h (congrArg TexOriginalClockNode.path eq))

/-- Equal actual paths imply equal literal census nodes, not just
equal lengths or matching observed widths. -/
theorem ClockTree.texOriginalNodeRowsPathInj (t : ClockTree) (path : List Nat) (level row : Nat) :
    Set.InjOn TexOriginalClockNode.path {node : TexOriginalClockNode | node ∈ t.texOriginalNodeRows path level row} := by
  change ∀ ⦃x⦄, x ∈ t.texOriginalNodeRows path level row →
    ∀ ⦃y⦄, y ∈ t.texOriginalNodeRows path level row → x.path=y.path → x=y
  apply List.inj_on_of_nodup_map
  rw [List.Nodup,List.pairwise_map]
  exact t.texOriginalNodeRowsDistinctPaths path level row

end TwoTapes.Schedule
