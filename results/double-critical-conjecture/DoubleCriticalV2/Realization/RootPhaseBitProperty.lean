module

public import DoubleCritical.PhaseBitProperty
public import DoubleCriticalV2.Realization.RootTypeWitnesses

/-! V2 bit property from the root-side witness certificate and independent
type size. Existing V1 Types and PhaseBitProperty remain unchanged. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable (T : D.RootTypes H) (S : D.Separators H) (hs : s=9*p)

omit [Fintype P] [DecidableEq B] [Nonempty P] in
def rootVertexType (x : V) : Bool := T.blockType (D.block x)

omit [Fintype P] [DecidableEq B] [Nonempty P] in
/-- The independent incidence-copy size lower bound, not witnesses of
both types in any one bin. -/
theorem root_type_vertices_card_ge (i : Bool) :
    2*s≤((Finset.univ : Finset V).filter (fun x => D.rootVertexType H T x=i)).card :=
  T.typeVerticesAtLeast i

omit [Fintype P] [DecidableEq B] [Nonempty P] in
include hs in
theorem root_type_nonempty (i : Bool) : (bitNeighborhood (D.rootVertexType H T) i).Nonempty := by
  have hcard := D.root_type_vertices_card_ge H T i
  have hp := T.specialAtLeastTwo
  have hn : 0<((Finset.univ : Finset V).filter (fun x => D.rootVertexType H T x=i)).card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hn
  exact ⟨x,(Finset.mem_filter.mp hx).2⟩

include H T S hs in
theorem vertexCritical_of_root_conditions : VertexCritical D.graph := by
  obtain ⟨π⟩ := ‹Nonempty P›
  have hp : 0 < (D.special π).card := by rw [H.specialCard]; have hh:=T.specialAtLeastTwo; omega
  obtain ⟨v,_⟩ := Finset.card_pos.mp hp
  refine ⟨⟨v⟩,?_⟩
  intro z
  obtain ⟨θ,hθ⟩ := T.eachVertexSpecial z
  have hmax := D.singleton_recognition_max θ hθ
  have he : (({z}:Finset V) ∩ D.special θ).card=1 := by
    have hi : ({z}:Finset V) ∩ D.special θ = {z} :=
      Finset.inter_eq_left.mpr (by intro x hx; simpa [Finset.mem_singleton.mp hx] using hθ)
    rw [hi,Finset.card_singleton]
  have hd := D.deletion_chi_exact H hs ({z}:Finset V) (by simpa using S.hpos)
  have hchi := D.chi_exact H hs
  rw [hmax,he] at hd
  have hpos := T.specialAtLeastTwo
  change chi (deleteVertices D.graph {z})+1=chi D.graph
  have hsingleton : (({z}:Finset V):Set V) = {z} := by simp
  rw [← hsingleton]
  omega

include S hs in
/-- The two clauses of Definition 2.3 follow from the exact optimal-phase
theorem and displayed deletion singleton. -/
theorem bitProperty_of_root_conditions : BitProperty D.graph (D.rootVertexType H T) := by
  classical
  refine ⟨D.vertexCritical_of_root_conditions H T S hs,D.root_type_nonempty H T hs,?_ ,?_⟩
  · intro C
    let C' : (deleteVertices D.graph ((∅:Finset V):Set V)).Coloring (Fin (chi D.graph)) :=
      SimpleGraph.Coloring.mk (fun x => C x.val) (fun h he => C.valid h he)
    obtain ⟨i,hi⟩ := D.root_types_meet_every_color H T C' hs (D.chi_exact H hs)
    refine ⟨i,?_⟩
    intro c
    obtain ⟨x,hxt,hxc⟩ := hi c
    exact ⟨x,hxt,hxc⟩
  · intro i z hz
    obtain ⟨π,w,hzπ,hwπ,hzw,ht⟩ := D.another_special_root_type H T z
    let X : Finset V := {z}
    have hX : X.card≤h := by simpa [X] using S.hpos
    have hXset : (X : Set V) = {z} := by simp [X]
    rw [← hXset]
    have hmax := D.singleton_recognition_max π hzπ
    have hw : w ∈ D.special π \ X := Finset.mem_sdiff.mpr
      ⟨hwπ,fun he => hzw (Finset.mem_singleton.mp he).symm⟩
    let C := D.displayedOptimum H hs π X hX hmax
    have hserve := D.served_by_displayed_optimum H hs π X hX hmax ({w}:Set V)
      (D.displayed_special_singleton_served π X hw)
    have htype : D.rootVertexType H T w=i := ht.symm.trans hz
    obtain ⟨v,hv⟩ := hserve
    refine ⟨C,v,?_⟩
    intro a ha
    have he : a.val=w := Set.mem_singleton_iff.mp (hv a ha)
    exact he.symm ▸ htype

end DoubleCritical.PhaseData
