module

public import DoubleCriticalV2.Realization.PublicRequestFacts
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {β : K→Bool} {p s q h : ℕ}
variable {k : ℕ} (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem public_outside_singleton_unserved (π : P) (f : B↪Fin k)
    (G : D.PublicFollow β q C π f) (hq : 32<q)
    {z : V} (hz : z∉D.special π) : ¬D.ServesLabel C {z} := by
  classical
  rintro ⟨c,_,hsub⟩
  by_cases hc : c∈Set.range f
  · obtain ⟨b,rfl⟩ := hc
    have hcard := (G.binSize b).trans (Finset.card_le_card hsub)
    rw [Finset.card_singleton] at hcard
    omega
  · obtain ⟨x,hx,hm⟩ := G.specialRepresentative c hc
    exact hz (Finset.mem_singleton.mp (hsub hm) ▸ hx)

omit [DecidableEq P] [DecidableEq B] in
theorem public_foreign_remainder_unserved
    (F : D.PublicRequestFacts β p s q h) (ρ π : P) (X : Finset V)
    (hne : π≠ρ) (f : B↪Fin k) (G : D.PublicFollow β q C π f) (hq : 32<q)
    {L : Finset V} (hL : L∈D.remainders ρ X) (hd : Disjoint L (D.special π)) :
    ¬D.ServesLabel C L := by
  classical
  rintro ⟨c,_,hsub⟩
  by_cases hc : c∈Set.range f
  · obtain ⟨b,rfl⟩ := hc
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hL
    have hi : D.classVertices C (f b) ⊆ D.bin π b ∩ D.bin ρ a := by
      intro x hx
      refine Finset.mem_inter.mpr ⟨G.binSubset b hx,?_⟩
      have hx' := hsub hx
      rw [←ha] at hx'
      exact (Finset.mem_sdiff.mp hx').1
    have hcard := (G.binSize b).trans ((Finset.card_le_card hi).trans
      (F.crossBinIntersection π ρ b a hne))
    omega
  · obtain ⟨x,hx,hm⟩ := G.specialRepresentative c hc
    exact Finset.disjoint_left.mp hd (hsub hm) hx

omit [DecidableEq P] [DecidableEq B] in
theorem public_other_obstruction_unserved
    (F : D.PublicRequestFacts β p s q h) (ρ π : P) (X : Finset V)
    (hne : π≠ρ) (f : B↪Fin k) (G : D.PublicFollow β q C π f) (hq : 32<q)
    {L : Finset V} (hL : L∈D.otherObstruction ρ X π) :
    ¬D.ServesLabel C L := by
  classical
  rcases Finset.mem_union.mp hL with h₁|h₂
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h₁
    exact D.public_outside_singleton_unserved C π f G hq (Finset.mem_sdiff.mp hz).2
  · exact D.public_foreign_remainder_unserved C F ρ π X hne f G hq
      (Finset.mem_filter.mp h₂).1 (Finset.mem_filter.mp h₂).2

variable (ρ : P) (X : Finset V) (f : B↪Fin k)
variable (G : D.PublicFollow β q C ρ f)

include G in
omit [Fintype P] [DecidableEq P] in
/-- If a remainder is served, its serving color is exactly the
one named by that bin. No witness or assignment certificate. -/
theorem public_served_remainder_color (b : B)
    (hs : D.ServesLabel C (D.bin ρ b \ X)) :
    D.classVertices C (f b) ⊆ D.bin ρ b \ X := by
  classical
  obtain ⟨c,⟨v,hv⟩,hsub⟩ := hs
  by_cases hc : c∈Set.range f
  · obtain ⟨a,rfl⟩ := hc
    have he : a=b := by
      by_contra hn
      exact Finset.disjoint_left.mp (D.binsDisjoint ρ a b hn)
        (G.binSubset a hv) (Finset.mem_sdiff.mp (hsub hv)).1
    subst a
    exact hsub
  · obtain ⟨w,hw,hwc⟩ := G.specialRepresentative c hc
    exact (Finset.disjoint_left.mp (D.specialBinDisjoint ρ b)
      hw (Finset.mem_sdiff.mp (hsub hwc)).1).elim

include G in
omit [Fintype P] [DecidableEq P] in
theorem public_ordinary_target_not_bin_color (y : V) (hy : y∈D.ordinaryTarget ρ X)
    (hall : ∀ L∈D.targetRequests ρ X,D.ServesLabel C L) :
    D.colorOn C y∉Set.range f := by
  classical
  intro hcol
  obtain ⟨b,hb⟩ := hcol
  have hymem := (D.class_emptyDeletion_iff C y (f b)).mpr hb.symm
  have hyb := G.binSubset b hymem
  have hrel : b∈D.relevantBins ρ X := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,⟨y,Finset.mem_inter.mpr ⟨hyb,hy⟩⟩⟩
  have hrem : D.bin ρ b \ X ∈ D.targetRequests ρ X :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,hrel,rfl⟩)
  have hsub := D.public_served_remainder_color C ρ X f G b (hall _ hrem)
  exact (Finset.mem_sdiff.mp (hsub hymem)).2 (Finset.mem_sdiff.mp hy).1

include G in
omit [Fintype P] [DecidableEq P] in
theorem public_target_representative_in_X (y : V) (hy : y∈X)
    (hall : ∀ L∈D.targetRequests ρ X,D.ServesLabel C L) :
    ∃ a∈X∩D.special ρ,D.colorOn C y=D.colorOn C a := by
  classical
  by_cases hys : y∈D.special ρ
  · exact ⟨y,Finset.mem_inter.mpr ⟨hy,hys⟩,rfl⟩
  · have hyY : y∈D.ordinaryTarget ρ X := Finset.mem_sdiff.mpr ⟨hy,hys⟩
    have hno := D.public_ordinary_target_not_bin_color C ρ X f G y hyY hall
    obtain ⟨a,has,hac⟩ := G.specialRepresentative (D.colorOn C y) hno
    have hsame : D.colorOn C y=D.colorOn C a :=
      ((D.class_emptyDeletion_iff C a _).mp hac).symm
    have haX : a∈X := by
      by_contra hn
      have hbad : a∈D.badSpecials ρ X := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨has,hn⟩,⟨y,hyY,D.not_adj_same_color C hsame.symm⟩⟩
      have hreq : ({a}:Finset V)∈D.targetRequests ρ X :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,hbad,rfl⟩)
      have hsub := D.serves_singleton_forces_own_class C (hall _ hreq)
      have hymem := (D.class_emptyDeletion_iff C y (D.colorOn C a)).mpr hsame
      exact hys (Finset.mem_singleton.mp (hsub hymem) ▸ has)
    exact ⟨a,Finset.mem_inter.mpr ⟨haX,has⟩,hsame⟩

include G in
omit [Fintype P] [DecidableEq P] in
theorem public_target_phase_some_request_fails
    (hdef : chi (D.graph.induce (X : Set V))>(X∩D.special ρ).card) :
    ∃ L∈D.targetRequests ρ X,¬D.ServesLabel C L := by
  classical
  by_contra hn
  have hall : ∀ L∈D.targetRequests ρ X,D.ServesLabel C L := by
    intro L hL
    by_contra hno
    exact hn ⟨L,hL,hno⟩
  let A := (X∩D.special ρ).image (D.colorOn C)
  let E : (D.graph.induce (X : Set V)).Coloring A := SimpleGraph.Coloring.mk
    (fun y => ⟨D.colorOn C y.val,by
      obtain ⟨a,ha,he⟩ := D.public_target_representative_in_X C ρ X f G y.val y.property hall
      exact Finset.mem_image.mpr ⟨a,ha,he.symm⟩⟩)
    (fun hadj he => D.not_adj_same_color C (congrArg Subtype.val he) hadj)
  have hupper : chi (D.graph.induce (X : Set V))≤A.card := by
    simpa using chi_le_of_coloring (D.graph.induce (X : Set V)) E
  exact (Nat.not_lt_of_ge (hupper.trans Finset.card_image_le)) hdef

end DoubleCritical.PhaseData
