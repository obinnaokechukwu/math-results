module

public import DoubleCriticalV2.Realization.RootPhaseBitProperty
public import DoubleCritical.Lemma52Contextual
public import DoubleCritical.PhaseTriangleDeficiency

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
section Context
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P]

/-- Conditional manuscript Lemma 4.2 package: the maximum phase is selected internally,
and the graph criticality and chromatic threshold follow from the same H/T/S. -/
theorem lemma42_root_contextual (D : PhaseData V P B K) {p s q h : ℕ}
    (H : D.Conditions p s q h) (T : D.RootTypes H) (S : D.Separators H)
    (hs : s=9*p) (X : Finset V) (hX : X.card≤h)
    (hdef : chi (D.graph.induce (X : Set V)) > loss D.graph (X : Set V)) :
    VertexCritical D.graph ∧ 2 ≤ chi D.graph ∧
      ∃ ρ : P,
        DoubleCritical.ProductIsolation.RequestConditions D.graph (X : Set V) (D.indexedObstruction ρ X) (D.allowedSet ρ X) ∧
        Fintype.card (D.Labels ρ X) ≤ Fintype.card V+h ∧
        Fintype.card (D.ObstructionIndices ρ X) ≤ Fintype.card P+h*(Fintype.card P+h+1) := by
  classical
  have hp := T.specialAtLeastTwo
  have hchi : 2 ≤ chi D.graph := by
    rw [D.chi_exact H hs]
    omega
  have hcritical := D.vertexCritical_of_root_conditions H T S hs
  obtain ⟨ρ,hmax⟩ := D.exists_max_phase X
  rw [D.loss_exact H hs X hX] at hdef
  exact ⟨hcritical,hchi,ρ,D.lemma52_requestConditions H S ρ X hs hp hX hmax hdef,
    D.lemma52_cardinal_bounds H ρ X hX⟩

end Context

theorem split72_root_phase_triangle {K : Type u} {W : Type v} {P : Type w} {B : Type z}
    [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
    [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P]
    (D : PhaseData (K×W) P B K) {p s q : ℕ}
    (H : D.Conditions p s q 3) (T : D.RootTypes H)
    (hs : s=9*p) (hblock : D.block=Prod.fst)
    (ι : Fin 3 ↪ K) (w₀ : W) (hroom : 2*Fintype.card P<Fintype.card W) :
    ∃ C : Set (K×W),chi (D.graph.induce C)=3 ∧ loss D.graph C=1 := by
  classical
  have h01 : ι 0≠ι 1 := fun he=> (by decide : (0:Fin 3)≠1) (ι.injective he)
  have h02 : ι 0≠ι 2 := fun he=> (by decide : (0:Fin 3)≠2) (ι.injective he)
  have h12 : ι 1≠ι 2 := fun he=> (by decide : (1:Fin 3)≠2) (ι.injective he)
  let x : K×W := (ι 0,w₀)
  obtain ⟨wy,hxy,_⟩ := D.split82_cross_block_common_neighbor hblock x x (ι 1) h01 h01 hroom
  let y : K×W := (ι 1,wy)
  obtain ⟨wz,hxz,hyz⟩ := D.split82_cross_block_common_neighbor hblock x y (ι 2) h02 h12 hroom
  let z : K×W := (ι 2,wz)
  have hxya : D.graph.Adj x y := hxy
  have hxza : D.graph.Adj x z := hxz
  have hyza : D.graph.Adj y z := hyz
  let X : Finset (K×W) := {x,y,z}
  have hxyn : x≠y := D.graph.ne_of_adj hxya
  have hxzn : x≠z := D.graph.ne_of_adj hxza
  have hyzn : y≠z := D.graph.ne_of_adj hyza
  have hcard : X.card=3 := by simp [X,hxyn,hxzn,hyzn]
  have hdistinct : ∀ a∈X,∀ b∈X,a.1=b.1→a=b := by
    intro a ha b hb he
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
    all_goals
      first
      | rfl
      | exact (h01 he).elim
      | exact (h01 he.symm).elim
      | exact (h02 he).elim
      | exact (h02 he.symm).elim
      | exact (h12 he).elim
      | exact (h12 he.symm).elim
  have hr : D.recognitionCount X≤1 := by
    unfold recognitionCount
    apply Finset.sup_le
    intro π _
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have he := (D.specialRoot π a (Finset.mem_inter.mp ha).2).trans
      (D.specialRoot π b (Finset.mem_inter.mp hb).2).symm
    rw [hblock] at he
    exact hdistinct a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 he
  obtain ⟨π,hπ⟩ := T.eachVertexSpecial x
  have hsub : ({x}:Finset (K×W)) ⊆ X∩D.special π := by
    intro t ht
    have he : t=x := Finset.mem_singleton.mp ht
    subst t
    exact Finset.mem_inter.mpr ⟨by simp [X],hπ⟩
  have hl := (Finset.card_le_card hsub).trans (D.recognitionCount_ge X π)
  rw [Finset.card_singleton] at hl
  have hrec : D.recognitionCount X=1 := by omega
  refine ⟨(X:Set (K×W)),?_,?_⟩
  · have he : (X:Set (K×W))=({x,y,z}:Set (K×W)) := by ext t; simp [X]
    rw [he]
    exact split82_triangle_chi D.graph x y z hxya hxza hyza
  · rw [D.loss_exact H hs X hcard.le,hrec]

end DoubleCritical.PhaseData
