module
public import SharpSparseBases.WitnessDiagonalCount
public import SharpSparseBases.WitnessPositionAverage

@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u v
variable {U : Type u} {V : Type v} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable {n b k : ℕ}

/-- Sum over actual pattern fibres without dividing by the number of injections. -/
theorem sum_pattern {Ω P : Type*} [Fintype Ω] [DecidableEq P] (pat : Ω→P) (F : P→ℝ) :
    (∑ ω,F (pat ω)) = ∑ p∈Finset.univ.image pat,
      ((Finset.univ.filter fun ω => pat ω=p).card:ℝ)*F p := by
  classical
  let S := (Finset.univ : Finset Ω).image pat
  have hmap : ∀ ω∈(Finset.univ : Finset Ω),pat ω∈S := fun ω _ =>
    Finset.mem_image.mpr ⟨ω,Finset.mem_univ _,rfl⟩
  rw [←Finset.sum_fiberwise_of_maps_to hmap (fun ω=>F (pat ω))]
  apply Finset.sum_congr rfl
  intro p hp
  calc
    _ = ∑ _ω∈(Finset.univ.filter fun ω=>pat ω=p),F p := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [(Finset.mem_filter.mp hω).2]
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

/-- Each axis overlap has at most k edges (the second endpoints are distinct). -/
theorem axisOverlap_card_le (f : U↪Fin b) (g : V↪Fin b) (hV:Fintype.card V=k) :
    (axisOverlap f g).card≤k := by
  rw [axisOverlap_eq_matching,matchingEdges_card,←hV]
  exact Finset.card_le_univ _

theorem realized_pattern_slice_card (f : Fin n→(U↪Fin b)) (g : Fin n→(V↪Fin b))
    (hV:Fintype.card V=k) (i : Fin n) : (axisSlice (coloredOverlap f g) i).card≤k := by
  rw [coloredOverlap_slice]; exact axisOverlap_card_le (f i) (g i) hV

/-- Every realized exact pattern has a corresponding absolute count of physical
injections, not the weaker normalized B^{-e} estimate. -/
theorem realized_pattern_card_bound (hV:Fintype.card V=k)
    (f : Fin n→(U↪Fin b)) (E : Finset (Fin n×(U×V)))
    (hE : E∈(Finset.univ : Finset (Fin n→(V↪Fin b))).image (coloredOverlap f)) :
    ((Finset.univ : Finset (Fin n→(V↪Fin b))).filter fun g=>coloredOverlap f g=E).card ≤
      b^(n*k-E.card) := by
  classical
  obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hE
  have hh := coloredOverlap_exact_card_le hV f E (fun i => hg ▸ realized_pattern_slice_card f g hV i)
  rw [Fintype.card_subtype] at hh
  exact hh

end SharpSparseBases
