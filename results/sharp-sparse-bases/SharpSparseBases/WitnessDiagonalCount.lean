module
public import SharpSparseBases.WitnessAxisPattern
@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u v
variable {U : Type u} {V : Type v} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable {b k n : ℕ}
theorem axisOverlap_exact_card_le (hV : Fintype.card V=k) (f : U ↪ Fin b) (E : Finset (U×V)) :
    Fintype.card {g : V ↪ Fin b // axisOverlap f g=E} ≤ b^(k-E.card) := by
  classical
  by_cases h : ∃ g : V ↪ Fin b,axisOverlap f g=E
  · obtain ⟨g₀,hg₀⟩ := h
    let D := actualSlotDomain f g₀
    let m := actualSlotPartner f g₀
    have he : E=matchingEdges D m := hg₀.symm.trans (axisOverlap_eq_matching f g₀)
    have hm : E.card=D.card := by rw [he,matchingEdges_card]
    have hMap : {g : V ↪ Fin b // axisOverlap f g=E} ↪ exactSlotMatch f D m := by
      refine ⟨fun g => ⟨g.val,?_,?_⟩,?_⟩
      · intro v
        have hh : (m v,v.val)∈E := he.symm ▸ (matchingEdges_mem D m _ _).mpr ⟨v.property,rfl⟩
        rw [←g.property,axisOverlap] at hh
        exact ((Finset.mem_filter.mp hh).2).symm
      · intro v hv
        obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hv
        have hE : (u,v.val)∈E := g.property ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
        rw [he,matchingEdges_mem] at hE
        obtain ⟨hj,_⟩ := hE
        exact v.property hj
      · intro g h he'
        exact Subtype.ext (congrArg (fun g : exactSlotMatch f D m => g.val) he')
    have hle := Fintype.card_le_of_embedding hMap
    rw [exactSlotMatch_card,hV] at hle
    rw [hm]
    exact hle.trans ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))
  · push Not at h
    have hn : IsEmpty {g : V ↪ Fin b // axisOverlap f g=E} := ⟨fun g=>h g.val g.property⟩
    let _ := hn
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

/-- Cardinality of all injections realizing a coloured pattern: every edge
fixes a distinct slot, and the remaining slots have at most b choices. -/
theorem coloredOverlap_exact_card_le (hV : Fintype.card V=k)
    (f : Fin n→(U ↪ Fin b)) (E : Finset (Fin n×(U×V)))
    (hE : ∀ i,(axisSlice E i).card≤k) :
    Fintype.card {g : Fin n→(V ↪ Fin b) // coloredOverlap f g=E} ≤ b^(n*k-E.card) := by
  classical
  let P := fun i (g : V ↪ Fin b) => axisOverlap (f i) g=axisSlice E i
  have he (g : Fin n→(V ↪ Fin b)) : coloredOverlap f g=E ↔ ∀ i,P i (g i) := by
    constructor
    · intro h i; unfold P; rw [←h,coloredOverlap_slice]
    · intro h
      ext p
      obtain ⟨i,p⟩ := p
      have hh := congrArg (fun S : Finset (U×V)=>p∈S) (h i)
      simpa [P,coloredOverlap,axisOverlap,axisSlice] using (Iff.of_eq hh)
  let e : {g : Fin n→(V ↪ Fin b) // coloredOverlap f g=E} ≃
      (∀ i,{g : V ↪ Fin b // P i g}) :=
    ⟨fun g i => ⟨g.val i,(he g.val).mp g.property i⟩,
      fun g => ⟨fun i=>(g i).val,(he _).mpr (fun i=>(g i).property)⟩,
      fun g=>Subtype.ext rfl,fun g=>funext fun i=>Subtype.ext rfl⟩
  rw [Fintype.card_congr e,Fintype.card_pi]
  have hsum : ∑ i : Fin n,(k-(axisSlice E i).card) = n*k-E.card := by
    have hh : (∑ i : Fin n,(k-(axisSlice E i).card)) + E.card = n*k := by
      rw [←axisSlice_card_sum E,←Finset.sum_add_distrib]
      have h (i : Fin n) : k-(axisSlice E i).card+(axisSlice E i).card=k := Nat.sub_add_cancel (hE i)
      simp [h]
    omega
  calc
    _ ≤ ∏ i : Fin n,b^(k-(axisSlice E i).card) :=
      Finset.prod_le_prod (fun i _=>axisOverlap_exact_card_le hV (f i) _)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum,hsum]

end SharpSparseBases
