module
public import SharpSparseBases.WitnessPeeling

/-! # Counting coloured edges by their actual shared slot -/
@[expose] public section
namespace SharpSparseBases
universe u v
variable {I : Type u} {T : Type v} [DecidableEq I] [DecidableEq T]

def slotEndpoints (slot : T→Finset I) (C : Finset T) (i : I) : Finset T :=
  C.filter fun t => i∈slot t

/-- Each shared draw gives one coloured edge with two endpoints. -/
def sharedSlots [Fintype I] (slot : T→Finset I) (C : Finset T) : Finset I :=
  Finset.univ.filter fun i => 2 ≤ (slotEndpoints slot C i).card

theorem slotEndpoints_card_le_two (slot : T→Finset I) (C : Finset T)
    (hDegree : SlotDegreeTwo slot C) (i : I) :
    (slotEndpoints slot C i).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ (slotEndpoints slot C i).card by omega)
  obtain ⟨a,b,c,hab,hac,hbc,hS'⟩ : ∃ a b c, a≠b ∧ a≠c ∧ b≠c ∧ S={a,b,c} := by
    rw [Finset.card_eq_three] at hcard
    exact hcard
  have ha := Finset.mem_filter.mp (hS (show a∈S by simp [hS']))
  have hb := Finset.mem_filter.mp (hS (show b∈S by simp [hS']))
  have hc := Finset.mem_filter.mp (hS (show c∈S by simp [hS']))
  exact hDegree a ha.1 b hb.1 c hc.1 hab hac hbc ⟨i,ha.2,hb.2,hc.2⟩

theorem sharedSlots_card_endpoint [Fintype I] (slot : T→Finset I) (C : Finset T)
    (hDegree : SlotDegreeTwo slot C) {i : I} (hi : i∈sharedSlots slot C) :
    (slotEndpoints slot C i).card = 2 :=
  le_antisymm (slotEndpoints_card_le_two slot C hDegree i) (Finset.mem_filter.mp hi).2

/-- An edge's two endpoint counts sum to two, even if other edges join the same pair. -/
theorem sharedSlots_incidence_count [Fintype I] (slot : T→Finset I) (C : Finset T)
    (hDegree : SlotDegreeTwo slot C) :
    ∑ t∈C,(slot t ∩ sharedSlots slot C).card = 2*(sharedSlots slot C).card := by
  classical
  have he (t : T) : (slot t ∩ sharedSlots slot C).card =
      ∑ i∈sharedSlots slot C, if i∈slot t then 1 else 0 := by
    rw [←Finset.sum_filter]
    have h : (sharedSlots slot C).filter (fun i => i∈slot t) = slot t ∩ sharedSlots slot C := by
      ext i; simp [and_comm]
    rw [h]; simp
  simp only [he]
  rw [Finset.sum_comm]
  have h (i : I) (hi : i∈sharedSlots slot C) :
      (∑ t ∈ C, if i∈slot t then 1 else 0) = 2 := by
    rw [←Finset.sum_filter]
    simpa [slotEndpoints] using sharedSlots_card_endpoint slot C hDegree hi
  rw [Finset.sum_congr rfl h]
  simp
  omega

/-- Every vertex in a nontrivial connected component is incident with a shared
slot, so v≤2e. -/
theorem connected_card_le_twice_edges [Fintype I] (slot : T→Finset I) (C : Finset T)
    (hDegree : SlotDegreeTwo slot C) (hConn : SlotConnected slot C) (hC : 2≤C.card) :
    C.card ≤ 2*(sharedSlots slot C).card := by
  classical
  have hpos (t : T) (ht : t∈C) : 1 ≤ (slot t ∩ sharedSlots slot C).card := by
    have hA : ({t} : Finset T) ⊆ C := by simp [ht]
    have hB : (C\{t}).Nonempty := by
      have he : (C\{t}).card = C.card-1 := Finset.card_sdiff_of_subset hA
      exact Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,r,hr,s,hs⟩ := hConn {t} hA (Finset.singleton_nonempty _) hB
    have hq' := Finset.mem_singleton.mp hq
    subst q
    have hs' := Finset.mem_inter.mp hs
    have hR := Finset.mem_sdiff.mp hr
    have hne : t≠r := fun h => hR.2 (by simp [h])
    have hsub : ({t,r}:Finset T)⊆slotEndpoints slot C s := by
      intro q hq
      rcases Finset.mem_insert.mp hq with h | h
      · subst q; exact Finset.mem_filter.mpr ⟨ht,hs'.1⟩
      · have he := Finset.mem_singleton.mp h; subst q
        exact Finset.mem_filter.mpr ⟨hR.1,hs'.2⟩
    have hcard : 2 ≤ (slotEndpoints slot C s).card := by
      simpa [hne] using Finset.card_le_card hsub
    exact Finset.card_pos.mpr ⟨s,Finset.mem_inter.mpr ⟨hs'.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcard⟩⟩⟩
  calc
    C.card = ∑ _t∈C,1 := by simp
    _ ≤ ∑ t∈C,(slot t∩sharedSlots slot C).card := Finset.sum_le_sum hpos
    _ = _ := sharedSlots_incidence_count slot C hDegree

/-- For a closed component all slots have an opposite endpoint: dv=2e. -/
theorem closed_card_mul [Fintype I] (slot : T→Finset I) (C : Finset T) (m : ℕ)
    (hm : ∀ t∈C,(slot t).card=m) (hDegree : SlotDegreeTwo slot C)
    (hclosed : ∀ t∈C,slot t⊆sharedSlots slot C) :
    m*C.card = 2*(sharedSlots slot C).card := by
  classical
  rw [←sharedSlots_incidence_count slot C hDegree]
  have h (t : T) (ht : t∈C) : (slot t∩sharedSlots slot C).card=m := by
    rw [Finset.inter_eq_left.mpr (hclosed t ht),hm t ht]
  rw [Finset.sum_congr rfl h]
  simp [mul_comm]

end SharpSparseBases
