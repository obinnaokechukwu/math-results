module
public import SharpSparseBases.WitnessEdgeCount
public import SharpSparseBases.WitnessIndependence
import all SharpSparseBases.WitnessProbability
import all SharpSparseBases.WitnessGreedy

/-! # Actual finite connected component partition and exact product law -/
@[expose] public section
namespace SharpSparseBases
universe u v w
variable {I : Type u} {T : Type v} [DecidableEq I] [DecidableEq T]

def usedSlots (slot : T→Finset I) (S : Finset T) : Finset I := S.biUnion slot

inductive SlotPartition (slot : T→Finset I) : Finset T → List (Finset T) → Prop
  | empty : SlotPartition slot ∅ []
  | leaf {C} : C.Nonempty → SlotConnected slot C → SlotPartition slot C [C]
  | split {A B : Finset T} {L R : List (Finset T)} :
      Disjoint A B → Disjoint (usedSlots slot A) (usedSlots slot B) →
      SlotPartition slot A L → SlotPartition slot B R → SlotPartition slot (A∪B) (L++R)

/-- Every finite test set decomposes into its connected components; distinct
components use disjoint variables. The cut definition is the ordinary finite
connectivity criterion. -/
theorem slotPartition_exists (slot : T→Finset I) (C : Finset T) :
    ∃ cs,SlotPartition slot C cs := by
  classical
  induction C using Finset.strongInductionOn
  rename_i C ih
  by_cases hC : C=∅
  · subst C; exact ⟨[],SlotPartition.empty⟩
  by_cases hc : SlotConnected slot C
  · exact ⟨[C],SlotPartition.leaf (Finset.ne_empty_iff_nonempty.mp hC) hc⟩
  unfold SlotConnected at hc
  push Not at hc
  obtain ⟨A,hA,hAn,hBn,hsep⟩ := hc
  let B := C\A
  have hB : B⊆C := Finset.sdiff_subset
  have hAd : Disjoint A B := Finset.disjoint_sdiff
  have hUB : Disjoint (usedSlots slot A) (usedSlots slot B) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,ha,hi'⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨b,hb,hj'⟩ := Finset.mem_biUnion.mp hj
    have h := Finset.mem_inter.mpr ⟨hi',hj'⟩
    rw [hsep a ha b hb] at h
    exact Finset.notMem_empty _ h
  have hAs : A⊂C := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hA,?_⟩
    intro h; subst C
    simp at hBn
  have hBs : B⊂C := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hB,?_⟩
    intro h
    obtain ⟨a,ha⟩ := hAn
    have hh : a∈B := h.symm ▸ hA ha
    exact (Finset.mem_sdiff.mp hh).2 ha
  obtain ⟨L,hL⟩ := ih A hAs
  obtain ⟨R,hR⟩ := ih B hBs
  have he : A∪B=C := by simp [B,Finset.union_sdiff_of_subset hA]
  exact ⟨L++R,he ▸ SlotPartition.split hAd hUB hL hR⟩

theorem slotPartition_card_sum (slot : T→Finset I) (C : Finset T)
    (cs : List (Finset T)) (h : SlotPartition slot C cs) :
    (cs.map Finset.card).sum = C.card := by
  induction h with
  | empty => simp
  | leaf => simp
  | split hAB _ _ _ hL hR =>
    rw [List.map_append,List.sum_append,hL,hR,Finset.card_union_of_disjoint hAB]

theorem slotPartition_connected (slot : T→Finset I) (C : Finset T)
    (cs : List (Finset T)) (h : SlotPartition slot C cs) :
    ∀ S∈cs,S.Nonempty ∧ SlotConnected slot S := by
  induction h with
  | empty => simp
  | leaf hn hc => intro S hS; simp at hS; subst S; exact ⟨hn,hc⟩
  | split _ _ _ _ hL hR =>
    intro S hS
    rcases List.mem_append.mp hS with hS | hS
    · exact hL S hS
    · exact hR S hS

/-- Shared slots in separated sets add exactly as multigraph edge counts. -/
theorem sharedSlots_union [Fintype I] (slot : T→Finset I) (A B : Finset T)
    (hS : Disjoint (usedSlots slot A) (usedSlots slot B)) :
    sharedSlots slot (A∪B) = sharedSlots slot A ∪ sharedSlots slot B := by
  classical
  ext i
  have he : slotEndpoints slot (A∪B) i = slotEndpoints slot A i ∪ slotEndpoints slot B i := by
    ext t
    simp [slotEndpoints,or_and_right]
  by_cases hi : i∈usedSlots slot A
  · have hn := Finset.disjoint_left.mp hS hi
    have hb : slotEndpoints slot B i=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht',hi'⟩ := Finset.mem_filter.mp ht
      exact hn (Finset.mem_biUnion.mpr ⟨t,ht',hi'⟩)
    simp [sharedSlots,he,hb]
  · have ha : slotEndpoints slot A i=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht',hi'⟩ := Finset.mem_filter.mp ht
      exact hi (Finset.mem_biUnion.mpr ⟨t,ht',hi'⟩)
    simp [sharedSlots,he,ha]

omit [DecidableEq T] in
theorem sharedSlots_subset_used [Fintype I] (slot : T→Finset I) (C : Finset T) :
    sharedSlots slot C⊆usedSlots slot C := by
  classical
  intro i hi
  have hc := (Finset.mem_filter.mp hi).2
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (by omega : 0<(slotEndpoints slot C i).card)
  exact Finset.mem_biUnion.mpr ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩

theorem slotPartition_edge_sum [Fintype I] (slot : T→Finset I) (C : Finset T)
    (cs : List (Finset T)) (h : SlotPartition slot C cs) :
    (cs.map (fun S => (sharedSlots slot S).card)).sum = (sharedSlots slot C).card := by
  induction h with
  | empty => simp [sharedSlots,slotEndpoints]
  | leaf => simp
  | split _ hS _ _ hL hR =>
    rw [List.map_append,List.sum_append,hL,hR,sharedSlots_union slot _ _ hS,
      Finset.card_union_of_disjoint (hS.mono (sharedSlots_subset_used slot _) (sharedSlots_subset_used slot _))]

/-- True product probability over components. Their variable sets are disjoint;
no claim of independence is made for tests inside a component. -/
theorem slotPartition_probability [Fintype I] {α : I→Type w}
    [∀ i,Fintype (α i)] [∀ i,Nonempty (α i)]
    (slot : T→Finset I) (test : T→(∀ i,α i)→Prop) (hdep : TestDepends slot test)
    (C : Finset T) (cs : List (Finset T)) (h : SlotPartition slot C cs) :
    uniformProb (fun draw => ∀ t∈C,test t draw) =
      (cs.map (fun S => uniformProb (fun draw => ∀ t∈S,test t draw))).prod := by
  classical
  induction h with
  | empty =>
    have he : (fun draw : ∀ i,α i => ∀ t∈(∅:Finset T),test t draw) = fun _=>True := by
      funext draw; simp
    rw [he]
    simp [uniformProb,uniformMean_const]
  | leaf => simp
  | @split A B L R hAB hS hL hR ihL ihR =>
    rw [List.map_append,List.prod_append,←ihL,←ihR]
    have he : (fun draw : ∀ i,α i => ∀ t∈A∪B,test t draw) =
        fun draw => (∀ t∈A,test t draw) ∧ (∀ t∈B,test t draw) := by
      funext draw
      apply propext
      simp only [Finset.mem_union]
      constructor
      · intro h; exact ⟨fun t ht => h t (Or.inl ht),fun t ht => h t (Or.inr ht)⟩
      · rintro ⟨hA,hB⟩ t (ht|ht)
        · exact hA t ht
        · exact hB t ht
    rw [he]
    apply uniformProb_independent_slots (usedSlots slot A)
    · intro x y hxy
      constructor <;> intro hx t ht
      · exact (hdep t x y (fun i hi => hxy i (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩))).mp (hx t ht)
      · exact (hdep t x y (fun i hi => hxy i (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩))).mpr (hx t ht)
    · intro x y hxy
      constructor <;> intro hx t ht
      · exact (hdep t x y (fun i hi => hxy i (fun hh => Finset.disjoint_left.mp hS hh (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩)))).mp (hx t ht)
      · exact (hdep t x y (fun i hi => hxy i (fun hh => Finset.disjoint_left.mp hS hh (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩)))).mpr (hx t ht)

end SharpSparseBases
