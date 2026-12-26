module
public import SharpSparseBases.WeightedMarked
public import SharpSparseBases.WitnessMatchPartition

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedMarked

/-- The actual required column set at a physical sampled slot; dormant slots
have the full column set as requirement. -/
noncomputable def slotRequirement {U V : Type*} [Fintype U] [Fintype V]
    {N b : ℕ} (f : U ↪ Fin b) (g : V ↪ Fin b)
    (S : U → Finset (Fin N)) (T : V → Finset (Fin N)) (q : Fin b) : Finset (Fin N) :=
  (Finset.univ.filter fun n => (∀ u, f u=q → n∈S u) ∧ (∀ v,g v=q → n∈T v))

theorem slotRequirement_first {U V : Type*} [Fintype U] [Fintype V]
    {N b : ℕ} (f : U ↪ Fin b) (g : V ↪ Fin b)
    (S : U → Finset (Fin N)) (T : V → Finset (Fin N))
    (u : U) (h : f u ∉ injectionSlots g) :
    slotRequirement f g S T (f u) = S u := by
  classical
  ext n
  simp only [slotRequirement, Finset.mem_filter, Finset.mem_univ,true_and]
  constructor
  · intro hh
    exact hh.1 u rfl
  · intro hn
    refine ⟨?_,?_⟩
    · intro u' he
      rwa [f.injective he]
    · intro v he
      exact (h (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,he⟩)).elim

theorem slotRequirement_second {U V : Type*} [Fintype U] [Fintype V]
    {N b : ℕ} (f : U ↪ Fin b) (g : V ↪ Fin b)
    (S : U → Finset (Fin N)) (T : V → Finset (Fin N))
    (v : V) (h : g v ∉ injectionSlots f) :
    slotRequirement f g S T (g v) = T v := by
  classical
  ext n
  simp only [slotRequirement, Finset.mem_filter, Finset.mem_univ,true_and]
  constructor
  · intro hh
    exact hh.2 v rfl
  · intro hn
    refine ⟨?_,?_⟩
    · intro u he
      exact (h (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,he⟩)).elim
    · intro v' he
      rw [g.injective he]; exact hn

theorem slotRequirement_matched {U V : Type*} [Fintype U] [Fintype V]
    {N b : ℕ} (f : U ↪ Fin b) (g : V ↪ Fin b)
    (S : U → Finset (Fin N)) (T : V → Finset (Fin N))
    (u : U) (v : V) (h : f u = g v) :
    slotRequirement f g S T (g v) = S u ∩ T v := by
  classical
  ext n
  simp only [slotRequirement,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
  constructor
  · intro hh
    exact ⟨hh.1 u h,hh.2 v rfl⟩
  · intro hn
    refine ⟨?_,?_⟩
    · intro u' he
      rw [f.injective (he.trans h.symm)]; exact hn.1
    · intro v' he
      rw [g.injective he]; exact hn.2

theorem slotRequirement_unoccupied {U V : Type*} [Fintype U] [Fintype V]
    {N b : ℕ} (f : U ↪ Fin b) (g : V ↪ Fin b)
    (S : U → Finset (Fin N)) (T : V → Finset (Fin N)) (q : Fin b)
    (h : q ∉ injectionSlots f ∪ injectionSlots g) :
    slotRequirement f g S T q = Finset.univ := by
  classical
  ext n
  simp only [slotRequirement,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  constructor
  · intro u he
    exact (h (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,he⟩))).elim
  · intro v he
    exact (h (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,he⟩))).elim

theorem slotRequirement_probability {U V : Type*} [Fintype U] [Fintype V]
    {N b : ℕ} (hN : 0<N) (f : U ↪ Fin b) (g : V ↪ Fin b)
    (S : U → Finset (Fin N)) (T : V → Finset (Fin N)) :
    average (fun Y : Sample N b=>indicator ((∀u,Y (f u) ∈ S u) ∧ ∀v,Y (g v)∈T v)) =
    ∏ q,((slotRequirement f g S T q).card:ℝ)/N := by
  classical
  rw [←require_probability hN]
  congr 1
  funext Y
  congr 1
  apply propext
  constructor
  · rintro ⟨hS,hT⟩ q
    simp only [slotRequirement,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro u he
      rw [←he]
      exact hS u
    · intro v he
      rw [←he]
      exact hT v
  · intro hh
    constructor
    · intro u
      exact ((Finset.mem_filter.mp (hh (f u))).2).1 u rfl
    · intro v
      exact ((Finset.mem_filter.mp (hh (g v))).2).2 v rfl

/-- Exact fixed-injection overlap law: only matched physical slots share draws. -/
theorem fixed_overlap_probability {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {N b : ℕ} (hN : 0<N) (f : U ↪ Fin b) (g : V ↪ Fin b)
    (S : U → Finset (Fin N)) (T : V → Finset (Fin N))
    (D : Finset V) (m : {v // v∈D} ↪ U)
    (hm : ∀ v : {v // v∈D}, f (m v)=g v.val)
    (hD : ∀ v, v∈D ↔ g v∈injectionSlots f) :
    average (fun Y : Sample N b=>indicator ((∀u,Y (f u) ∈ S u) ∧ ∀v,Y (g v)∈T v)) =
      (∏ u ∈ Finset.univ.filter (fun u=> f u∉injectionSlots g), ((S u).card:ℝ)/N) *
      (∏ v ∈ Finset.univ.filter (fun v=> v∉D), ((T v).card:ℝ)/N) *
      (∏ v : {v // v∈D}, ((S (m v) ∩ T v.val).card:ℝ)/N) := by
  classical
  rw [slotRequirement_probability hN f g S T]
  let R (q : Fin b) : ℝ := ((slotRequirement f g S T q).card:ℝ)/N
  have hu : ∏ q ∈ injectionSlots f ∪ injectionSlots g, R q = ∏ q, R q := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro q _ hq
    simp [R,slotRequirement_unoccupied f g S T q hq,show (N:ℝ)≠0 by positivity]
  change (∏ q,R q)=_
  rw [←hu,←Finset.sdiff_union_self_eq_union,Finset.prod_union Finset.disjoint_sdiff.symm]
  have hleft : injectionSlots f \ injectionSlots g =
      (Finset.univ.filter (fun u=> f u∉injectionSlots g)).map f := by
    ext q
    constructor
    · intro hq
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp h1
      exact Finset.mem_map.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,rfl⟩
    · intro hq
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hq
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩,(Finset.mem_filter.mp hu).2⟩
  have hf : (∏ q ∈ injectionSlots f \ injectionSlots g,R q)=
      ∏ u ∈ Finset.univ.filter (fun u=> f u∉injectionSlots g), ((S u).card:ℝ)/N := by
    rw [hleft,Finset.prod_map]
    apply Finset.prod_congr rfl
    intro u hu
    simp [R,slotRequirement_first f g S T u (Finset.mem_filter.mp hu).2]
  rw [hf]
  have hg : (∏ q ∈ injectionSlots g,R q)=
      (∏ v ∈ Finset.univ.filter (fun v=> v∉D), ((T v).card:ℝ)/N) *
      (∏ v : {v // v∈D}, ((S (m v) ∩ T v.val).card:ℝ)/N) := by
    rw [injectionSlots,Finset.prod_map]
    have hsplit : (∏ v,R (g v)) = (∏ v ∈ Finset.univ \ D,R (g v))*(∏ v∈D,R (g v)) :=
      (Finset.prod_sdiff (Finset.subset_univ D)).symm
    rw [hsplit]
    congr 1
    · apply Finset.prod_congr (by ext v; simp)
      intro v hv
      have hn : g v∉injectionSlots f := fun h=> (Finset.mem_filter.mp hv).2 ((hD v).mpr h)
      simp [R,slotRequirement_second f g S T v hn]
    · rw [←Finset.prod_attach]
      change (∏ v : {v // v∈D},R (g v.val))=_
      apply Finset.prod_congr rfl
      intro v _
      simp [R,slotRequirement_matched f g S T (m v) v.val (hm v)]
  rw [hg,mul_assoc]

end SharpSparseBases.WeightedMarked
