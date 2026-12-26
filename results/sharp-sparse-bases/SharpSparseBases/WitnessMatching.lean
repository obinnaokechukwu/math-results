module
public import SharpSparseBases.WitnessGreedy
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Finset.Pi

/-! # Exact injection intersection counts -/
@[expose] public section
namespace SharpSparseBases
universe u v

/-- A matching pattern specifies the slots of the second injection that intersect the first,
with their forced positions; every other slot avoids the specified forbidden set. -/
def constrainedEmbeddings {U : Type u} {B : Type v} [DecidableEq U] [DecidableEq B]
    (T : Finset U) (S : Finset B) (f : {x // x ∈ T} ↪ B) :=
  { g : U ↪ B // (∀ x : {x // x ∈ T}, g x.val = f x) ∧
                 ∀ x : {x // x ∉ T}, g x.val ∉ S }

noncomputable instance {U : Type u} {B : Type v} [Fintype U] [Fintype B]
    [DecidableEq U] [DecidableEq B] (T : Finset U) (S : Finset B) (f : {x // x ∈ T} ↪ B) :
    Fintype (constrainedEmbeddings T S f) := by
  classical
  unfold constrainedEmbeddings
  infer_instance

noncomputable def constrainedEmbeddingsEquiv {U : Type u} {B : Type v}
    [DecidableEq U] [DecidableEq B]
    (T : Finset U) (S : Finset B) (f : {x // x ∈ T} ↪ B)
    (hf : ∀ x, f x ∈ S) :
    constrainedEmbeddings T S f ≃ ({x // x ∉ T} ↪ {y // y ∉ S}) where
  toFun g := ⟨fun x => ⟨g.val x.val,g.property.2 x⟩, by
    intro x y h
    exact Subtype.ext (g.val.injective (congrArg Subtype.val h))⟩
  invFun e := ⟨⟨fun x => if hx : x ∈ T then f ⟨x,hx⟩ else (e ⟨x,hx⟩).val, by
    intro x y heq
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · simp only [dite_eq_left hx,dite_eq_left hy] at heq
      exact congrArg Subtype.val (f.injective heq)
    · simp only [dite_eq_left hx,dite_eq_right hy] at heq
      exact ((e ⟨y,hy⟩).property (heq ▸ hf ⟨x,hx⟩)).elim
    · simp only [dite_eq_right hx,dite_eq_left hy] at heq
      exact ((e ⟨x,hx⟩).property (heq.symm ▸ hf ⟨y,hy⟩)).elim
    · simp only [dite_eq_right hx,dite_eq_right hy] at heq
      exact congrArg Subtype.val (e.injective (Subtype.ext heq))⟩, by
    constructor
    · intro x; simp [x.property]
    · intro x
      change (if hx : x.val ∈ T then f ⟨x.val,hx⟩ else (e ⟨x.val,hx⟩).val) ∉ S
      simpa only [dite_eq_right x.property] using (e x).property⟩
  left_inv g := by
    apply Subtype.ext
    ext x
    change (if h : x ∈ T then f ⟨x,h⟩ else (g.val x)) = g.val x
    by_cases h : x ∈ T
    · simpa only [dite_eq_left h] using (g.property.1 ⟨x,h⟩).symm
    · simp [h]
  right_inv e := by
    ext x
    simp [x.property]

/-- Literal falling factorial count, including forced intersections when too few slots remain. -/
theorem card_constrainedEmbeddings {U : Type u} {B : Type v}
    [Fintype U] [Fintype B] [DecidableEq U] [DecidableEq B]
    (T : Finset U) (S : Finset B) (f : {x // x ∈ T} ↪ B)
    (hf : ∀ x, f x ∈ S) :
    Fintype.card (constrainedEmbeddings T S f) =
      (Fintype.card B - S.card).descFactorial (Fintype.card U - T.card) := by
  classical
  rw [Fintype.card_congr (constrainedEmbeddingsEquiv T S f hf),Fintype.card_embedding_eq]
  simp

/-- The actual image positions of the fixed first injection. -/
def injectionSlots {U : Type u} {b : ℕ} [Fintype U] (f : U ↪ Fin b) : Finset (Fin b) :=
  Finset.univ.map f

@[simp] theorem card_injectionSlots {U : Type u} {b : ℕ} [Fintype U] (f : U ↪ Fin b) :
    (injectionSlots f).card = Fintype.card U := by simp [injectionSlots]

/-- A matching consists of the chosen second-side endpoints and an injection into
the first-side endpoints. Exact coincidences use the whole first image as forbidden set. -/
abbrev exactSlotMatch {U : Type u} {V : Type v} {b : ℕ}
    [Fintype U] [DecidableEq V] (f : U ↪ Fin b) (T : Finset V) (m : {x // x ∈ T} ↪ U) :=
  constrainedEmbeddings T (injectionSlots f) (m.trans f)

/-- All embeddings containing the prescribed matching (additional coincidences permitted). -/
abbrev containsSlotMatch {U : Type u} {V : Type v} {b : ℕ}
    [DecidableEq V] (f : U ↪ Fin b) (T : Finset V) (m : {x // x ∈ T} ↪ U) :=
  constrainedEmbeddings T (T.attach.map (m.trans f)) (m.trans f)

theorem exactSlotMatch_card {U : Type u} {V : Type v} {b : ℕ}
    [Fintype U] [Fintype V] [DecidableEq V] (f : U ↪ Fin b)
    (T : Finset V) (m : {x // x ∈ T} ↪ U) :
    Fintype.card (exactSlotMatch f T m) =
      (b - Fintype.card U).descFactorial (Fintype.card V - T.card) := by
  classical
  unfold exactSlotMatch
  rw [card_constrainedEmbeddings]
  · simp
  · intro x
    exact Finset.mem_map.mpr ⟨m x,Finset.mem_univ _,rfl⟩

theorem containsSlotMatch_card {U : Type u} {V : Type v} {b : ℕ}
    [Fintype V] [DecidableEq V] (f : U ↪ Fin b)
    (T : Finset V) (m : {x // x ∈ T} ↪ U) :
    Fintype.card (containsSlotMatch f T m) =
      (b - T.card).descFactorial (Fintype.card V - T.card) := by
  classical
  unfold containsSlotMatch
  rw [card_constrainedEmbeddings]
  · simp
  · intro x
    exact Finset.mem_map.mpr ⟨x,Finset.mem_attach _ _,rfl⟩

/-- Exact matching entails containment. The absent-edge restrictions are dropped
only after the genuine injective assignment count has been obtained. -/
def exactSlotMatch_to_contains {U : Type u} {V : Type v} {b : ℕ}
    [Fintype U] [DecidableEq V] (f : U ↪ Fin b)
    (T : Finset V) (m : {x // x ∈ T} ↪ U) :
    exactSlotMatch f T m ↪ containsSlotMatch f T m :=
  ⟨fun g => ⟨g.val,g.property.1,fun x hx => g.property.2 x (by
      obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨m y,Finset.mem_univ _,hy⟩)⟩,
    fun x y h => Subtype.ext (show x.val = y.val from congrArg (fun g : containsSlotMatch f T m => g.val) h)⟩

/-- Source equation (exactmatch): probability of an exact intersection, probability
of containing it, and B^{-j} upper bound, with no independence within an axis. -/
theorem exactSlotMatch_probability {U : Type u} {V : Type v} {b k : ℕ}
    [Fintype U] [Fintype V] [DecidableEq V]
    (hU : Fintype.card U = k) (hV : Fintype.card V = k) (hkb : k ≤ b)
    (f : U ↪ Fin b) (T : Finset V) (m : {x // x ∈ T} ↪ U) :
    (Fintype.card (exactSlotMatch f T m) : ℝ) / (Fintype.card (V ↪ Fin b)) =
      ((b-k).descFactorial (k-T.card) : ℝ) / b.descFactorial k ∧
    ((Fintype.card (exactSlotMatch f T m) : ℝ) / (Fintype.card (V ↪ Fin b)) ≤
      (Fintype.card (containsSlotMatch f T m) : ℝ) / (Fintype.card (V ↪ Fin b))) ∧
    (Fintype.card (containsSlotMatch f T m) : ℝ) / (Fintype.card (V ↪ Fin b)) =
      1 / (b.descFactorial T.card : ℝ) ∧
    1 / (b.descFactorial T.card : ℝ) ≤ 1 / ((b-k+1 : ℕ) : ℝ)^T.card := by
  classical
  have hj : T.card ≤ k := hV ▸ Finset.card_le_univ T
  have hd : 0 < (b.descFactorial k : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hkb
  have hdj : 0 < (b.descFactorial T.card : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr (hj.trans hkb)
  have hB : 0 < ((b-k+1 : ℕ) : ℝ)^T.card := pow_pos (by positivity) _
  have hcard := exactSlotMatch_card f T m
  have hcard' := containsSlotMatch_card f T m
  have hc : Fintype.card (V ↪ Fin b) = b.descFactorial k := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,hV]
  refine ⟨by rw [hcard,hc,hU,hV],?_,?_,?_⟩
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Fintype.card_le_of_embedding (exactSlotMatch_to_contains f T m)
  · rw [hcard',hc,hV]
    have he := Nat.descFactorial_mul_descFactorial (n:=b) hj
    have he' : (b.descFactorial T.card : ℝ) *
        ((b-T.card).descFactorial (k-T.card) : ℝ) = (b.descFactorial k : ℝ) := by
      exact_mod_cast (by simpa only [mul_comm] using he : b.descFactorial T.card * (b-T.card).descFactorial (k-T.card) = b.descFactorial k)
    apply (div_eq_div_iff hd.ne' hdj.ne').mpr
    linarith [he']
  · apply (div_le_div_iff₀ hdj hB).mpr
    simp only [one_mul]
    have hbase : b-k+1 ≤ b+1-T.card := by omega
    have hh := (Nat.pow_le_pow_left hbase T.card).trans (Nat.pow_sub_le_descFactorial b T.card)
    exact_mod_cast hh

end SharpSparseBases
