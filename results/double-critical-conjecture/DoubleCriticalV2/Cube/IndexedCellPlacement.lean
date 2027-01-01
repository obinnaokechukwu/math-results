module

public import DoubleCriticalV2.Cube.OccurrenceLayout
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.Cube

/-- Directions can be enlarged to the requested size without losing any
prescribed coordinate. In §2.2 must is either empty or one target bit. -/
theorem exists_directions_containing {n r : ℕ} (must : Directions n)
    (hm : must.card ≤ r) (hr : r ≤ n) :
    ∃ F : Directions n, must ⊆ F ∧ F.card = r := by
  classical
  obtain ⟨F,hF,_,hc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ must) hm (show r ≤ (Finset.univ : Finset (Fin n)).card by simpa using hr)
  exact ⟨F,hF,hc⟩

/-- Choose box coordinates from the free directions, excluding the
designated target coordinate if applicable. -/
theorem exists_selector_embedding {m n : ℕ} (F forbidden : Directions n)
    (hsub : forbidden ⊆ F) (hm : m ≤ F.card-forbidden.card) :
    ∃ e : Fin m ↪ Fin n, (∀ i, e i ∈ F) ∧ (∀ i, e i ∉ forbidden) := by
  classical
  have hc : Fintype.card (Fin m) ≤ (F \ forbidden).card := by
    rw [Fintype.card_fin,Finset.card_sdiff_of_subset hsub]
    exact hm
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset hc
  have hmem (i : Fin m) : e i ∈ F \ forbidden := he ⟨i,rfl⟩
  exact ⟨e,fun i => (Finset.mem_sdiff.mp (hmem i)).1,
    fun i => (Finset.mem_sdiff.mp (hmem i)).2⟩

structure IndexedCells (I : Type*) (n : ℕ) (F : I → Directions n) where
  word : I → Word n
  disjoint : ∀ s t, s ≠ t → Disjoint (freeCell (F s) (word s)) (freeCell (F t) (word t))

/-- Transport the list schedule positionally along a finite enumeration.
The directions may repeat; the transport uses indices, not membership. -/
theorem indexed_cells_exists {I : Type*} [Fintype I] {n r : ℕ}
    (F : I → Directions n) (hf : ∀ t, (F t).card = r)
    (hn : 2*r ≤ n) (hbound : Fintype.card I < 2^(n-2*r)) :
    Nonempty (IndexedCells I n F) := by
  classical
  let e := Fintype.equivFin I
  let dirs := List.ofFn (fun i => F (e.symm i))
  have hd : ∀ K ∈ dirs, K.card = r := by
    unfold dirs
    exact List.forall_mem_ofFn_iff.mpr (fun i => hf (e.symm i))
  have hl : dirs.length = Fintype.card I := by simp [dirs]
  obtain ⟨rs,hr,hpair⟩ := reserve_freeCells_manuscript dirs hd hn (by rwa [hl])
  have hlen : rs.length = Fintype.card I := hr.length_eq.symm.trans hl
  let k : I → Fin rs.length := fun t => ⟨(e t).val,by rw [hlen]; exact (e t).isLt⟩
  have hk : Function.Injective k := by
    intro s t h
    apply e.injective
    apply Fin.ext
    exact congrArg (fun i : Fin rs.length => i.val) h
  have hdir (t : I) : (rs.get (k t)).1 = F t := by
    have ha : (e t).val < dirs.length := by rw [hl]; exact (e t).isLt
    have hh := hr.get ha (k t).isLt
    change (rs.get (k t)).1 = dirs.get ⟨(e t).val,ha⟩ at hh
    rw [show dirs.get ⟨(e t).val,ha⟩ = F t from by
      unfold dirs
      rw [List.get_ofFn]
      have he : Fin.cast hl (⟨(e t).val,ha⟩ : Fin dirs.length) = e t := Fin.ext rfl
      rw [he,e.symm_apply_apply]] at hh
    exact hh
  refine ⟨⟨fun t => (rs.get (k t)).2,?_⟩⟩
  intro s t hst
  have hne : k s ≠ k t := fun h => hst (hk h)
  have hdis : freeDisjoint (rs.get (k s)) (rs.get (k t)) := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact hpair.rel_get_of_lt h
    · exact freeDisjoint_symm (hpair.rel_get_of_lt h)
  unfold freeDisjoint at hdis
  rw [hdir s,hdir t] at hdis
  exact hdis

/-- Exact simultaneous choice of reserved directions and unused target bits.
The optional designated coordinate is represented by a set of size at most
one; choosing this set does not depend on the actual scheduled word. -/
def protectedDirections {n : ℕ} : Option (Fin n) → Directions n
  | none => ∅
  | some j => {j}

theorem protectedDirections_card_le {n : ℕ} (p : Option (Fin n)) :
    (protectedDirections p).card ≤ 1 := by
  cases p <;> simp [protectedDirections]

theorem indexed_target_cells_exists {I : Type*} [Fintype I] {n r : ℕ}
    (targetBit : I → Option (Fin n)) (hr : 1 ≤ r)
    (hn : 2*r ≤ n) (hbound : Fintype.card I < 2^(n-2*r)) :
    ∃ F : I → Directions n,
      (∀ t, protectedDirections (targetBit t) ⊆ F t) ∧
      (∀ t, (F t).card = r) ∧ Nonempty (IndexedCells I n F) := by
  classical
  have hcard : ∀ t, ∃ F : Directions n,
      protectedDirections (targetBit t) ⊆ F ∧ F.card = r := by
    intro t
    exact exists_directions_containing (protectedDirections (targetBit t))
      ((protectedDirections_card_le (targetBit t)).trans hr) (by omega)
  choose F hF hc using hcard
  exact ⟨F,hF,hc,indexed_cells_exists F hc hn hbound⟩

namespace IndexedCells

variable {I : Type*} {n : ℕ} {F : I → Directions n}
variable (S : IndexedCells I n F)

def reservedCell (t : I) : Cell n := freeCell (F t) (S.word t)

def outside (x : Word n) : Prop := ∀ t, ¬ Matches (S.reservedCell t) x

abbrev CellIndex := I ⊕ {x : Word n // S.outside x}

@[instance_reducible] noncomputable def cellIndexFintype [Fintype I] : Fintype S.CellIndex := by
  classical
  unfold CellIndex
  have : Fintype (Word n) := by unfold Word; infer_instance
  have : Fintype {x : Word n // S.outside x} := Fintype.ofFinite _
  exact Fintype.ofFinite _

def partitionCell : S.CellIndex → Cell n
  | Sum.inl t => S.reservedCell t
  | Sum.inr x => point x.val

theorem partition_cover (x : Word n) :
    ∃ c : S.CellIndex, Matches (S.partitionCell c) x := by
  classical
  by_cases h : ∃ t, Matches (S.reservedCell t) x
  · obtain ⟨t,ht⟩ := h
    exact ⟨Sum.inl t,ht⟩
  · exact ⟨Sum.inr ⟨x,fun t ht => h ⟨t,ht⟩⟩,(matches_point_iff x x).mpr rfl⟩

theorem partition_disjoint (c d : S.CellIndex) (h : c ≠ d) :
    Disjoint (S.partitionCell c) (S.partitionCell d) := by
  rcases c with s|x <;> rcases d with t|y
  · exact S.disjoint s t (fun he => h (congrArg Sum.inl he))
  · rintro ⟨z,hz,hy⟩
    have he := (matches_point_iff y.val z).mp hy
    exact y.property s (he ▸ hz)
  · rintro ⟨z,hx,hz⟩
    have he := (matches_point_iff x.val z).mp hx
    exact x.property t (he ▸ hz)
  · rintro ⟨z,hx,hy⟩
    have he : x=y := Subtype.ext (((matches_point_iff x.val z).mp hx).symm.trans
      ((matches_point_iff y.val z).mp hy))
    exact h (congrArg Sum.inr he)

theorem partition_unique (x : Word n) :
    ∃! c : S.CellIndex, Matches (S.partitionCell c) x := by
  classical
  obtain ⟨c,hc⟩ := S.partition_cover x
  refine ⟨c,hc,?_⟩
  intro d hd
  by_contra h
  exact S.partition_disjoint d c h ⟨x,hd,hc⟩

theorem reserved_free_iff (t : I) (j : Fin n) :
    S.reservedCell t j = none ↔ j ∈ F t :=
  freeCell_free (F t) (S.word t) j

/-- Instantiates the parent-free and omitted-target geometry for each actual
reserved cell. The excluded directions are not selector coordinates. -/
theorem local_placement {m : ℕ} (t : I) (forbidden : Directions n)
    (hf : forbidden ⊆ F t) (hm : m ≤ (F t).card-forbidden.card) :
    ∃ e : Fin m ↪ Fin n, (∀ i, S.reservedCell t (e i) = none) ∧
      (∀ j ∈ forbidden, ¬ ∃ i, e i = j) ∧
      (∀ (box : Cell m) j, j ∈ forbidden →
        liftCell (S.reservedCell t) e box j = none) := by
  obtain ⟨e,he,hoff⟩ := exists_selector_embedding (F t) forbidden hf hm
  have hn (j : Fin n) (hj : j ∈ forbidden) : ¬ ∃ i, e i = j := by
    rintro ⟨i,rfl⟩
    exact hoff i hj
  exact ⟨e,fun i => (S.reserved_free_iff t (e i)).mpr (he i),hn,
    fun box j hj => liftCell_unused_free (S.reservedCell t) e box j
      ((S.reserved_free_iff t j).mpr (hf hj)) (hn j hj)⟩

end IndexedCells
end DoubleCritical.V2
