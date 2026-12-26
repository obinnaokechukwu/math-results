module
public import SharpSparseBases.WeightedGridSelection
public import SharpSparseBases.WeightedPivot
import Mathlib.Tactic

/-! # Actual surviving common-tuple coincidence count -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype Y] [DecidableEq Y] [DecidableEq X] [Fintype C]
  [∀ i,DecidableEq (Z i)] {b : Fin d→ℕ}

noncomputable def gridMisalignedColumns {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x x' : X) : Finset Y :=
  Finset.univ.biUnion (fun i : Fin d=>gridBadColumns G x x' i)

theorem gridMisalignedColumns_card {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x x' : X) (U : ℕ)
    (h : ∀ i,(gridBadColumns G x x' i).card≤U) :
    (gridMisalignedColumns G x x').card≤d*U := by
  classical
  unfold gridMisalignedColumns
  calc
    _ ≤ ∑ i : Fin d,(gridBadColumns G x x' i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d,U := Finset.sum_le_sum (fun i _=>h i)
    _ = _ := by simp

def gridCommonTupleColumns {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x x' : X) (k : GridIndex b) : Finset Y :=
  Finset.univ.filter (fun y=>(k,y)∈G.sites x ∧ (k,y)∈G.sites x')

/-- Every common column is either misaligned on a particular axis,
or belongs to a genuine common index tuple. -/
theorem grid_common_tuple_count {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x x' : X) (U : ℕ)
    (h : ∀ i,(gridBadColumns G x x' i).card≤U) :
    (GridRowColumns G x∩GridRowColumns G x').card ≤
      d*U+∑ k : GridIndex b,(gridCommonTupleColumns G x x' k).card := by
  classical
  let A := gridMisalignedColumns G x x'
  let B := (Finset.univ : Finset (GridIndex b)).biUnion (fun k=>gridCommonTupleColumns G x x' k)
  have hsub : GridRowColumns G x∩GridRowColumns G x'⊆A∪B := by
    intro y hy
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h2
    by_cases hi : p.1=q.1
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨p.1,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      exact ⟨by simpa using hp,by simpa [hi,←he] using hq⟩
    · have hdiff : ∃ i,p.1 i≠q.1 i := by
        by_contra! hn
        exact hi (funext hn)
      obtain ⟨i,hi⟩ := hdiff
      apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      refine ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨(p.1,q.1,p.2),?_ ,rfl⟩⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by simpa using hp,by simpa [←he] using hq,hi⟩
  calc
    _ ≤ (A∪B).card := Finset.card_le_card hsub
    _ ≤ A.card+B.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (gridMisalignedColumns_card G x x' U h) Finset.card_biUnion_le

theorem gridBadColumns_mono {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G H : RetainedGrid F g) (h : ∀ x,H.sites x⊆G.sites x) (x x' : X) (i : Fin d) :
    gridBadColumns H x x' i⊆gridBadColumns G x x' i := by
  classical
  apply Finset.image_subset_image
  intro p hp
  obtain ⟨h1,h2,h3⟩ := (Finset.mem_filter.mp hp).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h x h1,h x' h2,h3⟩

section Trimmed
variable [Fintype X] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]

/-- The exact source retained-row stage, with every surviving row's
last column set of the prescribed cardinality, preserved marked cells,
and the simultaneous actual common-column error bound. -/
theorem grid_trimmed_actual {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (a k U T0 : ℕ) (q gP : ℝ) (hq : 0≤q) (hgP : 0<gP) (hk : 0<k)
    (hR : 0<Fintype.card X) (hT : 0<Fintype.card C*Fintype.card (GridIndex b))
    (hT0 : (T0:ℝ)≤(Fintype.card C*Fintype.card (GridIndex b):ℝ)/gP)
    (hZ : ∀ i,1/(Fintype.card (Z i):ℝ)≤q)
    (hsize : ∀ i,k+a*(4*axisDegree b C i)≤U+1)
    (hscore :
      let R : ℝ := Fintype.card X
      let T : ℝ := (Fintype.card C:ℝ)*Fintype.card (GridIndex b)
      4*R*T/gP ≤ (Fintype.card (GridIndex b):ℝ)*F.card/Fintype.card (GridTuple Z) -
        R*T^2*q - R*T*(R^2*d*((T^2*q)^a/(k:ℝ)^a))) :
    ∃ g : GridDraw Z b,∃ G : RetainedGrid F g,∃ S : Finset X,
      (Fintype.card X:ℝ)/gP≤(S.card:ℝ) ∧
      (∀ x∈S,(GridRowColumns G x).card=T0) ∧
      (∀ x x',x≠x'→(gridMisalignedColumns G x x').card≤d*U) ∧
      (∀ x x',x≠x'→(GridRowColumns G x∩GridRowColumns G x').card≤
        d*U+∑ k : GridIndex b,(gridCommonTupleColumns G x x' k).card) := by
  classical
  let T := Fintype.card C*Fintype.card (GridIndex b)
  let H := 4*(Fintype.card X:ℝ)*T/gP
  have hH : 0<H := by unfold H T; positivity
  obtain ⟨g,G,hG,hbad⟩ := grid_selection_actual hL F hF a k U q H hq hH hk hZ hsize (by
    simpa [H,T,Nat.cast_mul] using hscore)
  have hc (x : X) : (G.sites x).card≤T := by
    unfold T
    rw [gridIndex_card]
    exact (Finset.card_le_card (G.sub_raw x)).trans (rawRowSites_card g hL hF x)
  obtain ⟨G',hsub,hrow,hS⟩ := retained_rows_count G T T0 gP hgP hT hc (by simpa [T] using hT0) hG
  let S := goodRows G T0
  refine ⟨g,G',S,hS,?_,?_,?_⟩
  · intro x hx
    unfold GridRowColumns
    rw [Finset.card_image_of_injOn (G'.unique_column x),hrow x hx]
  · intro x x' hne
    apply gridMisalignedColumns_card G' x x' U
    intro i
    exact (Finset.card_le_card (gridBadColumns_mono G G' hsub x x' i)).trans (hbad x x' hne i)
  · intro x x' hne
    apply grid_common_tuple_count G' x x' U
    intro i
    exact (Finset.card_le_card (gridBadColumns_mono G G' hsub x x' i)).trans (hbad x x' hne i)

end Trimmed
end SharpSparseBases
