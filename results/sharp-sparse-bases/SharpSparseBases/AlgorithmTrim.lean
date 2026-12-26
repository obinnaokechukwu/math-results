module
public import SharpSparseBases.WeightedGrid
import all SharpSparseBases.WeightedGrid
import Mathlib.Tactic

/-! # Actual first-site deletion and exact collision loss.
The input site and column orders are explicit lists, not a classical
selection from the set of all possibilities. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
variable {I Y : Type} [DecidableEq I] [DecidableEq Y]

def selectSites (sites : List (I×Y)) (cols : List Y) : Finset (I×Y) :=
  (cols.filterMap fun y=>sites.find? (fun p=>decide (p.2=y))).toFinset

theorem selectSites_mem (sites : List (I×Y)) (cols : List Y) {p : I×Y} :
    p∈selectSites sites cols ↔ ∃ y∈cols,sites.find? (fun p=>decide (p.2=y))=some p := by
  simp [selectSites,List.mem_filterMap]

omit [DecidableEq I] in
theorem findSite_info (sites : List (I×Y)) {p : I×Y} {y : Y}
    (h : sites.find? (fun p=>decide (p.2=y))=some p) :
    p∈sites ∧ p.2=y :=
  ⟨List.mem_of_find?_eq_some h,of_decide_eq_true (List.find?_some (p:=fun q : I×Y=>decide (q.2=y)) h)⟩

theorem selectSites_sub (sites : List (I×Y)) (cols : List Y) :
    selectSites sites cols⊆sites.toFinset := by
  intro p hp
  obtain ⟨y,_,h⟩:=(selectSites_mem sites cols).mp hp
  exact List.mem_toFinset.mpr (findSite_info sites h).1

theorem selectSites_inj (sites : List (I×Y)) (cols : List Y) :
    Set.InjOn Prod.snd (selectSites sites cols : Set (I×Y)) := by
  intro p hp q hq he
  obtain ⟨y,_,hy⟩:=(selectSites_mem sites cols).mp hp
  obtain ⟨z,_,hz⟩:=(selectSites_mem sites cols).mp hq
  have h : y=z := (findSite_info sites hy).2.symm.trans (he.trans (findSite_info sites hz).2)
  subst z
  exact Option.some.inj (hy.symm.trans hz)

theorem selectSites_image (sites : List (I×Y)) (cols : List Y) (hc : ∀ p∈sites,p.2∈cols) :
    (selectSites sites cols).image Prod.snd=sites.toFinset.image Prod.snd := by
  apply Finset.Subset.antisymm (Finset.image_mono Prod.snd (selectSites_sub sites cols))
  intro y hy
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hy
  have hm:=List.mem_toFinset.mp hp
  cases h : sites.find? (fun z=>decide (z.2=p.2)) with
  | none=>
    have hn:= (List.find?_eq_none.mp h) p hm
    simp at hn
  | some q=>
    exact Finset.mem_image.mpr ⟨q,(selectSites_mem sites cols).mpr ⟨p.2,hc p hm,h⟩,
      (findSite_info sites h).2⟩

theorem selectSites_loss (sites : List (I×Y)) (cols : List Y) (hc : ∀ p∈sites,p.2∈cols) :
    sites.toFinset.card≤(selectSites sites cols).card+(rowCollisions sites.toFinset).card := by
  classical
  let S:=sites.toFinset
  let T:=selectSites sites cols
  let D:=S\T
  have hsub : T⊆S := selectSites_sub sites cols
  have him : T.image Prod.snd=S.image Prod.snd := selectSites_image sites cols hc
  have hchoose (p : D) : ∃ q∈T,q.2=p.val.2 := by
    apply Finset.mem_image.mp
    rw [him]
    exact Finset.mem_image.mpr ⟨p.val,(Finset.mem_sdiff.mp p.property).1,rfl⟩
  let f (p : D) := (hchoose p).choose
  have hf (p : D) : f p∈T ∧ (f p).2=p.val.2 := (hchoose p).choose_spec
  have hg (p : D) : (p.val,f p)∈rowCollisions S := by
    have hp:=Finset.mem_sdiff.mp p.property
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1,hsub (hf p).1⟩,(hf p).2.symm,?_⟩
    intro he
    have hEq : p.val=f p := Prod.ext he (hf p).2.symm
    exact hp.2 (hEq.symm ▸ (hf p).1)
  let g (p : D) : rowCollisions S := ⟨(p.val,f p),hg p⟩
  have hi : Function.Injective g := fun p q he=>Subtype.ext (congrArg (fun z=>z.val.1) he)
  have hh:=Fintype.card_le_of_injective g hi
  rw [Fintype.card_coe,Fintype.card_coe] at hh
  have hd : D.card+T.card=S.card := Finset.card_sdiff_add_card_eq_card hsub
  change S.card≤T.card+(rowCollisions S).card
  omega

section Grid
variable {d : ℕ} {b : Fin d→ℕ} {Z : Fin d→Type} {X : Type}
  [DecidableEq X] [Fintype X] [Fintype Y] [∀ i,DecidableEq (Z i)]

def orderedRaw (order : List (GridIndex b × Y)) (F : Finset (GridCell X Y Z))
    (g : GridDraw Z b) (x : X) : List (GridIndex b × Y) :=
  order.filter fun p=>decide ((x,gridValue g p.1,p.2)∈F)

omit [Fintype X] in
theorem orderedRaw_exact (order : List (GridIndex b × Y)) (ho : ∀ p,p∈order)
    (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) (x : X) :
    (orderedRaw order F g x).toFinset=rawRowSites F g x := by
  ext p
  simp [orderedRaw,rawRowSites,ho]

def retainedOrdered (order : List (GridIndex b × Y)) (ho : ∀ p,p∈order)
    (cols : List Y) (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) : RetainedGrid F g where
  sites x:=selectSites (orderedRaw order F g x) cols
  sub_raw x:=by
    rw [←orderedRaw_exact order ho F g x]
    exact selectSites_sub _ _
  unique_column x:=selectSites_inj _ _

omit [Fintype X] in
theorem retainedOrdered_loss (order : List (GridIndex b × Y)) (ho : ∀ p,p∈order)
    (cols : List Y) (hc : ∀ y,y∈cols) (F : Finset (GridCell X Y Z))
    (g : GridDraw Z b) (x : X) :
    (rawRowSites F g x).card ≤
      ((retainedOrdered order ho cols F g).sites x).card+
      (rowCollisions (rawRowSites F g x)).card := by
  rw [←orderedRaw_exact order ho F g x]
  exact selectSites_loss _ _ (fun p _=>hc p.2)

end Grid

end SharpSparseBases.Algorithm
