module
public import SharpSparseBases.WeightedThinning
public import SharpSparseBases.WitnessProbability
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Weighted marked cells and intermediate grid

The multiplicity partition keeps all marks on a chosen full cell.
Intermediate grids distinguish index tuples even when their sampled
values coincide. -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u v

section Multiplicity
variable {C Cell : Type u} [Fintype C] [DecidableEq Cell]

def Marks (E : C→Finset Cell) (x : Cell) : Finset C :=
  Finset.univ.filter (fun c=>x∈E c)

def MarkedCells (E : C→Finset Cell) : Finset Cell := Finset.univ.biUnion E

theorem mem_MarkedCells_iff (E : C→Finset Cell) (x : Cell) :
    x∈MarkedCells E ↔ (Marks E x).Nonempty := by
  constructor
  · intro hx
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hx
    exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  · rintro ⟨c,hc⟩
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,(Finset.mem_filter.mp hc).2⟩

theorem incidence_sum (E : C→Finset Cell) :
    ∑ x∈MarkedCells E,(Marks E x).card=∑ c,(E c).card := by
  classical
  unfold Marks
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have hsub : E c⊆MarkedCells E := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,hx⟩
  have he : ∑ x∈MarkedCells E,(if x∈E c then (1:ℕ) else 0)=
      ∑ x∈E c,(if x∈E c then (1:ℕ) else 0) :=
    (Finset.sum_subset hsub (fun x _ hx=>by simp [hx])).symm
  rw [he]
  simp

def dyadicClass (E : C→Finset Cell) (v : ℕ) : Finset Cell :=
  (MarkedCells E).filter (fun x=>Nat.log 2 (Marks E x).card=v)

def dyadicIncidence (E : C→Finset Cell) (v : ℕ) : ℕ :=
  ∑ x∈dyadicClass E v,(Marks E x).card

theorem dyadicClass_card_bounds (E : C→Finset Cell) (v : ℕ) {x : Cell}
    (hx : x∈dyadicClass E v) : 2^v≤(Marks E x).card ∧ (Marks E x).card<2^(v+1) := by
  have he := (Finset.mem_filter.mp hx).2
  have hn := Finset.card_pos.mpr ((mem_MarkedCells_iff E x).mp (Finset.mem_filter.mp hx).1)
  rw [←he]
  exact ⟨Nat.pow_log_le_self 2 hn.ne',Nat.lt_pow_succ_log_self (by decide) _⟩

theorem dyadicIncidence_sum (E : C→Finset Cell) :
    ∑ v∈Finset.range (Fintype.card C+1),dyadicIncidence E v=∑ c,(E c).card := by
  classical
  rw [←incidence_sum]
  exact Finset.sum_fiberwise_of_maps_to (fun x hx=>Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.log_le_self 2 _).trans (Finset.card_le_univ _)))) _

/-- Finite version of the source's summable pigeonhole weights. -/
theorem reciprocal_square_partial_bound (n : ℕ) :
    ∑ v∈Finset.range (n+1), (1:ℝ)/((v:ℝ)+1)^2 ≤ 2-1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : 0<(n:ℝ)+1 := by positivity
    have hn₂ : 0<(n:ℝ)+2 := by positivity
    have hstep : (1:ℝ)/((n:ℝ)+2)^2≤1/((n:ℝ)+1)-1/((n:ℝ)+2) := by
      have h : (1:ℝ)/((n:ℝ)+2)^2 ≤ 1/(((n:ℝ)+1)*((n:ℝ)+2)) := by
        apply one_div_le_one_div_of_le (mul_pos hn hn₂)
        nlinarith
      have he : (1:ℝ)/(((n:ℝ)+1)*((n:ℝ)+2)) =
          1/((n:ℝ)+1)-1/((n:ℝ)+2) := by field_simp;ring
      exact h.trans_eq he
    push_cast
    change (∑ v∈Finset.range (n+1), (1:ℝ)/((v:ℝ)+1)^2)+1/((n:ℝ)+1+1)^2≤2-1/((n:ℝ)+1+1)
    have hsum : (n:ℝ)+1+1=(n:ℝ)+2 := by ring
    rw [hsum]
    linarith

theorem dyadicClass_large (E : C→Finset Cell) (B : ℝ) (hB : 0<B)
    (hinc : B≤∑ c,((E c).card:ℝ)) :
    ∃ v : ℕ, B/(2*((v:ℝ)+1)^2)≤(dyadicIncidence E v:ℝ) := by
  by_contra! h
  let n := Fintype.card C
  have hsum : ∑ v∈Finset.range (n+1),(dyadicIncidence E v:ℝ)=∑ c,((E c).card:ℝ) := by
    exact_mod_cast dyadicIncidence_sum E
  have hle : ∑ v∈Finset.range (n+1),(dyadicIncidence E v:ℝ)≤
      ∑ v∈Finset.range (n+1),B/(2*((v:ℝ)+1)^2) := Finset.sum_le_sum (fun v _=>(h v).le)
  have hfactor : ∑ v∈Finset.range (n+1),B/(2*((v:ℝ)+1)^2)=
      (B/2)*∑ v∈Finset.range (n+1),1/((v:ℝ)+1)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    field_simp
  rw [hfactor,hsum] at hle
  have hbound := mul_le_mul_of_nonneg_left (reciprocal_square_partial_bound n) (show 0≤B/2 by positivity)
  have hpos : 0<B/2*(1/((n:ℝ)+1)) := by positivity
  nlinarith [hinc,hle,hbound]

theorem dyadicClass_cell_count (E : C→Finset Cell) (B : ℝ) (hB : 0<B)
    (hinc : B≤∑ c,((E c).card:ℝ)) :
    ∃ v : ℕ, B/(4*(2:ℝ)^v*((v:ℝ)+1)^2)≤((dyadicClass E v).card:ℝ) := by
  obtain ⟨v,hv⟩ := dyadicClass_large E B hB hinc
  refine ⟨v,?_⟩
  have hcard : (dyadicIncidence E v:ℝ)≤((dyadicClass E v).card:ℝ)*((2:ℝ)^(v+1)) := by
    unfold dyadicIncidence
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _x∈dyadicClass E v,(2:ℝ)^(v+1) := Finset.sum_le_sum (fun x hx=>by
        exact_mod_cast (dyadicClass_card_bounds E v hx).2.le)
      _ = _ := by simp
  have hden : 0<4*(2:ℝ)^v*((v:ℝ)+1)^2 := by positivity
  apply (div_le_iff₀ hden).mpr
  have hden' : 0<2*((v:ℝ)+1)^2 := by positivity
  have hle := (div_le_iff₀ hden').mp (hv.trans hcard)
  rw [pow_succ] at hle
  nlinarith

end Multiplicity

section Grid
variable {d : ℕ} {X C Y : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]

abbrev GridTuple (Z : Fin d→Type u) := ∀ i,Z i
abbrev GridCell (X Y : Type u) (Z : Fin d→Type u) := X × GridTuple Z × Y
abbrev GridIndex (b : Fin d→ℕ) := ∀ i,Fin (b i)
abbrev GridDraw (Z : Fin d→Type u) (b : Fin d→ℕ) := ∀ i,Fin (b i)→Z i

/-- The restrictions needed from the thinned relation are only
separate injectivity on each marked relation. -/
structure PartialGridLatin (E : C→Finset (GridCell X Y Z)) : Prop where
  last_unique : ∀ c x z y y', (x,z,y)∈E c → (x,z,y')∈E c → y=y'
  row_unique : ∀ c x x' z y, (x,z,y)∈E c → (x',z,y)∈E c → x=x'
  middle_unique : ∀ c x y z z' (i : Fin d), (x,z,y)∈E c → (x,z',y)∈E c →
    (∀ j, j≠i → z j=z' j) → z i=z' i

def gridValue {b : Fin d→ℕ} (g : GridDraw Z b) (u : GridIndex b) : GridTuple Z :=
  fun i=>g i (u i)

def rawRowSites {b : Fin d→ℕ} (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) (x : X) :
    Finset (GridIndex b × Y) :=
  Finset.univ.filter (fun p=>(x,gridValue g p.1,p.2)∈F)

/-- A retained actual site set is a subset of raw sites and has at most
one site per last column, even when list indices repeat in value. -/
structure RetainedGrid {b : Fin d→ℕ} (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) where
  sites : X→Finset (GridIndex b × Y)
  sub_raw : ∀ x,sites x⊆rawRowSites F g x
  unique_column : ∀ x,Set.InjOn Prod.snd (sites x : Set (GridIndex b × Y))

def GridRowColumns {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x : X) : Finset Y := (G.sites x).image Prod.snd

def markedRowSites {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (E : C→Finset (GridCell X Y Z)) (G : RetainedGrid F g) (x : X) (c : C) :
    Finset (GridIndex b × Y) :=
  (G.sites x).filter (fun p=>(x,gridValue g p.1,p.2)∈E c)

def GridMarkedColumns {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (E : C→Finset (GridCell X Y Z)) (G : RetainedGrid F g) (x : X) (c : C) : Finset Y :=
  (markedRowSites E G x c).image Prod.snd

omit [Fintype X] [Fintype C] [DecidableEq C] [∀ i,Fintype (Z i)] in
theorem GridMarkedColumns_subset {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (E : C→Finset (GridCell X Y Z)) (G : RetainedGrid F g) (x : X) (c : C) :
    GridMarkedColumns E G x c⊆GridRowColumns G x := by
  exact Finset.image_subset_image (Finset.filter_subset _ _)

theorem gridIndex_card (b : Fin d→ℕ) : Fintype.card (GridIndex b)=∏ i,b i := by
  simp [GridIndex,Fintype.card_pi]

omit [Fintype X] [Fintype C] [DecidableEq C] [∀ i,Fintype (Z i)] in
/-- First source degree bound: one marked last column per index. -/
theorem grid_row_mark_degree {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E) (G : RetainedGrid F g)
    (x : X) (c : C) : (GridMarkedColumns E G x c).card≤∏ i,b i := by
  classical
  have hInj : Set.InjOn Prod.fst (markedRowSites E G x c: Set (GridIndex b × Y)) := by
    intro p hp q hq he
    obtain ⟨u,y⟩ := p
    obtain ⟨v,y'⟩ := q
    change u=v at he
    subst v
    have hy := hL.last_unique c x (gridValue g u) y y'
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    subst y'
    rfl
  unfold GridMarkedColumns
  calc
    _ ≤ (markedRowSites E G x c).card := Finset.card_image_le
    _ = ((markedRowSites E G x c).image Prod.fst).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ Fintype.card (GridIndex b) := Finset.card_le_univ _
    _ = _ := gridIndex_card b

omit [Fintype C] [DecidableEq C] [∀ i,Fintype (Z i)] in
/-- Second source degree bound: at fixed mark and column, an index
tuple supports at most one row. -/
theorem grid_mark_column_degree {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E) (G : RetainedGrid F g)
    (c : C) (y : Y) :
    (Finset.univ.filter (fun x=>y∈GridMarkedColumns E G x c)).card≤∏ i,b i := by
  classical
  let S := Finset.univ.filter (fun x=>y∈GridMarkedColumns E G x c)
  have hu (x : S) : ∃ u : GridIndex b,(x.val,gridValue g u,y)∈E c := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp x.property).2
    obtain ⟨u,z⟩ := p
    change z=y at he
    subst z
    exact ⟨u,(Finset.mem_filter.mp hp).2⟩
  let f : S→GridIndex b := fun x=>(hu x).choose
  have hinj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    have ha := (hu a).choose_spec
    have hb := (hu b).choose_spec
    change f a=f b at he
    change (a.val,gridValue g (f a),y)∈E c at ha
    change (b.val,gridValue g (f b),y)∈E c at hb
    rw [←he] at hb
    exact hL.row_unique c _ _ _ _ ha hb
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe,gridIndex_card] at h
  exact h

omit [Fintype X] [DecidableEq C] [∀ i,Fintype (Z i)] in
/-- Every occupied retained column keeps at least one actual mark if
the full cell lies in the original union of marked requests. -/
theorem grid_column_has_mark {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (E : C→Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E) (G : RetainedGrid F g)
    {x : X} {y : Y} (hy : y∈GridRowColumns G x) :
    ∃ c,y∈GridMarkedColumns E G x c := by
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hy
  have hc : (x,gridValue g p.1,p.2)∈MarkedCells E :=
    hF ((Finset.mem_filter.mp (G.sub_raw x hp)).2)
  obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hc
  exact ⟨c,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hc⟩,he⟩⟩

omit [DecidableEq C] [∀ i,Fintype (Z i)] in
/-- Third source degree bound, summing the mark-specific column degrees. -/
theorem grid_column_degree {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E) (hF : F⊆MarkedCells E)
    (G : RetainedGrid F g) (y : Y) :
    (Finset.univ.filter (fun x=>y∈GridRowColumns G x)).card≤Fintype.card C*(∏ i,b i) := by
  classical
  let K (c : C) := Finset.univ.filter (fun x=>y∈GridMarkedColumns E G x c)
  have hs : Finset.univ.filter (fun x=>y∈GridRowColumns G x)⊆Finset.univ.biUnion K := by
    intro x hx
    obtain ⟨c,hc⟩ := grid_column_has_mark E hF G (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion K).card := Finset.card_le_card hs
    _ ≤ ∑ c,(K c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c : C,∏ i,b i := Finset.sum_le_sum (fun c _=>grid_mark_column_degree hL G c y)
    _ = _ := by simp

omit [Fintype X] [DecidableEq C] [∀ i,Fintype (Z i)] in
/-- Raw sites are bounded by index tuples times marks, because each
mark admits at most one last column for a fixed index tuple. -/
theorem rawRowSites_card {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} (g : GridDraw Z b)
    {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E) (hF : F⊆MarkedCells E) (x : X) :
    (rawRowSites F g x).card≤Fintype.card C*(∏ i,b i) := by
  classical
  let S := rawRowSites F g x
  have hc (p : S) : ∃ c,(x,gridValue g p.val.1,p.val.2)∈E c := by
    have h := hF ((Finset.mem_filter.mp p.property).2)
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp h
    exact ⟨c,hc⟩
  let f : S→(C × GridIndex b) := fun p=>((hc p).choose,p.val.1)
  have hinj : Function.Injective f := by
    intro p q he
    have hm := congrArg Prod.fst he
    have hu := congrArg Prod.snd he
    have hp := (hc p).choose_spec
    have hq := (hc q).choose_spec
    change (hc p).choose=(hc q).choose at hm
    change p.val.1=q.val.1 at hu
    rw [←hm,←hu] at hq
    have hy := hL.last_unique _ _ _ _ _ hp hq
    exact Subtype.ext (Prod.ext hu hy)
  have h := Fintype.card_le_of_injective f hinj
  rwa [Fintype.card_coe,Fintype.card_prod,gridIndex_card] at h


end Grid

section Trim
variable {I : Type u} {Y : Type v} [DecidableEq I] [DecidableEq Y]

/-- These are actual ordered pairs of different sites in one row with
the same last value (and hence different index tuples). -/
def rowCollisions (S : Finset (I×Y)) : Finset ((I×Y)×(I×Y)) :=
  (S ×ˢ S).filter (fun q=>q.1.2=q.2.2 ∧ q.1.1≠q.2.1)

/-- Choose one actual site per occupied column and bound the exact
number discarded by the ordered collision count. -/
theorem trim_row_sites (S : Finset (I×Y)) :
    ∃ T⊆S, Set.InjOn Prod.snd (T: Set (I×Y)) ∧
      T.image Prod.snd=S.image Prod.snd ∧ S.card≤T.card+(rowCollisions S).card := by
  classical
  let J := S.image Prod.snd
  have hpre (y : J) : ∃ p∈S,p.2=y.val := Finset.mem_image.mp y.property
  let f : J→I×Y := fun y=>(hpre y).choose
  have hf (y : J) : f y∈S ∧ (f y).2=y.val := (hpre y).choose_spec
  let T := J.attach.image f
  have hsub : T⊆S := by
    intro p hp
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hp
    exact (hf y).1
  have hInj : Set.InjOn Prod.snd (T : Set (I×Y)) := by
    intro p hp q hq he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    have h : i=j := Subtype.ext ((hf i).2.symm.trans (he.trans (hf j).2))
    rw [h]
  have himage : T.image Prod.snd=J := by
    ext y
    constructor
    · rintro hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨p,hsub hp,rfl⟩
    · intro hy
      exact Finset.mem_image.mpr ⟨f ⟨y,hy⟩,Finset.mem_image.mpr ⟨⟨y,hy⟩,Finset.mem_attach _ _,rfl⟩,(hf ⟨y,hy⟩).2⟩
  let D := S \ T
  have hJ (p : D) : p.val.2∈J := Finset.mem_image.mpr ⟨p.val,(Finset.mem_sdiff.mp p.property).1,rfl⟩
  let g (p : D) : (I×Y)×(I×Y) := (p.val,f ⟨p.val.2,hJ p⟩)
  have hg (p : D) : g p∈rowCollisions S := by
    let y : J := ⟨p.val.2,hJ p⟩
    have hp := Finset.mem_sdiff.mp p.property
    have hne : p.val.1≠(f y).1 := by
      intro he
      have hEq : p.val=f y := Prod.ext he (hf y).2.symm
      apply hp.2
      rw [hEq]
      exact Finset.mem_image.mpr ⟨y,Finset.mem_attach _ _,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1,(hf y).1⟩,(hf y).2.symm,hne⟩
  let g' : D→(rowCollisions S : Finset ((I×Y)×(I×Y))) := fun p=>⟨g p,hg p⟩
  have hinj : Function.Injective g' := fun p q he=>Subtype.ext (congrArg (fun z=>z.val.1) he)
  have hcard := Fintype.card_le_of_injective g' hinj
  rw [Fintype.card_coe,Fintype.card_coe] at hcard
  have hD : D.card+T.card=S.card := Finset.card_sdiff_add_card_eq_card hsub
  exact ⟨T,hsub,hInj,himage,by omega⟩

end Trim


section Retention
variable {d : ℕ} {X C Y : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]

def totalRawSites {b : Fin d→ℕ} (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) : ℕ :=
  ∑ x : X,(rawRowSites F g x).card

def totalWithinCollisions {b : Fin d→ℕ} (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) : ℕ :=
  ∑ x : X,(rowCollisions (rawRowSites F g x)).card

def totalRetainedSites {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) : ℕ := ∑ x,(G.sites x).card

omit [Fintype C] [DecidableEq C] [∀ i,Fintype (Z i)] in
theorem trim_grid_sites {b : Fin d→ℕ} (F : Finset (GridCell X Y Z)) (g : GridDraw Z b) :
    ∃ G : RetainedGrid F g,
      totalRawSites F g≤totalRetainedSites G+totalWithinCollisions F g := by
  classical
  choose S hS hInj hImg hCard using (fun x : X=>trim_row_sites (rawRowSites (X:=X) (Y:=Y) (Z:=Z) F g x))
  let G : RetainedGrid F g := ⟨S,hS,hInj⟩
  refine ⟨G,?_⟩
  unfold totalRawSites totalRetainedSites totalWithinCollisions
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun x _=>hCard x)

def goodRows {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (T0 : ℕ) : Finset X :=
  Finset.univ.filter (fun x=>T0≤(G.sites x).card)

omit [Fintype C] [DecidableEq C] [∀ i,Fintype (Z i)] in
theorem retain_good_rows {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (T T0 : ℕ) (hT : ∀ x,(G.sites x).card≤T) :
    ∃ H : RetainedGrid F g,
      (∀ x,H.sites x⊆G.sites x) ∧
      (∀ x∈goodRows G T0,(H.sites x).card=T0) ∧
      (∀ x∉goodRows G T0,H.sites x=∅) ∧
      totalRetainedSites G≤Fintype.card X*T0+(goodRows G T0).card*T := by
  classical
  have hchoose (x : X) :
      ∃ S⊆G.sites x, (x∈goodRows G T0→S.card=T0) ∧
        (x∉goodRows G T0→S=∅) := by
    by_cases hx : x∈goodRows G T0
    · obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hx).2
      exact ⟨S,hS,fun _=>hcard,fun h=>(h hx).elim⟩
    · exact ⟨∅,Finset.empty_subset _,fun h=>(hx h).elim,fun _=>rfl⟩
  choose S hS hcard hzero using hchoose
  let H : RetainedGrid F g :=
    ⟨S,fun x=>(hS x).trans (G.sub_raw x),fun x=>(G.unique_column x).mono (hS x)⟩
  refine ⟨H,hS,hcard,hzero,?_⟩
  unfold totalRetainedSites
  calc
    _ ≤ ∑ x,(T0+if x∈goodRows G T0 then T else 0) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x∈goodRows G T0
      · have ht := hT x
        simp [hx];omega
      · have hb : ¬ T0≤(G.sites x).card := by simpa [goodRows] using hx
        simp [hx];omega
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.sum_filter]
      simp

omit [Fintype C] [DecidableEq C] [∀ i,Fintype (Z i)] in
/-- The source's last trimming count, with the real ratio and floor
input kept explicit. -/
theorem retained_rows_count {b : Fin d→ℕ} {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (T T0 : ℕ) (gP : ℝ) (hgP : 0<gP) (hTpos : 0<T)
    (hT : ∀ x,(G.sites x).card≤T) (h0 : (T0:ℝ)≤(T:ℝ)/gP)
    (hZ : 4*(Fintype.card X:ℝ)*(T:ℝ)/gP≤(totalRetainedSites G:ℝ)) :
    ∃ H : RetainedGrid F g,
      (∀ x,H.sites x⊆G.sites x) ∧
      (∀ x∈goodRows G T0,(H.sites x).card=T0) ∧
      (Fintype.card X:ℝ)/gP≤((goodRows G T0).card:ℝ) := by
  obtain ⟨H,hs,hc,_,hZ'⟩ := retain_good_rows G T T0 hT
  have hT' : 0<(T:ℝ) := by exact_mod_cast hTpos
  have hr : (totalRetainedSites G:ℝ)≤(Fintype.card X:ℝ)*T0+((goodRows G T0).card:ℝ)*T := by
    exact_mod_cast hZ'
  refine ⟨H,hs,hc,?_⟩
  have hle := mul_le_mul_of_nonneg_left h0 (show 0≤(Fintype.card X:ℝ) by positivity)
  apply (div_le_iff₀ hgP).mpr
  have hh := (div_le_iff₀ hgP).mp hZ
  have hh0 := (le_div_iff₀ hgP).mp h0
  nlinarith [mul_le_mul_of_nonneg_left hr hgP.le,mul_le_mul_of_nonneg_left hh0
    (show 0≤(Fintype.card X:ℝ) by positivity)]

end Retention

section UniformGrid
variable {d : ℕ} {Z : Fin d→Type u} [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
  [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}

/-- Separate the one slot used on every axis from every unused
position. This is an actual bijection of independent uniform lists. -/
noncomputable def splitGridTuple (u : GridIndex b) :
    GridDraw Z b ≃ (GridTuple Z × (∀ i, {j : Fin (b i) // j≠u i}→Z i)) where
  toFun g := (gridValue g u,fun i j=>g i j.val)
  invFun p i j := if h : j=u i then p.1 i else p.2 i ⟨j,h⟩
  left_inv g := by
    funext i j
    by_cases h : j=u i <;> simp [gridValue,h]
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [gridValue]
    · funext i j
      simp [j.property]

omit [∀ i,DecidableEq (Z i)] in
/-- The value at a fixed index tuple is exactly uniform on the actual
intermediate alphabet product. -/
theorem gridValue_uniform (u : GridIndex b) (Q : GridTuple Z→Prop) :
    uniformProb (fun g : GridDraw Z b=>Q (gridValue g u))=uniformProb Q := by
  classical
  let Rest := ∀ i, {j : Fin (b i) // j≠u i}→Z i
  let e := splitGridTuple (Z:=Z) u
  let e' : {g : GridDraw Z b // Q (gridValue g u)} ≃
      ({z : GridTuple Z // Q z} × Rest) :=
    { toFun g := (⟨(e g.val).1,g.property⟩,(e g.val).2)
      invFun p := ⟨e.symm (p.1.val,p.2),by
        have h := congrArg Prod.fst (e.apply_symm_apply (p.1.val,p.2))
        change gridValue (e.symm (p.1.val,p.2)) u=p.1.val at h
        rw [h]
        exact p.1.property⟩
      left_inv g := Subtype.ext (e.symm_apply_apply g.val)
      right_inv p := by
        have h := e.apply_symm_apply (p.1.val,p.2)
        apply Prod.ext
        · exact Subtype.ext (congrArg Prod.fst h)
        · change (e (e.symm (p.1.val,p.2))).2=p.2
          exact congrArg Prod.snd h }
  rw [uniformProb_eq_card,uniformProb_eq_card,Fintype.card_congr e',Fintype.card_congr e,
    Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  have hr : (Fintype.card Rest:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_mul_right _ _ hr]

/-- Split a chosen set of distinct slots on one axis from every
remaining draw, allowing all alphabets to have different sizes. -/
noncomputable def splitGridSlots (i : Fin d) (K : Finset (Fin (b i))) :
    GridDraw Z b ≃ (({j : Fin (b i) // j∈K}→Z i) ×
      (({j : Fin (b i) // j∉K}→Z i) × (∀ j : {j : Fin d // j≠i},Fin (b j.val)→Z j.val))) :=
  ((Equiv.piSplitAt i (fun j=>Fin (b j)→Z j)).trans
      (Equiv.prodCongr (Equiv.piEquivPiSubtypeProd (fun j : Fin (b i)=>j∈K) (fun _=>Z i)) (Equiv.refl _))).trans
    (Equiv.prodAssoc _ _ _)

omit [∀ i,DecidableEq (Z i)] in
/-- A finite event determines every selected slot once all other
positions are fixed. Its actual uniform probability is at most
the reciprocal number of possible selected assignments. -/
theorem grid_slots_probability_le (i : Fin d) (K : Finset (Fin (b i)))
    (Q : GridDraw Z b→Prop)
    (hdet : ∀ g g',Q g → Q g' →
      (∀ j, j≠i → ∀ k,g j k=g' j k) →
      (∀ k∉K,g i k=g' i k) → g=g') :
    uniformProb Q≤1/(Fintype.card (Z i):ℝ)^K.card := by
  classical
  let Rest := ({j : Fin (b i) // j∉K}→Z i) ×
      (∀ j : {j : Fin d // j≠i},Fin (b j.val)→Z j.val)
  let Selected := {j : Fin (b i) // j∈K}→Z i
  let e := splitGridSlots (Z:=Z) i K
  let f : {g : GridDraw Z b // Q g}→Rest := fun g=>(e g.val).2
  have hinj : Function.Injective f := by
    intro g g' he
    apply Subtype.ext
    apply hdet _ _ g.property g'.property
    · intro j hj k
      have h := congrArg (fun r : Rest=>r.2 ⟨j,hj⟩ k) he
      exact h
    · intro k hk
      have h := congrArg (fun r : Rest=>r.1 ⟨k,hk⟩) he
      exact h
  have hcard : Fintype.card {g : GridDraw Z b // Q g}≤Fintype.card Rest :=
    Fintype.card_le_of_injective f hinj
  have hΩ : Fintype.card (GridDraw Z b)=Fintype.card Selected*Fintype.card Rest :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hsel : Fintype.card Selected=Fintype.card (Z i)^K.card := by
    unfold Selected
    rw [Fintype.card_fun,Fintype.card_coe]
  have hr : (Fintype.card Rest:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [uniformProb_eq_card,hΩ,hsel,Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ (Fintype.card Rest:ℝ)/((Fintype.card (Z i):ℝ)^K.card*(Fintype.card Rest:ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by
      have hz : (Fintype.card (Z i):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
      field_simp [hr,hz]

end UniformGrid

section CollisionMoments
variable {d : ℕ} {X C Y : Type u} {Z : Fin d→Type u}
  
  [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}

def markedPairCollision (E : C→Finset (GridCell X Y Z)) (x x' : X)
    (u v : GridIndex b) (c c' : C) (g : GridDraw Z b) : Prop :=
  ∃ y,(x,gridValue g u,y)∈E c ∧ (x',gridValue g v,y)∈E c'

/-- With prescribed marks at each endpoint, fixing all other positions
leaves at most one value of each second slot in the collision list.
The actual event is bounded without conditioning on prior success. -/
theorem grid_collision_list_probability_le
    {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E)
    (x x' : X) (i : Fin d) {a : ℕ}
    (u v : Fin a→GridIndex b) (c c' : Fin a→C)
    (hV : Function.Injective (fun t=>v t i))
    (hUV : ∀ s t,u s i≠v t i) :
    uniformProb (fun g : GridDraw Z b=>∀ t,markedPairCollision E x x' (u t) (v t) (c t) (c' t) g)≤
      1/(Fintype.card (Z i):ℝ)^a := by
  classical
  let K : Finset (Fin (b i)) := Finset.univ.image (fun t=>v t i)
  have hcard : K.card=a := by simp [K,Finset.card_image_of_injective _ hV]
  calc _ ≤ 1/(Fintype.card (Z i):ℝ)^K.card := ?_
       _ = _ := by rw [hcard]
  apply grid_slots_probability_le i K
  intro g g' hg hg' hOther hOutside
  funext j k
  by_cases hj : j=i
  · subst j
    by_cases hk : k∈K
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hk
      have hu : gridValue g (u t)=gridValue g' (u t) := by
        funext j
        by_cases hji : j=i
        · subst j
          apply hOutside
          intro he
          obtain ⟨s,_,hs⟩ := Finset.mem_image.mp he
          exact hUV t s hs.symm
        · exact hOther j hji (u t j)
      obtain ⟨y,hy,hy'⟩ := hg t
      obtain ⟨z,hz,hz'⟩ := hg' t
      rw [←hu] at hz
      have he := hL.last_unique (c t) x _ _ _ hy hz
      subst z
      exact hL.middle_unique (c' t) x' y _ _ i hy' hz'
        (fun j hj=>hOther j hj (v t j))
    · exact hOutside k hk
  · exact hOther j hj k

/-- The one-collision bound uses any differing axis of two index
tuples, and works even if both sampled values are equal. -/
theorem grid_collision_pair_probability_le
    {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E)
    (x x' : X) (i : Fin d) (u v : GridIndex b) (c c' : C) (hne : u i≠v i) :
    uniformProb (markedPairCollision E x x' u v c c')≤1/(Fintype.card (Z i):ℝ) := by
  have h := grid_collision_list_probability_le (a:=1) hL x x' i
    (fun _=>u) (fun _=>v) (fun _=>c) (fun _=>c')
    (fun a b _=>Subsingleton.elim a b) (fun _ _=>hne)
  have he : (fun g : GridDraw Z b=>∀ _ : Fin 1, markedPairCollision E x x' u v c c' g)=
      markedPairCollision E x x' u v c c' := by
    funext g
    exact propext ⟨fun h=>h 0,fun h _=>h⟩
  rw [he] at h
  simpa using h

end CollisionMoments

end SharpSparseBases
