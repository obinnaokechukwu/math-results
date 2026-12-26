module
public import SharpSparseBases.WeightedFiniteGreedy
public import SharpSparseBases.WeightedGridCoincidences

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
open WeightedMarked WeightedGreedy

section
variable {X C : Type} {d N:ℕ} {Z:Fin d→Type}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

def retainedRowMarks {b:Fin d→ℕ} {F:Finset (GridCell X (Fin N) Z)} {g:GridDraw Z b}
    (E:C→Finset (GridCell X (Fin N) Z)) (G:RetainedGrid F g) (x:X) (y:Fin N) : Finset C :=
  Finset.univ.filter (fun c=>y∈GridMarkedColumns E G x c)

omit [Fintype X] [∀i,Fintype (Z i)] in
theorem retainedRowMarks_columns {b:Fin d→ℕ} {F:Finset (GridCell X (Fin N) Z)} {g:GridDraw Z b}
    (E:C→Finset (GridCell X (Fin N) Z)) (G:RetainedGrid F g) (x:X) (c:C) :
    markColumns (GridRowColumns G x) (retainedRowMarks E G x) c=GridMarkedColumns E G x c := by
  ext y
  simp only [markColumns,retainedRowMarks,Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_iff_right_of_imp (fun h=>GridMarkedColumns_subset E G x c h)

omit [DecidableEq C] [Fintype X] [∀i,Fintype (Z i)] in
theorem retainedRowMarks_exact_cell {b:Fin d→ℕ} {F:Finset (GridCell X (Fin N) Z)} {g:GridDraw Z b}
    (E:C→Finset (GridCell X (Fin N) Z)) (G:RetainedGrid F g) (x:X)
    (p:GridIndex b×Fin N) (hp:p∈G.sites x) :
    retainedRowMarks E G x p.2=Marks E (x,gridValue g p.1,p.2) := by
  ext c
  simp only [retainedRowMarks,Marks,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
    have hq' := Finset.mem_filter.mp hq
    have heq := G.unique_column x hq'.1 hp he
    rw [heq] at hq'
    exact hq'.2
  · intro hc
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hc⟩,rfl⟩

theorem restricted_degree {P:X→Prop} [DecidablePred P] (S:Finset X) :
    (Finset.univ.filter (fun x:↥S=>P x.val)).card≤
      (Finset.univ.filter P).card := by
  classical
  have he : (Finset.univ.filter (fun x:↥S=>P x.val)).image Subtype.val⊆Finset.univ.filter P := by
    intro x hx
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
  rw [←Finset.card_image_of_injOn (fun a _ b _ h=>Subtype.ext h)]
  exact Finset.card_le_card he

omit [∀i,Fintype (Z i)] in
/-- Actual row and marked families from the retained dyadic class, restricted
to the trimmed good rows. All three degrees are inherited without assumption. -/
theorem retainedRowMarks_degrees {b:Fin d→ℕ} {F:Finset (GridCell X (Fin N) Z)} {g:GridDraw Z b}
    {E:C→Finset (GridCell X (Fin N) Z)} (hL:PartialGridLatin E)
    (hF:F⊆MarkedCells E) (G:RetainedGrid F g) (S:Finset X)
    (v:ℕ) (hclass:F⊆dyadicClass E v) :
    let I : ↥S→Finset (Fin N):=fun x=>GridRowColumns G x.val
    let M : ↥S→Fin N→Finset C:=fun x=>retainedRowMarks E G x.val
    let ell := ∏ i,b i
    (∀x y,y∈I x→2^v≤(M x y).card ∧ (M x y).card≤2*2^v) ∧
    (∀x c,(markColumns (I x) (M x) c).card≤ell) ∧
    (∀y,(Finset.univ.filter (fun x=>y∈I x)).card≤Fintype.card C*ell) ∧
    (∀c y,(Finset.univ.filter (fun x=>y∈markColumns (I x) (M x) c)).card≤ell) := by
  classical
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro x y hy
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hy
    subst y
    rw [retainedRowMarks_exact_cell E G x.val p hp]
    have hh := dyadicClass_card_bounds E v (hclass (Finset.mem_filter.mp (G.sub_raw x.val hp)).2)
    exact ⟨hh.1,by rw [pow_succ] at hh; omega⟩
  · intro x c
    rw [retainedRowMarks_columns]
    exact grid_row_mark_degree hL G x.val c
  · intro y
    exact (restricted_degree (P:=fun x=>y∈GridRowColumns G x) S).trans (grid_column_degree hL hF G y)
  · intro c y
    simp_rw [retainedRowMarks_columns]
    exact (restricted_degree (P:=fun x=>y∈GridMarkedColumns E G x c) S).trans (grid_mark_column_degree hL G c y)

end
end SharpSparseBases
