module
public import SharpSparseBases.AlgorithmTrialDomains
public import SharpSparseBases.WeightedMoment
import all SharpSparseBases.WeightedGreedy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
open WeightedMarked WeightedGreedy

theorem Zrow_empty_mark {N b k:ℕ} (I:Finset (Fin N)) (Y:WeightedMarked.Sample N b) :
    Zrow k I ∅ Y=0 := by
  unfold Zrow markedOccurrence indicator
  simp

theorem success_empty_false {N b k:ℕ} (hk:0<k) (Y:WeightedMarked.Sample N b) {D:Finset (Fin b)}
    (hD:D∈witnessSets b k) : ¬success ∅ Y D := by
  have hcard := witnessSets_mem.mp hD
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<D.card)
  intro h
  exact Finset.notMem_empty _ (h i hi)

/-- Exact subfamily sum: no dummy row or mark contributes. -/
theorem sum_subfamily {A:Type*} [Fintype A] [DecidableEq A] (S:Finset A)
    (f:A→ℝ) (h:∀a,a∉S→f a=0) :
    (∑ a,f a)=∑ a:↥S,f a.val := by
  calc
    _ = ∑ a∈S,f a := (Finset.sum_subset (Finset.subset_univ _) (fun a _ hn=>h a hn)).symm
    _ = _ := by rw [Finset.univ_eq_attach,Finset.sum_attach]

theorem markColumns_empty_I {N:ℕ} {C:Type*} [DecidableEq C] (M:Fin N→Finset C) (c:C) :
    markColumns (∅:Finset (Fin N)) M c=∅ := by simp [markColumns]

theorem Zrow_empty_I {N b k:ℕ} (I:Finset (Fin N)) (Y:WeightedMarked.Sample N b)
    (h:I=∅) (Ic:Finset (Fin N)) (hc:Ic⊆I) :
    Zrow k I Ic Y=0 := by
  subst I
  have hi:Ic=∅ := Finset.subset_empty.mp hc
  subst Ic
  exact Zrow_empty_mark _ _

variable {Row C:Type*} [Fintype Row] [DecidableEq Row] [Fintype C] [DecidableEq C]

omit [Fintype C] in
theorem Zmark_subrows {N b k:ℕ} (I:Row→Finset (Fin N)) (M:Row→Fin N→Finset C)
    (S:Finset Row) (hout:∀x,x∉S→I x=∅) (Y:WeightedMarked.Sample N b) (c:C) :
    Z k I M Y c=Z k (fun x:↥S=>I x.val) (fun x=>M x.val) Y c := by
  unfold Z Zmark
  exact sum_subfamily S _ (fun x hx=>Zrow_empty_I (I x) Y (hout x hx) _ (Finset.filter_subset _ _))

omit [Fintype C] in
theorem Jprime_subrows {N b g k:ℕ} (hk:0<k)
    (I:Row→Finset (Fin N)) (M:Row→Fin N→Finset C)
    (S:Finset Row) (hout:∀x,x∉S→I x=∅) (Y:WeightedMarked.Sample N b) :
    Jprime g k I M Y=Jprime g k (fun x:↥S=>I x.val) (fun x=>M x.val) Y := by
  unfold Jprime
  congr 1
  apply sum_subfamily
  intro x hx
  apply Finset.sum_eq_zero
  intro D hD
  rw [hout x hx]
  have hh := success_empty_false hk Y hD
  simp [indicator,hh]

def restrictMarkset (M:Finset C) (S:Finset C) : Finset ↥S :=
  Finset.univ.filter fun c=>c.val∈M

omit [Fintype C] in
theorem restrictMarkset_card (M S:Finset C) (h:M⊆S) :
    (restrictMarkset M S).card=M.card := by
  classical
  have he:(restrictMarkset M S).image Subtype.val=M := by
    ext c
    constructor
    · intro hc
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp ha).2
    · intro hc
      exact Finset.mem_image.mpr ⟨⟨c,h hc⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,rfl⟩
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg Finset.card he)

omit [Fintype C] in
theorem restrictMarkset_disjoint (M M' S:Finset C) (h:M⊆S) (_h':M'⊆S) :
    Disjoint (restrictMarkset M S) (restrictMarkset M' S) ↔ Disjoint M M' := by
  classical
  rw [Finset.disjoint_left,Finset.disjoint_left]
  constructor
  · intro hh c hc hc'
    exact hh (a:=⟨c,h hc⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc'⟩)
  · intro hh c hc hc'
    exact hh (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hc').2


theorem K_subrows {N b k:ℕ}
    (I:Row→Finset (Fin N)) (M:Row→Fin N→Finset C)
    (S:Finset Row) (hout:∀x,x∉S→I x=∅) (Y:WeightedMarked.Sample N b) :
    K k I M Y=K k (fun x:↥S=>I x.val) (fun x=>M x.val) Y := by
  unfold K
  simp_rw [Zmark_subrows I M S hout]

omit [Fintype C] in
theorem markColumns_submark {N:ℕ} (I:Finset (Fin N)) (M:Fin N→Finset C)
    (S:Finset C) (c:↥S) :
    markColumns I (fun y=>restrictMarkset (M y) S) c=markColumns I M c.val := by
  ext y
  simp [markColumns,restrictMarkset]

omit [Fintype C] [DecidableEq Row] in
theorem Zmark_submark {N b k:ℕ}
    (I:Row→Finset (Fin N)) (M:Row→Fin N→Finset C) (S:Finset C)
    (Y:WeightedMarked.Sample N b) (c:↥S) :
    Z k I M Y c.val=Z k I (fun x y=>restrictMarkset (M x y) S) Y c := by
  unfold Z
  simp_rw [markColumns_submark]

omit [DecidableEq Row] in
theorem K_submarks {N b k:ℕ}
    (I:Row→Finset (Fin N)) (M:Row→Fin N→Finset C)
    (S:Finset C) (hout:∀x y,M x y⊆S) (Y:WeightedMarked.Sample N b) :
    K k I M Y=K k I (fun x y=>restrictMarkset (M x y) S) Y := by
  unfold K
  rw [sum_subfamily S _]
  · simp_rw [Zmark_submark I M S]
  · intro c hc
    have he (x:Row) : markColumns (I x) (M x) c=∅ := by
      ext y
      simp only [markColumns,Finset.mem_filter,Finset.notMem_empty,iff_false]
      exact fun hy=>hc (hout x y hy.2)
    unfold Z Zmark
    simp_rw [he,Zrow_empty_mark]
    simp

omit [Fintype C] [DecidableEq Row] in
theorem Jprime_submarks {N b k g:ℕ}
    (I:Row→Finset (Fin N)) (M:Row→Fin N→Finset C)
    (S:Finset C) (hout:∀x y,M x y⊆S) (Y:WeightedMarked.Sample N b) :
    Jprime g k I M Y=Jprime g k I (fun x y=>restrictMarkset (M x y) S) Y := by
  unfold Jprime
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro D _
  have he : badPairs (M x) Y D=badPairs (fun y=>restrictMarkset (M x y) S) Y D := by
    ext p
    simp only [badPairs,Finset.mem_filter]
    rw [restrictMarkset_disjoint _ _ _ (hout x _) (hout x _)]
  rw [he]

end SharpSparseBases.Algorithm
