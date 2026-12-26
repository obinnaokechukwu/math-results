module
public import SharpSparseBases.AlgorithmMachineGridSiteSource
public import SharpSparseBases.AlgorithmSampleTrials

/-! Canonical literal chosen grid axis record lists, with row and
last alphabets in natural rank order. The source intermediate axis
list stores actual values of the chosen grid g, not all grid sites.
Each site coordinate's selected physical rank is exactly the rank
of the corresponding actual source cell. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridChosenSource
open SharpSparseBases.Algorithm
variable {d R N C : ℕ} {Z : Fin d→Type} {b z : Fin d→ℕ}

theorem ofFn_snoc {n:ℕ} {A:Type} (f:Fin n→A) (a:A): List.ofFn (Fin.snoc f a)=List.ofFn f++[a] := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  by_cases h:j<n
  · rw [List.getElem_append_left (by simpa using h),List.getElem_ofFn,List.getElem_ofFn]
    change @Fin.snoc n (fun _=>A) f a (Fin.castSucc ⟨j,h⟩)=f ⟨j,h⟩
    exact @Fin.snoc_castSucc n (fun _=>A) a f ⟨j,h⟩
  · have he:j=n:=by simp at hj;omega
    subst j
    rw [List.getElem_append_right (by simp),List.getElem_ofFn]
    change @Fin.snoc n (fun _=>A) f a (Fin.last n)=( [a]:List A)[n-(List.ofFn f).length]'(by simp)
    simp

def labels (rz:∀ i,Z i≃Fin (z i)):Fin (d+2)→List (Recount.Label R N Z):=
  Fin.cons (List.ofFn fun x:Fin R=>Sum.inl x)
    (Fin.snoc (fun i=>List.ofFn fun j:Fin (z i)=>Sum.inr (Sum.inl ⟨i,(rz i).symm j⟩))
      (List.ofFn fun y:Fin N=>Sum.inr (Sum.inr y)))
def chosen (rz:∀ i,Z i≃Fin (z i)) (g:GridDraw Z b):Fin (d+2)→List ℕ:=
  Fin.cons (List.range R) (Fin.snoc (fun i=>List.ofFn fun j:Fin (b i)=>(rz i (g i j)).val) (List.range N))
def coords (x:Fin R) (p:GridIndex b) (y:Fin N):Fin (d+2)→ℕ:=Fin.cons x.val (Fin.snoc (fun i=>(p i).val) y.val)
def actualRanks (rz:∀ i,Z i≃Fin (z i)) (g:GridDraw Z b) (x:Fin R) (p:GridIndex b) (y:Fin N):Fin (d+2)→ℕ:=
  Fin.cons x.val (Fin.snoc (fun i=>(rz i (g i (p i))).val) y.val)
theorem chosen_length (rz:∀ i,Z i≃Fin (z i)) (g:GridDraw Z b):
    (fun i=>(chosen rz g (R:=R) (N:=N) i).length)=LocalGridLookup.rad d R N b := by
  have h:List.ofFn (fun i=>(chosen rz g (R:=R) (N:=N) i).length)=List.ofFn (LocalGridLookup.rad d R N b):=by
    rw [LocalGridLookup.rad_list]
    change List.ofFn (List.length ∘ chosen rz g (R:=R) (N:=N))=_
    rw [←List.map_ofFn,chosen,List.ofFn_cons,ofFn_snoc]
    simp [LocalGridMembership.dims,List.map_ofFn,Function.comp_def]
  exact List.ofFn_injective h

theorem coord_valid (rz:∀ i,Z i≃Fin (z i)) (g:GridDraw Z b) (x:Fin R) (p:GridIndex b) (y:Fin N):
    ∀ i,coords x p y i<(chosen rz g (R:=R) (N:=N) i).length := by
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [coords,chosen]
  · refine Fin.lastCases ?_ (fun k=>?_) j
    · simp [coords,chosen]
    · simp [coords,chosen]

theorem selected_exact (rz:∀ i,Z i≃Fin (z i)) (g:GridDraw Z b) (x:Fin R) (p:GridIndex b) (y:Fin N):
    GridRankSelection.selected (coords x p y) (chosen rz g) (coord_valid rz g x p y)=actualRanks rz g x p y := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [GridRankSelection.selected,coords,chosen,actualRanks]
  · refine Fin.lastCases ?_ (fun k=>?_) j
    · simp [GridRankSelection.selected,coords,chosen,actualRanks]
    · simp [GridRankSelection.selected,coords,chosen,actualRanks]

theorem actualRanks_valid (rz:∀ i,Z i≃Fin (z i)) (g:GridDraw Z b) (x:Fin R) (p:GridIndex b) (y:Fin N):
    ∀ i,actualRanks rz g x p y i<(labels rz (R:=R) (N:=N) i).length := by
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [actualRanks,labels]
  · refine Fin.lastCases ?_ (fun k=>?_) j
    · simp [actualRanks,labels]
    · simp [actualRanks,labels]

theorem labels_of_site (rz:∀ i,Z i≃Fin (z i)) (g:GridDraw Z b) (x:Fin R) (p:GridIndex b) (y:Fin N):
    List.ofFn (CellAddressWriter.selected (labels rz) (actualRanks rz g x p y) (actualRanks_valid rz g x p y))=Recount.labels (x,gridValue g p,y) := by
  have h:CellAddressWriter.selected (labels rz) (actualRanks rz g x p y) (actualRanks_valid rz g x p y)=
      Fin.cons (Sum.inl x) (Fin.snoc (fun i=>Sum.inr (Sum.inl ⟨i,g i (p i)⟩)) (Sum.inr (Sum.inr y))):=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [CellAddressWriter.selected,actualRanks,labels]
    · refine Fin.lastCases ?_ (fun k=>?_) j
      · simp [CellAddressWriter.selected,actualRanks,labels]
      · simp [CellAddressWriter.selected,actualRanks,labels]
  rw [h,List.ofFn_cons,ofFn_snoc]
  rfl

theorem original_sizes (rz:∀ i,Z i≃Fin (z i)) : CellAddressWriter.axisLengths (labels rz (R:=R) (N:=N))=LocalGridLookup.rad d R N z := by
  apply List.ofFn_injective
  rw [LocalGridLookup.rad_list]
  change List.ofFn (List.length ∘ labels rz (R:=R) (N:=N))=_
  rw [←List.map_ofFn,labels,List.ofFn_cons,ofFn_snoc]
  simp [LocalGridMembership.dims,List.map_ofFn,Function.comp_def]

theorem actual_key (rz:∀ i,Z i≃Fin (z i)) (g:GridDraw Z b) (x:Fin R) (p:GridIndex b) (y:Fin N):
    List.ofFn (actualRanks rz g x p y)=LocalGridMembership.key (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) (x,gridValue g p,y):=by
  rw [actualRanks,List.ofFn_cons,ofFn_snoc]
  rfl
end SharpSparseBases.Algorithm.Binary.GridChosenSource
