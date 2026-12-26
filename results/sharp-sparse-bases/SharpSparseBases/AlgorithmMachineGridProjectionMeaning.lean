module
public import SharpSparseBases.AlgorithmMachineGridFoldOr
public import SharpSparseBases.AlgorithmMachineGridMaskMarks
public import SharpSparseBases.AlgorithmSampleTrials
public import SharpSparseBases.AlgorithmMachineLocalDense
public import SharpSparseBases.WeightedGridBridge

/-! Exact logical projection of the actual retained/trimmed physical
site mask and original marks. OR across the same tuple-major blocks
is row coverage; gated original marks OR across the same blocks is
exactly the source marked-column family. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridProjectionMeaning
open SharpSparseBases.Algorithm WeightedGreedy

theorem finalSeen_length (L:ℕ) (s:List Bool) (rows:List (List Bool)) (hs:s.length=L) (h:∀ r∈rows,r.length=L):
    (GridFoldOr.finalSeen s rows).length=L:=by
  rw [GridFoldOr.finalSeen_length s rows (by intro r hr;rw [hs];exact h r hr),hs]

set_option linter.unusedSimpArgs false in
theorem fold_at (L:ℕ) (s:List Bool) (rows:List (List Bool)) (hs:s.length=L) (h:∀ r∈rows,r.length=L)
    (j:Fin L): (GridFoldOr.finalSeen s rows)[j.val]?.getD false=true ↔ s[j.val]?.getD false=true ∨ ∃ r∈rows,r[j.val]?.getD false=true := by
  induction rows generalizing s with
  | nil=>simp [GridFoldOr.finalSeen]
  | cons r rs ih=>
    have hr:=h r (by simp)
    have hlen:(GridFoldOr.covered s r).length=L:=by simp [GridFoldOr.covered,List.length_zipWith,hs,hr]
    have hj:j.val<s.length:=by omega
    have hj':j.val<r.length:=by omega
    have hj'':j.val<(GridFoldOr.covered s r).length:=by omega
    have hc:(GridFoldOr.covered s r)[j.val]?.getD false=(s[j.val]?.getD false||r[j.val]?.getD false):=by
      simp [List.getElem?_eq_getElem,hj,hj',hj'',GridFoldOr.covered,List.getElem_zipWith]
    change (GridFoldOr.finalSeen (GridFoldOr.covered s r) rs)[j.val]?.getD false=true ↔ _
    rw [ih _ hlen (fun t ht=>h t (by simp [ht])),hc]
    simp only [Bool.or_eq_true,List.mem_cons,exists_eq_or_imp]
    tauto

variable {d R N C : ℕ} {b:Fin d→ℕ} {Z:Fin d→Type}
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

def selectedBlocks {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (G:RetainedGrid F g) (x:Fin R):List (List Bool):=
  (enumIndex b).map fun p=>List.ofFn fun y:Fin N=>decide ((p,y)∈G.sites x)

def markBlocks {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g) (x:Fin R):List (List Bool):=
  (enumIndex b).map fun p=>List.ofFn fun z:Fin (N*C)=>
    let v:Fin N×Fin C:=finProdFinEquiv.symm z
    decide ((p,v.1)∈G.sites x ∧ (x,gridValue g p,v.1)∈E v.2)

omit [∀ i,Fintype (Z i)] in
theorem selected_fold {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (G:RetainedGrid F g) (x:Fin R):
    GridFoldOr.finalSeen (GridFoldOr.tokens N) (selectedBlocks G x)=List.ofFn (fun y:Fin N=>decide (y∈GridRowColumns G x)):=by
  have hlen:∀r∈selectedBlocks G x,r.length=N:=by
    intro r hr;obtain ⟨p,_,rfl⟩:=List.mem_map.mp hr;simp
  have hl: (GridFoldOr.finalSeen (GridFoldOr.tokens N) (selectedBlocks G x)).length=N:=finalSeen_length N _ _ (by simp [GridFoldOr.tokens]) hlen
  apply List.ext_getElem (by simpa using hl)
  intro j hj hj'
  have hjN:j<N:=by omega
  let y:Fin N:=⟨j,hjN⟩
  have h:=fold_at N (GridFoldOr.tokens N) (selectedBlocks G x) (by simp [GridFoldOr.tokens]) hlen y
  apply Bool.eq_iff_iff.mpr
  rw [List.getElem?_eq_getElem hj,Option.getD_some] at h
  have hz:(GridFoldOr.tokens N)[y.val]?.getD false=false:=by simp [GridFoldOr.tokens,y,y.isLt]
  rw [hz] at h
  simp only [Bool.false_eq_true,false_or] at h
  rw [List.getElem_ofFn,decide_eq_true_eq]
  change _↔y∈GridRowColumns G x
  rw [h]
  constructor
  · intro hh
    obtain ⟨r,hr,hv⟩:=hh
    obtain ⟨p,_,rfl⟩:=List.mem_map.mp hr
    exact Finset.mem_image.mpr ⟨(p,y),by simpa [y,hjN] using hv,rfl⟩
  · intro hy
    obtain ⟨⟨p,y'⟩,hp,he⟩:=Finset.mem_image.mp hy
    change y'=y at he;subst y'
    refine ⟨_,List.mem_map.mpr ⟨p,enumIndex_complete b p,rfl⟩,?_⟩
    simpa [y,hjN] using hp

omit [∀ i,Fintype (Z i)] in
theorem marked_fold {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g) (x:Fin R):
    GridFoldOr.finalSeen (GridFoldOr.tokens (N*C)) (markBlocks E G x)=
      List.ofFn (fun z:Fin (N*C)=>let v:Fin N×Fin C:=finProdFinEquiv.symm z;decide (v.1∈GridMarkedColumns E G x v.2)) := by
  have hlen:∀r∈markBlocks E G x,r.length=N*C:=by
    intro r hr;obtain ⟨p,_,rfl⟩:=List.mem_map.mp hr;simp
  have hl: (GridFoldOr.finalSeen (GridFoldOr.tokens (N*C)) (markBlocks E G x)).length=N*C:=finalSeen_length _ _ _ (by simp [GridFoldOr.tokens]) hlen
  apply List.ext_getElem (by simpa using hl)
  intro j hj hj'
  have hjNC:j<N*C:=by omega
  let z:Fin (N*C):=⟨j,hjNC⟩
  let v:Fin N×Fin C:=finProdFinEquiv.symm z
  have h:=fold_at (N*C) (GridFoldOr.tokens (N*C)) (markBlocks E G x) (by simp [GridFoldOr.tokens]) hlen z
  apply Bool.eq_iff_iff.mpr
  rw [List.getElem?_eq_getElem hj,Option.getD_some] at h
  have hz:(GridFoldOr.tokens (N*C))[z.val]?.getD false=false:=by simp [GridFoldOr.tokens,z,z.isLt]
  rw [hz] at h
  simp only [Bool.false_eq_true,false_or] at h
  rw [List.getElem_ofFn,decide_eq_true_eq]
  change _↔v.1∈GridMarkedColumns E G x v.2
  rw [h]
  constructor
  · intro hh
    obtain ⟨r,hr,hval⟩:=hh
    obtain ⟨p,_,rfl⟩:=List.mem_map.mp hr
    have hv: (p,v.1)∈G.sites x ∧ (x,gridValue g p,v.1)∈E v.2:=by simpa [v,z,hjNC] using hval
    exact Finset.mem_image.mpr ⟨(p,v.1),Finset.mem_filter.mpr hv,rfl⟩
  · intro hy
    obtain ⟨⟨p,y'⟩,hp,he⟩:=Finset.mem_image.mp hy
    change y'=v.1 at he;subst y'
    refine ⟨_,List.mem_map.mpr ⟨p,enumIndex_complete b p,rfl⟩,?_⟩
    simpa [v,z,hjNC,markedRowSites] using hp
theorem product_flatten {N C : ℕ} {A:Type} (f:Fin N→Fin C→A):
    (List.ofFn (fun y:Fin N=>List.ofFn (f y))).flatten=
      List.ofFn (fun z:Fin (N*C)=>let v:Fin N×Fin C:=finProdFinEquiv.symm z;f v.1 v.2) := by
  have hl:((List.ofFn fun y:Fin N=>List.ofFn (f y)).flatten).length=N*C:=by simp [List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const,List.sum_replicate]
  apply List.ext_getElem (by simpa using hl)
  intro j hj hj'
  have hjNC:j<N*C:=by omega
  let z:Fin (N*C):=⟨j,hjNC⟩
  let v:Fin N×Fin C:=finProdFinEquiv.symm z
  have hval:v.1.val*C+v.2.val=j:=by
    have h:=finProdFinEquiv.apply_symm_apply z
    simpa [finProdFinEquiv,Nat.add_comm,Nat.mul_comm,v,z] using congrArg Fin.val h
  have h:=LocalDense.block_lookup (List.ofFn (fun y:Fin N=>y)) (fun y=>List.ofFn (f y)) C v.1.val v.2.val v.1
    (by simp) (by simp [v.1.isLt]) v.2.isLt
  rw [hval] at h
  have he:((List.ofFn fun y:Fin N=>y).flatMap fun y=>List.ofFn (f y))=(List.ofFn fun y:Fin N=>List.ofFn (f y)).flatten:=by rw [List.flatMap_def,List.map_ofFn];rfl
  rw [he] at h
  rw [List.getElem?_eq_getElem hj] at h
  have hr:(List.ofFn (f v.1))[v.2.val]?=some (f v.1 v.2):=by simp [v.2.isLt]
  rw [hr] at h
  rw [List.getElem_ofFn]
  exact Option.some.inj h

def rawPairs {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g) (x:Fin R):List (Bool×List Bool):=
  (siteOrder b N).map fun p=>(decide (p∈G.sites x),List.ofFn fun c:Fin C=>decide ((x,gridValue g p.1,p.2)∈E c))

omit [∀ i,Fintype (Z i)] in
theorem rawPairs_select {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g) (x:Fin R):
    (rawPairs E G x).map Prod.fst=(selectedBlocks G x).flatten := by
  simp [rawPairs,siteOrder,selectedBlocks,List.map_ofFn,List.flatMap_def,Function.comp_def]

omit [∀ i,Fintype (Z i)] in
theorem rawPairs_marks {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g) (x:Fin R):
    GridMaskMarks.masked (rawPairs E G x)=(markBlocks E G x).flatten := by
  unfold GridMaskMarks.masked rawPairs siteOrder markBlocks
  rw [List.flatMap_map,List.flatMap_assoc,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p hp
  rw [←product_flatten (fun (y:Fin N) (c:Fin C)=>decide ((p,y)∈G.sites x ∧ (x,gridValue g p,y)∈E c))]
  rw [List.flatMap_def,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext y
  simp [List.map_ofFn,Function.comp_def]
end SharpSparseBases.Algorithm.Binary.GridProjectionMeaning
