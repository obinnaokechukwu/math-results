module
public import SharpSparseBases.AlgorithmMachineTwoResidualMatrixLoop
public import SharpSparseBases.AlgorithmMachineTwoDenseRankSource
public import SharpSparseBases.AlgorithmTwoDirectOuter

/-! Source equality for physical residual compression. Original targets
are retained in increasing rank order, exactly orderEmbOfFin, not an
arbitrary relabel or an unchanged-length empty request representation. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoResidualMatrix
open TwoSampleRowSource
open TwoResidualRow (keep rowUnion)
open TwoSingletonMaskRank (oneHot)
open SharpSparseBases.Algorithm
theorem keep_map {A:Type} (xs:List A) (p:A→Bool) (f:A→List Bool):
    keep (xs.map p) (xs.map f)=(xs.filter p).map f:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    cases h:p x <;> simp [keep,h] at ih ⊢ <;> simp [ih]
theorem finRange_selected {m:ℕ} (S:Finset (Fin m)):
    (List.finRange m).filter (fun a=>decide (a∈S))=S.sort:=by
  let L:=(List.finRange m).filter (fun a=>decide (a∈S))
  have hS:L.toFinset=S:=by
    ext a
    simp [L]
  have hn:L.Nodup:=(List.nodup_finRange m).filter _
  have hp:List.Pairwise (·≤·) L:=by
    apply List.Pairwise.filter
    exact (List.sortedLT_finRange m).sortedLE.pairwise
  have h: L.toFinset.sort = L := (List.toFinset_sort (·≤·) hn).mpr hp
  rw [hS] at h
  exact h.symm
theorem keep_relabel {m:ℕ} (S:Finset (Fin m)) (f:Fin m→List Bool):
    keep (Bitmap.mask S) (List.ofFn f)=List.ofFn (fun a:Fin S.card=>f (S.orderEmbOfFin rfl a)):=by
  rw [Bitmap.mask,List.ofFn_eq_map,List.ofFn_eq_map,keep_map,finRange_selected,List.ofFn_eq_map]
  rw [←Finset.listMap_orderEmbOfFin_finRange S rfl,List.map_map]
  rfl
variable {N m:ℕ}
def blocks (T:TwoTable N m N):List (List (List Bool)):=
  List.ofFn fun x:Fin N=>List.ofFn fun a:Fin m=>oneHot (T.F x a emptyMiddle).val N
theorem blocks_source (T:TwoTable N m N):
    (blocks T).flatMap List.flatten=DenseRowRead.markedDense (available T) (marks T):=by
  rw [←TwoDenseRankTable.dense_exact]
  simp [blocks,TwoDenseRankTable.dense,TwoDenseRankTable.ranks,TwoDenseRankRow.denseRow,List.map_ofFn,List.flatMap_def,Function.comp_def]
theorem compactM_source (T:TwoTable N m N) (S:Finset (Fin m)):
    compactM (Bitmap.mask S) (blocks T)=
       DenseRowRead.markedDense (available (relabelTwo T S)) (marks (relabelTwo T S)):=by
  rw [←blocks_source]
  unfold compactM blocks
  simp only [List.flatMap_def,List.map_ofFn,Function.comp_def]
  congr 1
  congr 1
  funext x
  rw [keep_relabel]
  rfl
theorem rowUnion_singletons (xs:List (Fin N)) (U:Finset (Fin N)):
    rowUnion (xs.map fun y=>oneHot y.val N) (Bitmap.mask U)=Bitmap.mask (xs.toFinset∪U):=by
  induction xs generalizing U with
  | nil=>simp [rowUnion]
  | cons y xs ih=>
    have h:oneHot y.val N=Bitmap.mask ({y}:Finset (Fin N)):=by
      exact (TwoDenseRankTable.singleton_bits y).symm
    unfold rowUnion
    simp only [List.map_cons,List.foldl_cons,h]
    have he:List.zipWith (·||·) (Bitmap.mask {y}) (Bitmap.mask U)=Bitmap.mask (({y}:Finset (Fin N))∪U):=
      Bitmap.mask_union _ _
    rw [he]
    change rowUnion _ _=_
    rw [ih]
    congr 1
    ext z
    simp [or_comm]
theorem zero_mask (N:ℕ):List.replicate N false=Bitmap.mask (∅:Finset (Fin N)):=by
  apply List.ext_getElem
  · simp [Bitmap.mask]
  · intro i hi hj;simp [Bitmap.mask]
theorem compactI_source (T:TwoTable N m N) (S:Finset (Fin m)):
    compactI N (Bitmap.mask S) (blocks T)=DenseRowRead.dense (available (relabelTwo T S)):=by
  unfold compactI blocks DenseRowRead.dense
  rw [List.flatMap_def,List.map_ofFn]
  congr 1
  congr 1
  funext x
  simp only [Function.comp_def]
  rw [keep_relabel,zero_mask]
  let ys:=List.ofFn (fun a:Fin S.card=>(relabelTwo T S).F x a emptyMiddle)
  have e: List.ofFn (fun a:Fin S.card=>oneHot (T.F x (S.orderEmbOfFin rfl a) emptyMiddle).val N)=
      ys.map (fun y=>oneHot y.val N):=by
    rw [List.map_ofFn];rfl
  rw [e,rowUnion_singletons]
  simp only [Finset.union_empty]
  have h:ys.toFinset=available (relabelTwo T S) x:=TwoSampleRowSource.selected_mask _
  rw [h]
  rfl
theorem encoded_source (T:TwoTable N m N) (S:Finset (Fin m)):
    ∃ n≤N*rowPrice N m+2,
      ConditionalTM2.Ticks (Turing.TM2.step machine) n
        (cfg (some .head) (List.replicate N false) (Bitmap.mask S) []
          (DenseRowRead.markedDense (available T) (marks T)) (List.replicate N false) [] [] [])
        (cfg none [] (Bitmap.mask S) [] [] (List.replicate N false) []
          (DenseRowRead.markedDense (available (relabelTwo T S)) (marks (relabelTwo T S))).reverse
          (DenseRowRead.dense (available (relabelTwo T S))).reverse):=by
  have hm:∀ bs∈blocks T,(Bitmap.mask S).length=bs.length:=by
    intro bs h
    obtain ⟨x,rfl⟩:=List.mem_ofFn.mp h
    simp [Bitmap.mask]
  have hb:∀ bs∈blocks T,∀ b∈bs,b.length=N:=by
    intro bs hs b hb
    obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hs
    obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hb
    have h: (T.F x a emptyMiddle).val<N:=(T.F x a emptyMiddle).isLt
    simp [oneHot];omega
  obtain ⟨n,hn,h⟩:=all_rows (blocks T) (Bitmap.mask S) N [] [] [] hm hb
  rw [blocks_source,compactM_source,compactI_source] at h
  simp only [List.append_nil] at h
  have e:(blocks T).length=N:=by simp [blocks]
  rw [e,Bitmap.mask_length] at hn
  rw [e] at h
  exact ⟨n,hn,h⟩
end SharpSparseBases.Algorithm.Binary.TwoResidualMatrix
