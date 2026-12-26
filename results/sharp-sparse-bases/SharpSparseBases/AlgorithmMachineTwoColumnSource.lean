module
public import SharpSparseBases.AlgorithmMachineTwoColumnRows
public import SharpSparseBases.AlgorithmMachineTwoRowMasks
public import SharpSparseBases.AlgorithmMachinePrefixHistogram
public import SharpSparseBases.AlgorithmMachinePrefixMaskSource
public import SharpSparseBases.AlgorithmMachineTwoFactorRowsBounds
public import SharpSparseBases.AlgorithmTwoListBridge

/-! Source correspondence for the physical count and mask owners used to
construct literal h=2 factorial row descriptors. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoColumnSource
open Turing
open ConditionalTM2 (Ticks)
variable {N p r : ℕ}

def ranks (f : Fin p→Fin N):List ℕ := (List.ofFn f).map Fin.val
theorem ranks_mem (f : Fin p→Fin N) : ∀ j∈ranks f,j<N := by
  intro j hj;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hj;exact a.isLt
theorem ranks_length (f : Fin p→Fin N):(ranks f).length=p:=by simp [ranks]
theorem ranks_get (f : Fin p→Fin N) (i:Fin p):(ranks f)[i.val]'(by simp [ranks])=(f i).val:=by
  simp [ranks]
theorem histogram_eq (pre : Fin p→Fin N) :
    PrefixHistogram.histogram N (ranks pre)=List.ofFn (occurrenceCount pre) := by
  apply List.ext_getElem
  · simp [PrefixHistogram.histogram,PrefixHistogram.counts_length]
  · intro i hi hj
    have hiN:i<N:=by simpa using hj
    have h:=PrefixHistogram.histogram_value N (ranks pre) i hiN
    rw [List.getElem?_eq_getElem hi] at h
    injection h with h
    rw [h]
    simp only [List.getElem_ofFn]
    unfold ranks occurrenceCount
    rw [List.map_ofFn,List.count_ofFn]
    congr 1


theorem zero_mask (N:ℕ):List.replicate N false=Bitmap.mask (∅:Finset (Fin N)) := by
  apply List.ext_getElem
  · simp [Bitmap.mask]
  · intro i hi hj;simp [Bitmap.mask]
theorem any_mask (f:Fin r→Fin N):TwoRowMasks.anyMask (ranks f) N=Bitmap.mask (List.ofFn f).toFinset := by
  unfold ranks TwoRowMasks.anyMask
  rw [zero_mask,PrefixMask.writeRanks_mask,Finset.empty_union]
theorem target_mask (a:Fin N):TwoRowMasks.targetMask a.val N=Bitmap.mask ({a}:Finset (Fin N)) := by
  unfold TwoRowMasks.targetMask
  rw [zero_mask,PrefixMask.mask_set];simp

def firstColumns (f : Fin N→ℕ) (v : Fin r→Fin N) (a : Fin r):List TwoColumnRows.Column :=
  List.ofFn fun j=>⟨f j,decide (j=v a),(List.ofFn v).contains j,false,false⟩
def pairColumns (f : Fin N→ℕ) (x y : Fin r→Fin N) (a : Fin r):List TwoColumnRows.Column :=
  List.ofFn fun j=>⟨f j,decide (j=x a),(List.ofFn x).contains j,decide (j=y a),(List.ofFn y).contains j⟩
theorem source_kind (v : Fin r→Fin N) (a : Fin r) (j:Fin N):
    TwoKindRead.kind (decide (j=v a)) ((List.ofFn v).contains j)=columnKindOfRow v a j := by
  unfold TwoKindRead.kind columnKindOfRow
  split <;> simp_all

theorem first_specs (f:Fin N→ℕ) (v:Fin r→Fin N) (a:Fin r):
    (firstColumns f v a).map (TwoColumnRows.Column.spec false)=
      TwoFactorRowsBounds.firstInputs f (columnKindOfRow v a) := by
  rw [firstColumns,TwoFactorRowsBounds.firstInputs,List.map_ofFn]
  congr 1
  funext j
  simp [TwoColumnRows.Column.spec,TwoColumnRows.Column.kind,TwoKindRead.kind,columnKindOfRow]
theorem pair_specs (f:Fin N→ℕ) (x y:Fin r→Fin N) (a:Fin r):
    (pairColumns f x y a).map (TwoColumnRows.Column.spec true)=
      TwoFactorRowsBounds.pairInputs f (columnKindOfRow x a) (columnKindOfRow y a) := by
  rw [pairColumns,TwoFactorRowsBounds.pairInputs,List.map_ofFn]
  congr 1
  funext j
  simp [TwoColumnRows.Column.spec,TwoColumnRows.Column.kind,TwoKindRead.kind,columnKindOfRow]

theorem first_counts (f:Fin N→ℕ) (v:Fin r→Fin N) (a:Fin r):
    TwoColumnRows.countWire (firstColumns f v a)=HistogramBump.wire (List.ofFn f) := by
  simp [TwoColumnRows.countWire,firstColumns,List.map_ofFn,Function.comp_def]
theorem pair_counts (f:Fin N→ℕ) (x y:Fin r→Fin N) (a:Fin r):
    TwoColumnRows.countWire (pairColumns f x y a)=HistogramBump.wire (List.ofFn f) := by
  simp [TwoColumnRows.countWire,pairColumns,List.map_ofFn,Function.comp_def]
theorem first_masks (f:Fin N→ℕ) (v:Fin r→Fin N) (a:Fin r):
    TwoColumnRows.masks false (firstColumns f v a) []=
      TwoKindRead.owners (TwoRowMasks.targetMask (v a).val N) (TwoRowMasks.anyMask (ranks v) N) [] [] []:= by
  rw [target_mask,any_mask]
  simp [TwoColumnRows.masks,firstColumns,List.map_ofFn,Function.comp_def,Bitmap.mask]
theorem pair_masks (f:Fin N→ℕ) (x y:Fin r→Fin N) (a:Fin r):
    TwoColumnRows.masks true (pairColumns f x y a) []=
      TwoKindRead.owners (TwoRowMasks.targetMask (x a).val N) (TwoRowMasks.anyMask (ranks x) N)
      (TwoRowMasks.targetMask (y a).val N) (TwoRowMasks.anyMask (ranks y) N) []:= by
  rw [target_mask,any_mask,target_mask,any_mask]
  simp [TwoColumnRows.masks,pairColumns,List.map_ofFn,Function.comp_def,Bitmap.mask]
end SharpSparseBases.Algorithm.Binary.TwoColumnSource
