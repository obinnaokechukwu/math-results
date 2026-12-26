module
public import SharpSparseBases.AlgorithmMachineRowCoverRow
public import SharpSparseBases.AlgorithmMachineDenseRowSource
public import SharpSparseBases.AlgorithmWeightedOutcome

/-! The actual dense row-cover queries implement source rowCover of
the selected sample, not a prepared target answer oracle. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RowCoverIntersect
open WeightedGreedy
open Turing
open ConditionalTM2 (Ticks)

theorem mask_inter {N:ℕ} (A B:Finset (Fin N)):
    List.zipWith (·&&·) (Bitmap.mask A) (Bitmap.mask B)=Bitmap.mask (A∩B):=by
  apply List.ext_getElem
  · simp [Bitmap.mask]
  · intro i hi hj
    simp [Bitmap.mask,Finset.mem_inter]
theorem mask_any {N:ℕ} (A:Finset (Fin N)):
    (Bitmap.mask A).any id=true ↔ A.Nonempty := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v,hv,htrue⟩
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hv
    exact ⟨j,by simpa using htrue⟩
  · rintro ⟨j,hj⟩
    exact ⟨true,List.mem_ofFn.mpr ⟨j,by simp [hj]⟩,rfl⟩
theorem hit_mask {N:ℕ} (S I M:Finset (Fin N)):
    hit (Bitmap.mask S) (Bitmap.mask I) (Bitmap.mask M)=true ↔ ((S∩I)∩M).Nonempty := by
  unfold hit
  rw [mask_inter,mask_inter,mask_any]
theorem source_hit {N b C:ℕ} (I:Finset (Fin N)) (marks:Fin N→Finset (Fin C))
    (Y:WeightedMarked.Sample N b) (c:Fin C):
    hit (Bitmap.mask (Finset.univ.image Y)) (DenseRowRead.rowBits I)
      (DenseRowRead.rowBits (markColumns I marks c))=decide (c∈rowCover I marks Y) := by
  change hit (Bitmap.mask (Finset.univ.image Y)) (Bitmap.mask I)
    (Bitmap.mask (markColumns I marks c))=_
  apply Bool.eq_iff_iff.mpr
  rw [hit_mask,decide_eq_true_eq]
  constructor
  · rintro ⟨y,hy⟩
    have h:=Finset.mem_inter.mp hy
    have h' := Finset.mem_inter.mp h.1
    obtain ⟨j,hj,hjy⟩:=Finset.mem_image.mp h'.1
    have hc: c∈marks y:=(Finset.mem_filter.mp h.2).2
    apply Finset.mem_biUnion.mpr
    exact ⟨j,by simp [hjy,h'.2],by simpa [hjy] using hc⟩
  · intro hc
    obtain ⟨j,hj,hc⟩:=Finset.mem_biUnion.mp hc
    have hI:Y j∈I:=(Finset.mem_filter.mp hj).2
    exact ⟨Y j,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨j,by simp,rfl⟩,hI⟩,
      Finset.mem_filter.mpr ⟨hI,hc⟩⟩⟩

end SharpSparseBases.Algorithm.Binary.RowCoverIntersect

namespace SharpSparseBases.Algorithm.Binary.RowCoverSite
open Turing
open ConditionalTM2 (Ticks)
open WeightedGreedy
theorem encoded_source {R C N b:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (Y:WeightedMarked.Sample N b) (x:Fin R) (c:Fin C):
    let q:=(finProdFinEquiv : Fin R × Fin C ≃ Fin (R*C)) (x,c)
    Ticks (TM2.step machine) (readPrice x.val N+readPrice q.val N+4*N+5)
      (input x.val q.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (Bitmap.mask (Finset.univ.image Y)))
      (output x.val q.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (Bitmap.mask (Finset.univ.image Y))
        (decide (c∈rowCover (I x) (marks x) Y))) := by
  intro q
  obtain ⟨a,b,ha,hI⟩:=DenseRowRead.dense_split I x
  obtain ⟨d,e,hd,hM⟩:=DenseRowRead.dense_split (DenseRowRead.marked I marks) q
  have hrow:DenseRowRead.marked I marks q=markColumns (I x) (marks x) c:=by simp [DenseRowRead.marked,q]
  have h:=encoded x.val q.val N a (DenseRowRead.rowBits (I x)) b d
    (DenseRowRead.rowBits (markColumns (I x) (marks x) c)) e (Bitmap.mask (Finset.univ.image Y))
    ha hd (DenseRowRead.row_length _) (DenseRowRead.row_length _) (Bitmap.mask_length _)
  rw [hrow] at hM
  rw [←hI,←hM,RowCoverIntersect.source_hit] at h
  exact h
end SharpSparseBases.Algorithm.Binary.RowCoverSite
