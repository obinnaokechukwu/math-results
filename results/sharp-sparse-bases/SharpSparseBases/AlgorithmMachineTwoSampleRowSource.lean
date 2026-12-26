module
public import SharpSparseBases.AlgorithmTwoDirectTrials
public import SharpSparseBases.AlgorithmMachineGreedyRowsSourceTape
public import SharpSparseBases.AlgorithmMachinePrefixMaskSource

/-! Direct two-factor row selection is a specialization of the
actual source bitmap row scanner. There are no supplied row cover
counts: the marked dense table is the literal solved table, and the
last-label selection is the image of the actual prefix. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoSampleRowSource
open WeightedGreedy
variable {N R r b:ℕ}
def available (T:TwoTable R r N) (x:Fin R):Finset (Fin N):=
  Finset.univ.image (fun c=>T.F x c emptyMiddle)
def marks (T:TwoTable R r N) (x:Fin R) (y:Fin N):Finset (Fin r):=
  Finset.univ.filter (fun c=>T.F x c emptyMiddle=y)
theorem row_cover (T:TwoTable R r N) (w:Fin b→Fin N) (x:Fin R):
    rowCover (available T x) (marks T x) w=twoRowCover T w x:=by
  classical
  ext a
  simp only [rowCover,twoRowCover,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,
    marks,List.contains_iff_mem,List.mem_ofFn]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,hi.symm⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_,hi.symm⟩
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,hi.symm⟩

theorem actual_scan (T:TwoTable R r N) (w:Fin b→Fin N) (t:ℕ):
    let U:=selectRows (twoRowCover T w) (t:ℚ)
    GreedyRows.scan (Bitmap.mask (Finset.univ.image w)) t (List.replicate r false)
      (GreedyRows.sourceBlocks (available T) (marks T))=
      (Bitmap.mask (coveredRows (twoRowCover T w) U),Bitmap.mask U):=by
  have he:(fun x=>rowCover (available T x) (marks T x) w)=twoRowCover T w:=funext (row_cover T w)
  simpa only [he] using GreedyRows.source_scan (available T) (marks T) w t

theorem selected_mask (w:Fin b→Fin N):
    (List.ofFn w).toFinset=Finset.univ.image w:=by
  ext y
  simp [List.mem_ofFn,Finset.mem_image]

end SharpSparseBases.Algorithm.Binary.TwoSampleRowSource
