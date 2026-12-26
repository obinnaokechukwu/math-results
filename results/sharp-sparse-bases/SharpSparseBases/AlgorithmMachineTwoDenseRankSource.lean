module
public import SharpSparseBases.AlgorithmMachineTwoDenseRankTable
public import SharpSparseBases.AlgorithmMachineTwoSampleRowSource
public import SharpSparseBases.AlgorithmMachineTwoTableSource

/-! Exact source fidelity of the actual dense singleton mark table
reader. For a solved H2 table each row/target mark fiber is a singleton
at the true output rank. The physical row-major mask parser therefore
produces precisely the original source table's compact rank records. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDenseRankTable
open WeightedGreedy TwoSampleRowSource
open TwoSingletonMaskRank (oneHot)
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
variable {N R r:ℕ}
def ranks (T:TwoTable R r N):List (List ℕ):=
  List.ofFn fun x=>List.ofFn fun c=>(T.F x c emptyMiddle).val
theorem mark_singleton (T:TwoTable R r N) (x:Fin R) (c:Fin r):
    markColumns (available T x) (marks T x) c={T.F x c emptyMiddle}:=by
  ext y
  simp only [markColumns,available,marks,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨_,h⟩;exact h.symm
  · intro h;exact ⟨⟨c,h.symm⟩,h.symm⟩
theorem singleton_bits (y:Fin N):DenseRowRead.rowBits ({y}:Finset (Fin N))=oneHot y.val N:=by
  change (List.ofFn fun c:Fin N=>decide (c∈({y}:Finset (Fin N))))=
    List.replicate y.val false++true::List.replicate (N-y.val-1) false
  apply List.ext_getElem
  · simp;omega
  · intro i hi hj
    have hy:y.val<N:=y.isLt
    rw [List.getElem_ofFn]
    by_cases h:i<y.val
    · rw [List.getElem_append_left (by simpa using h)]
      simp [Fin.ext_iff,show i≠y.val by omega]
    · rw [List.getElem_append_right (by simpa using h)]
      by_cases e:i=y.val
      · subst i;simp
      · simp [List.getElem_cons,show i-y.val≠0 by omega,Fin.ext_iff,e]

theorem row_dense_exact (T:TwoTable R r N) (x:Fin R):
    TwoDenseRankRow.denseRow N (List.ofFn fun c=>(T.F x c emptyMiddle).val)=
      (List.ofFn fun c=>DenseRowRead.rowBits (markColumns (available T x) (marks T x) c)).flatten:=by
  unfold TwoDenseRankRow.denseRow
  rw [List.flatMap_def,List.map_ofFn]
  congr 1
  congr 1
  funext c
  rw [mark_singleton,singleton_bits]
  rfl

theorem dense_exact (T:TwoTable R r N):
    dense N (ranks T)=DenseRowRead.markedDense (available T) (marks T):=by
  rw [←GreedyRows.source_flatM]
  unfold dense ranks GreedyRows.flatM GreedyRows.sourceBlocks
  rw [List.flatMap_def,List.map_ofFn,List.map_ofFn,List.flatten_flatten,List.map_ofFn]
  congr 1
  congr 1
  funext x
  exact row_dense_exact T x

theorem ranks_valid (T:TwoTable R r N):∀ row∈ranks T,row.length=r ∧ ∀ j∈row,j<N:=by
  intro row h
  obtain ⟨x,rfl⟩:=List.mem_ofFn.mp h
  refine ⟨by simp,?_⟩
  intro j hj
  obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hj
  exact (T.F x c emptyMiddle).isLt
theorem source_rows (T:TwoTable R r N):(ranks T).map PrefixRankAppend.wire=TwoTableRead.sourceRows T:=by
  unfold ranks TwoTableRead.sourceRows
  simp only [List.map_ofFn]
  congr 1
  funext x
  unfold TwoColumnSource.ranks
  rw [List.map_ofFn]
  rfl
theorem encoded_source (T:TwoTable R r N):
    Ticks (TM2.step machine) (price N r (ranks T))
      (cfg .next (DenseRowRead.markedDense (available T) (marks T)) [] [] (tok N) (tok R) (tok r) [] [] [])
      ⟨none,none,owners [] [] [] (tok N) [] (tok r) [] [] (TwoTableRead.tableWire (TwoTableRead.sourceRows T))⟩:=by
  have h:=encoded N r (ranks T) (ranks_valid T)
  have hlen:(ranks T).length=R:=by simp [ranks]
  simpa only [input,output,dense_exact,source_rows,hlen,tok] using h
end SharpSparseBases.Algorithm.Binary.TwoDenseRankTable
