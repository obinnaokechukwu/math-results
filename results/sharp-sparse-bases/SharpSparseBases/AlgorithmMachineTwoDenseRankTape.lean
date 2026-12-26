module
public import SharpSparseBases.AlgorithmMachineTwoDenseRankPreserve
public import SharpSparseBases.AlgorithmMachineTwoAllTape
public import SharpSparseBases.AlgorithmMachineTwoFrameBounds

/-! Actual preserving singleton mark-to-source-table conversion on
finite ordinary single tape, with explicit polynomial bound in the
three literal source dimensions. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDenseRankPreserve
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoSampleRowSource
set_option synthInstance.maxSize 10000
set_option maxRecDepth 10000
set_option linter.unusedTactic false
set_option synthInstance.maxHeartbeats 0
instance : Inhabited Phase:=⟨.done⟩
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
variable {N R r:ℕ}
theorem dense_length (T:TwoTable R r N):
    (DenseRowRead.markedDense (available T) (marks T)).length=R*r*N:=by
  simp [DenseRowRead.markedDense,DenseRowRead.dense,List.length_flatten,List.map_ofFn,Function.comp_def,DenseRowRead.row_length,List.ofFn_const,List.sum_replicate]

def rowBound (N r:ℕ):ℕ:=1+(2*r+3)+(r*(3*N+7)+3)+(r*(N+2)+3)+(2*(r*(N+2)+1)+4)
def rankTableBound (N R r:ℕ):ℕ:=R*(2*(r*(N+2)+1)+3)+1
def clockBound (N R r:ℕ):ℕ:=2*(R*r*N)+3+R*rowBound N r+rankTableBound N R r+6+1
def frameBound (N R r:ℕ):ℕ:=N+R+r+R*r*N+1
theorem row_bound (T:TwoTable R r N) (row:List ℕ) (h:row∈TwoDenseRankTable.ranks T):
    TwoDenseRankTable.rowPrice N r row≤rowBound N r:=by
  obtain ⟨x,rfl⟩:=List.mem_ofFn.mp h
  have hP:=TwoFrameBounds.rank_len (fun a:Fin r=>T.F x a emptyMiddle)
  unfold TwoColumnSource.ranks at hP
  rw [List.map_ofFn] at hP
  change (PrefixRankAppend.wire (List.ofFn fun c:Fin r=>(T.F x c emptyMiddle).val)).length≤r*(N+2)+1 at hP
  unfold TwoDenseRankTable.rowPrice rowBound
  omega

theorem conversion_clock (T:TwoTable R r N):
    2*(DenseRowRead.markedDense (available T) (marks T)).length+3+
    TwoDenseRankTable.price N r (TwoDenseRankTable.ranks T)+1≤clockBound N R r:=by
  let rows:=TwoDenseRankTable.ranks T
  have hs:=List.sum_le_sum (l:=rows) (f:=TwoDenseRankTable.rowPrice N r) (g:=fun _=>rowBound N r) (row_bound T)
  have hconst:rows.map (fun _=>rowBound N r)=List.replicate R (rowBound N r):=by
    apply List.ext_getElem
    · simp [rows,TwoDenseRankTable.ranks]
    · intro i hi hj;simp
  rw [hconst,List.sum_replicate,nsmul_eq_mul] at hs
  change (rows.map (TwoDenseRankTable.rowPrice N r)).sum≤R*rowBound N r at hs
  have ht:=TwoFrameBounds.table_len T
  have hl:(TwoDenseRankTable.reversedTable rows).length≤rankTableBound N R r:=by
    unfold TwoDenseRankTable.reversedTable rankTableBound
    rw [List.length_reverse]
    change (((TwoDenseRankTable.ranks T).map PrefixRankAppend.wire).flatMap TwoTableRead.rowRecord).length≤_
    rw [TwoDenseRankTable.source_rows]
    unfold TwoTableRead.tableWire at ht
    simp only [List.length_append,List.length_singleton] at ht
    omega
  rw [dense_length]
  unfold TwoDenseRankTable.price clockBound
  change _+3+((rows.map (TwoDenseRankTable.rowPrice N r)).sum+2+(1+(TwoDenseRankTable.reversedTable rows).length+2)+1)+1≤_
  omega

theorem initial_bound (T:TwoTable R r N):
    Bounded (input T).stk (frameBound N R r):=by
  intro j
  cases j with
  | marks=>change (DenseRowRead.markedDense (available T) (marks T)).length≤_;rw [dense_length];unfold frameBound;omega
  | work=>simp [input,owners]
  | child j=>
    cases j with
    | row j=>cases j with
      | rank j=>cases j <;> simp [input,owners,parked,TwoDenseRankTable.owners,TwoDenseRankRow.owners,TwoSingletonMaskRank.owners]
      | _=>simp [input,owners,parked,TwoDenseRankTable.owners,TwoDenseRankRow.owners,TwoDenseRankTable.tok,frameBound] <;> omega
    | record j=>cases j <;> simp [input,owners,parked,TwoDenseRankTable.owners,KeyRecordEmit.owners]
    | _=>simp [input,owners,parked,TwoDenseRankTable.owners,TwoDenseRankTable.tok,frameBound] <;> omega

theorem actual_source_one_tape (T:TwoTable R r N):
    ∃ u,∃ z:TapeCfg Alphabet Phase Reg,∃ n≤TwoAllCandidates.tapeClock (clockBound N R r) (frameBound N R r),
      TrCfg ⟨none,none,u⟩ z ∧ Ticks (TM1.step (tr machine)) n (packedTape (frameBound N R r) (input T)) z ∧
      u .marks=DenseRowRead.markedDense (available T) (marks T) ∧ u (.child .table)=TwoTableRead.tableWire (TwoTableRead.sourceRows T):=by
  obtain ⟨u,h,hm,ht⟩:=encoded_source T
  have hB:=initial_bound T
  obtain ⟨z,n,hn,htr,hRun⟩:=translate_run machine h (packedTape_related _ _ hB) _ 3 hB stack_calls
  refine ⟨u,z,n,hn.trans ?_,htr,hRun,hm,ht⟩
  have hC:=conversion_clock T
  unfold TwoAllCandidates.tapeClock
  exact Nat.mul_le_mul hC (by nlinarith)
end SharpSparseBases.Algorithm.Binary.TwoDenseRankPreserve
