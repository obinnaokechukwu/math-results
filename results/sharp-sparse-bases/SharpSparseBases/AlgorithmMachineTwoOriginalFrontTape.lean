module
public import SharpSparseBases.AlgorithmMachineTwoOriginalFront
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace TwoRankDenseTable
namespace Phase
deriving instance Fintype for TwoRankDenseTable.Phase
end Phase
end TwoRankDenseTable
namespace TwoOriginalFront
namespace Phase
deriving instance Fintype for TwoOriginalFront.Phase
end Phase
instance :Inhabited Phase:=⟨.done⟩
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+4*(2*(L+4*T)+3))
theorem ordinary_run (x y:Cfg) (n L T:ℕ) (h:Ticks (TM2.step machine) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run machine h (packedTape_related _ _ hL) _ 4 hL calls
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold tapeClock
  exact Nat.mul_le_mul hn (by omega)
def inputP (p:ℕ):ℕ:=DirectRequestLoop.tableSize p+2*p
def clockP (p:ℕ):ℕ:=price p p (DirectRequestLoop.tableSize p)
theorem price_mono {N C L p:ℕ} (hN:N≤p) (hC:C≤p) (hL:L≤DirectRequestLoop.tableSize p):
    price N C L≤clockP p:=by
  unfold clockP price TwoRankDenseTable.price
  have h:=DirectRequestLoop.clock_mono hN hC hN hL
  gcongr
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
theorem input_bound (tab:List Bool) (N C p:ℕ) (hN:N≤p) (hC:C≤p) (hL:tab.length≤DirectRequestLoop.tableSize p):
    Bounded (input tab N C).stk (inputP p):=by
  intro j
  cases j with
  | dense k=>cases k with
    | packet k=>cases k <;> simp [input,cfg,owners,TwoRankDenseTable.owners,CompactRecord.owners,inputP] <;> omega
    | row k=>cases k <;> simp [input,cfg,owners,TwoRankDenseTable.owners,TwoRankDenseRow.owners,inputP] <;> omega
    | dense=>simp [input,cfg,owners,TwoRankDenseTable.owners,inputP]
  | req k=>simp [input,cfg,owners,inputP]
  | r=>simp [input,cfg,owners,inputP];omega
  | work=>simp [input,cfg,owners,inputP]
open SharpSparseBases.Algorithm TwoSampleRowSource
theorem encoded_source_compact_one_tape {N C:ℕ} (T:TwoTable N C N) (p:ℕ) (hN:N≤p) (hC:C≤p):
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    let M:=DenseRowRead.markedDense (available T) (TwoSampleRowSource.marks T)
    let req:=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder PivotAttemptCycle.twoOrder) (PivotAttemptCycle.directIncidence T))
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock (inputP p) (clockP p),
      TrCfg (output tab N C M req) z ∧ Ticks (TM1.step (tr machine)) t (packedTape (inputP p) (input tab N C)) z:=by
  intro tab M req
  obtain ⟨n,hn,h⟩:=encoded_source T
  have hL:=DirectRequestLoop.table_bound T p hN hC hN
  exact ordinary_run _ _ n _ _ h (hn.trans (price_mono hN hC hL)) (input_bound tab N C p hN hC hL)
end TwoOriginalFront
end
end SharpSparseBases.Algorithm.Binary
