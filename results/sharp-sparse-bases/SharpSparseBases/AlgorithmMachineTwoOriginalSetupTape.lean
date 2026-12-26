module
public import SharpSparseBases.AlgorithmMachineTwoOriginalSetup
public import SharpSparseBases.AlgorithmMachineTwoOriginalFrontTape
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace TwoOriginalData
namespace Phase
deriving instance Fintype for TwoOriginalData.Phase
end Phase
end TwoOriginalData
namespace TwoOriginalSetup
namespace Phase
deriving instance Fintype for TwoOriginalSetup.Phase
end Phase
instance :Inhabited Phase:=⟨.done⟩
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker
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
def tapeClock (L T:ℕ):ℕ:=T*(1+6*(2*(L+6*T)+3))
theorem ordinary_run (x y:Cfg) (n L T:ℕ) (h:Ticks (TM2.step machine) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run machine h (packedTape_related _ _ hL) _ 6 hL calls
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold tapeClock
  exact Nat.mul_le_mul hn (by omega)
def inputP (p:ℕ):ℕ:=TwoOriginalFront.inputP p+p
def clockP (p:ℕ):ℕ:=price p p p (DirectRequestLoop.tableSize p)
theorem price_mono {N C x L p:ℕ} (hN:N≤p) (hC:C≤p) (hx:x≤p) (hL:L≤DirectRequestLoop.tableSize p):
    price N C x L≤clockP p:=by
  unfold clockP price TwoOriginalData.price TwoDirectSeed.price TwoResidualPrepare.price TwoResidualMatrix.rowPrice
  have h:=TwoOriginalFront.price_mono hN hC hL
  change TwoOriginalFront.price N C L≤TwoOriginalFront.price p p (DirectRequestLoop.tableSize p) at h
  gcongr
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
theorem input_bound (tab:List Bool) (N C x p:ℕ) (hN:N≤p) (hC:C≤p) (hx:x≤p) (hL:tab.length≤DirectRequestLoop.tableSize p):
    Bounded (input tab N C x).stk (inputP p):=by
  have h:=TwoOriginalFront.input_bound tab N C p hN hC hL
  intro k
  cases k with
  | data k=>cases k with
    | front j=>exact (h j).trans (Nat.le_add_right _ _)
    | res j=>simp [input,owners,TwoOriginalData.input,TwoOriginalData.owners]
    | work=>simp [input,owners,TwoOriginalData.input,TwoOriginalData.owners]
  | seed k=>cases k <;> simp [input,owners,TwoDirectSeed.initial,inputP] <;> omega
open SharpSparseBases.Algorithm TwoSampleRowSource
theorem encoded_source_one_tape {N C:ℕ} (T:TwoTable N C N) (x:Fin N) (p:ℕ) (hN:N≤p) (hC:C≤p):
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    let M:=DenseRowRead.markedDense (available T) (marks T)
    let req:=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder PivotAttemptCycle.twoOrder) (PivotAttemptCycle.directIncidence T))
    let M':=DenseRowRead.markedDense (available (relabelTwo T Finset.univ)) (marks (relabelTwo T Finset.univ))
    let I:=DenseRowRead.dense (available T)
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock (inputP p) (clockP p),
      TrCfg (output tab N C x.val M req M' I) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputP p) (input tab N C x.val)) z:=by
  intro tab M req M' I
  obtain ⟨n,hn,h⟩:=encoded_source T x
  have hL:=DirectRequestLoop.table_bound T p hN hC hN
  exact ordinary_run _ _ n _ _ h (hn.trans (price_mono hN hC (x.isLt.le.trans hN) hL))
    (input_bound tab N C x.val p hN hC (x.isLt.le.trans hN) hL)
end TwoOriginalSetup
end
end SharpSparseBases.Algorithm.Binary
