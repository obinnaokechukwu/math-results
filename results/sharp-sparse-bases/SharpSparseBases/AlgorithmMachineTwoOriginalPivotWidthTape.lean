module
public import SharpSparseBases.AlgorithmMachineTwoOriginalPivotWidth

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoOriginalPivotWidth
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm TwoSampleRowSource
noncomputable section
deriving instance Fintype for Phase
instance :Inhabited Phase:=⟨.done⟩
def inputP (p:ℕ):ℕ:=TwoOriginalReady.inputP p
def clockP (p:ℕ):ℕ:=TwoOriginalReady.clockP p+TwoPivotWidthSource.clockMax p+1
theorem price_bound {N C x L p:ℕ} (hN:N≤p) (hC:C≤p) (hx:x≤p) (hL:L≤DirectRequestLoop.tableSize p):
    price N C x L≤clockP p:=by
  have h1:=TwoOriginalReady.price_bound hN hC hx hL
  have h2:=TwoPivotWidthSource.price_bound N C p hN hC
  unfold price clockP;omega
theorem input_bound (tab:List Bool) (N C x p:ℕ) (hN:N≤p) (hC:C≤p) (hx:x≤p) (hL:tab.length≤DirectRequestLoop.tableSize p):
    Bounded (input tab N C x).stk (inputP p):=by
  have h:=TwoOriginalReady.input_bound tab N C x p hN hC hx hL
  intro j;cases j with
  | ready k=>exact h k
  | width k=>by_cases h3:k=FiniteFanout.Bank.source 3 <;> by_cases h4:k=FiniteFanout.Bank.source 4 <;> simp [input,owners,h3,h4]
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
theorem encoded_source_one_tape {N C:ℕ} (T:TwoTable N C N) (x:Fin N) (p:ℕ) (hN:N≤p) (hC:C≤p):
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    let M:=DenseRowRead.markedDense (available T) (marks T)
    let req:=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder PivotAttemptCycle.twoOrder) (PivotAttemptCycle.directIncidence T))
    let M':=DenseRowRead.markedDense (available (relabelTwo T Finset.univ)) (marks (relabelTwo T Finset.univ))
    let I:=DenseRowRead.dense (available T)
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤TwoOriginalReady.tapeClock (inputP p) (clockP p),
      TrCfg (output tab N C x.val M req M' I) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputP p) (input tab N C x.val)) z:=by
  intro tab M req M' I
  obtain ⟨n,hn,h⟩:=encoded_source T x
  have hL:=DirectRequestLoop.table_bound T p hN hC hN
  have hmax:=hn.trans (price_bound hN hC (x.isLt.le.trans hN) hL)
  have hb:=input_bound tab N C x.val p hN hC (x.isLt.le.trans hN) hL
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run machine h (packedTape_related _ _ hb) _ 6 hb calls
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold TwoOriginalReady.tapeClock
  exact Nat.mul_le_mul hmax (by omega)
end
end SharpSparseBases.Algorithm.Binary.TwoOriginalPivotWidth
