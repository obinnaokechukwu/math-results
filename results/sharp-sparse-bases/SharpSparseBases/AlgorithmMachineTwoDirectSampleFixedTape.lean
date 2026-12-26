module
public import SharpSparseBases.AlgorithmMachineTwoDirectSampleFixed
public import SharpSparseBases.AlgorithmMachineTwoResidualPrepareTape

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
namespace TwoFixedRow
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
end TwoFixedRow
namespace TwoFixedRowTrials
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
end TwoFixedRowTrials
namespace TwoFixedRowHost
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
end TwoFixedRowHost
namespace TwoDirectSampleFixed
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoSampleRowSource
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
local instance aEq2:DecidableEq A:=TwoDirectSampleFixed.aEq
local instance bEq2:DecidableEq B:=TwoDirectSampleFixed.bEq
local instance bankEq2:DecidableEq Bank:=inferInstance
local instance aFinite:Fintype A:=inferInstance
local instance bFinite:Fintype B:=inferInstance
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
variable {N r:ℕ}
def inputMax (X:ℕ):ℕ:=TwoDirectRankFront.inputMax X+X+3
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem input_bound (X:ℕ) (T:TwoTable N r N) (x:Fin N) (hNX:N≤X) (hrX:r≤X):
    Bounded (input T x).stk (inputMax X):=by
  have h:=TwoDirectRankFront.input_bound X T hNX hNX hrX
  intro j
  cases j with
  | inl j=>exact (h j).trans (by unfold inputMax;omega)
  | inr j=>
    have hx:=x.isLt
    cases j with
    | inl j=>
      cases j with
      | read j=>cases j with
        | packet j=>cases j <;> simp [input,cfg,owners,route,TwoFixedRowHost.input,TwoFixedRowHost.cfg,TwoFixedRowHost.owners,TwoFixedRowHost.route,TwoFixedRowHost.rowWords,TwoFixedRow.owners,TwoTableRead.owners,CompactRecord.owners,inputMax]
        | index=>simp [input,cfg,owners,route,TwoFixedRowHost.input,TwoFixedRowHost.cfg,TwoFixedRowHost.owners,TwoFixedRowHost.route,TwoFixedRowHost.rowWords,TwoFixedRow.owners,TwoTableRead.owners,inputMax]
      | set j=>cases j <;> simp [input,cfg,owners,route,TwoFixedRowHost.input,TwoFixedRowHost.cfg,TwoFixedRowHost.owners,TwoFixedRowHost.route,TwoFixedRowHost.rowWords,TwoFixedRow.owners,MaskRankSet.owners,inputMax]
      | _=>simp [input,cfg,owners,route,TwoFixedRowHost.input,TwoFixedRowHost.cfg,TwoFixedRowHost.owners,TwoFixedRowHost.route,TwoFixedRowHost.rowWords,TwoFixedRow.owners,inputMax] <;> omega
    | inr j=>cases j with
      | single j=>
        cases j with
        | emit j=>cases j <;> simp [input,cfg,owners,route,TwoFixedRowHost.input,TwoFixedRowHost.cfg,TwoFixedRowHost.owners,TwoFixedRowHost.trialWords,TwoFixedRowTrials.owners,TwoDirectSingleton.owners,TwoTrialEmit.owners,inputMax]
        | _=>simp [input,cfg,owners,route,TwoFixedRowHost.input,TwoFixedRowHost.cfg,TwoFixedRowHost.owners,TwoFixedRowHost.trialWords,TwoFixedRowTrials.owners,TwoDirectSingleton.owners,inputMax]
      | finish j=>cases j with
        | set j=>cases j <;> simp [input,cfg,owners,route,TwoFixedRowHost.input,TwoFixedRowHost.cfg,TwoFixedRowHost.owners,TwoFixedRowHost.trialWords,TwoFixedRowTrials.owners,PrefixMask.owners,MaskRankSet.owners,inputMax]
        | _=>simp [input,cfg,owners,route,TwoFixedRowHost.input,TwoFixedRowHost.cfg,TwoFixedRowHost.owners,TwoFixedRowHost.trialWords,TwoFixedRowTrials.owners,PrefixMask.owners,inputMax]
      | _=>simp [input,cfg,owners,route,TwoFixedRowHost.input,TwoFixedRowHost.cfg,TwoFixedRowHost.owners,TwoFixedRowHost.trialWords,TwoFixedRowTrials.owners,inputMax]
def clockMax (X:ℕ):ℕ:=TwoDirectRankFront.clockMax X+TwoFixedRow.price X (TwoDenseRankPreserve.rankTableBound X X X)+
    TwoFixedRowTrials.price X X X (X*(X+2)+1)+2
theorem clock_le (X:ℕ) (T:TwoTable N r N) (x:Fin N) (hNX:N≤X) (hrX:r≤X):
    TwoDirectRankFront.clock X N N r+TwoFixedRow.price N (TwoFixedRow.table T).length+
      TwoFixedRowTrials.price N N r (TwoFixedRow.ranks T x).length+1+1≤clockMax X:=by
  have h1:=TwoDirectRankFront.clock_le N N r X hNX hNX hrX
  have h2:=TwoFrameBounds.table_len T
  have h2':(TwoFixedRow.table T).length≤TwoDenseRankPreserve.rankTableBound X X X:=h2.trans (by unfold TwoDenseRankPreserve.rankTableBound;gcongr)
  have h3:(TwoFixedRow.ranks T x).length≤r*(N+2)+1:=by
    rw [TwoFixedRow.ranks_eq]
    exact TwoFrameBounds.rank_len _
  have h3':(TwoFixedRow.ranks T x).length≤X*(X+2)+1:=h3.trans (by gcongr)
  unfold clockMax TwoFixedRow.price TwoFixedRowTrials.price
  calc
    _ ≤ TwoDirectRankFront.clockMax X+(9*X+3*TwoDenseRankPreserve.rankTableBound X X X+19)+
        (2*(X*(X+2)+1)+3+2*X+3+(X*(4*X+6)+2)+1+(X*(7*X+5*(X+X)+23)+2)+1)+1+1 := by gcongr
    _ = _ := by omega
def ordinaryBound (X:ℕ):ℕ:=TwoAllCandidates.tapeClock (clockMax X) (inputMax X)
theorem actual_one_tape (X:ℕ) (T:TwoTable N r N) (x:Fin N) (hN:0<N) (hr:0<r) (hNX:N≤X) (hrX:r≤X):
    ∃ z:TapeCfg Alphabet Phase Register,∃ n≤ordinaryBound X,
      TrCfg (output T x) z ∧ Ticks (TM1.step (tr machine)) n (packedTape (inputMax X) (input T x)) z:=by
  obtain ⟨n,hn,h⟩:=actual X T x hN hr hNX hrX
  have hn':n≤clockMax X:=hn.trans (clock_le X T x hNX hrX)
  have hb:=input_bound X T x hNX hrX
  obtain ⟨z,m,hm,hz,ht⟩:=translate_run machine h (packedTape_related _ _ hb) _ 5 hb calls
  refine ⟨z,m,hm.trans ?_,hz,ht⟩
  unfold ordinaryBound TwoAllCandidates.tapeClock
  exact Nat.mul_le_mul hn' (by omega)
end TwoDirectSampleFixed
end
end SharpSparseBases.Algorithm.Binary
