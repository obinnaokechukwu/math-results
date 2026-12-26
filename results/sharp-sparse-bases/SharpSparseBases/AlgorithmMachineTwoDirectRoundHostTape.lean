module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundInputBounds

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
namespace TwoDirectQueue
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
end TwoDirectQueue
namespace TwoDirectSamplePivot
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
end TwoDirectSamplePivot
namespace TwoDirectAllQueue
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
end TwoDirectAllQueue
namespace TwoResidualCandidates
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
end TwoResidualCandidates
namespace TwoCompletionNow
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
end TwoCompletionNow
namespace TwoCompletionCompare
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
end TwoCompletionCompare
namespace TwoCompletionLedger
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
end TwoCompletionLedger
namespace TwoDirectRoundHost
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoSampleRowSource TwoDirectFeedback
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
local instance fEq6:DecidableEq F:=TwoDirectRoundHost.fEq
local instance cEq6:DecidableEq C:=TwoDirectRoundHost.cEq
local instance lEq6:DecidableEq L:=TwoDirectRoundHost.lEq
local instance bankEq6:DecidableEq Bank:=TwoDirectRoundHost.bankEq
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
def ordinaryBound (X w:ℕ):ℕ:=TwoAllCandidates.tapeClock (clockMax X w) (inputMax X w)
theorem actual_one_tape (X J w:ℕ) (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (cur old:TwoBox N N) (valid:Bool)
    (hw:AxisCompactWidth.pivotWidth 0 J X≤w) (hwpos:0<w) (hP:X<2^w)
    (hNX:N≤X) (hrX:r≤X) (hN:0<N) (hS:S.Nonempty):
    ∃ best,bestTrial S (ts T x S)=some best ∧
      ∃ z:TapeCfg Alphabet Phase Register,∃ n≤ordinaryBound X w,
       TrCfg (output side T S x w cur old valid best) z ∧
       Ticks (TM1.step (tr machine)) n (packedTape (inputMax X w) (input side T S x w cur old valid)) z:=by
  obtain ⟨best,hbest,n,hn,h⟩:=actual X J w side T S x cur old valid hw hwpos hP hNX hrX hN hS
  have hn':n≤clockMax X w:=hn.trans (clock_le X w T S x hNX hrX)
  have hb:=input_bound side X w T S x cur old valid hNX hrX
  obtain ⟨z,m,hm,hz,ht⟩:=translate_run machine h (packedTape_related _ _ hb) _ 5 hb calls
  refine ⟨best,hbest,z,m,hm.trans ?_,hz,ht⟩
  unfold ordinaryBound TwoAllCandidates.tapeClock
  exact Nat.mul_le_mul hn' (by omega)
end TwoDirectRoundHost
end
end SharpSparseBases.Algorithm.Binary
