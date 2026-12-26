module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefreshAssemble
public import SharpSparseBases.AlgorithmMachineTwoDirectScratchSeed
public import SharpSparseBases.AlgorithmMachineDirectRankScratchBase
public import SharpSparseBases.AlgorithmMachineTwoDirectRankSeedView
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
open TwoDirectRoundHost TwoSampleRowSource TwoDirectFeedback
open SharpSparseBases.Algorithm
open TwoDirectScratchSeed (slots ready seed_values seed_keep)
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 500000
variable {N r:ℕ}
theorem rank_indep_from_seeds (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ)
    (j:TwoDirectRankFront.Bank) (h:(TwoResidualCandidates.route (TwoDirectRankFront.residualRankSlot j)).isSome=false):
    (TwoDirectRankFront.initial (relabelTwo T S)).stk j=(TwoDirectRankFront.initial (relabelTwo T ∅)).stk j:=by
  have hn:=TwoDirectRankFront.route_nonvar h
  by_cases hf:j∈TwoDirectRankFront.fixedList
  · obtain ⟨i,he⟩:=TwoDirectRankFront.fixed_host_slot j hf
    rw [←rank_at_host T S x w j h,←rank_at_host T ∅ x w j h,show hostSlot (rankSlot j)=slots i from he,seed_general,seed_general]
  · rw [TwoDirectRankFront.rank_nonzero_class _ j hn hf,TwoDirectRankFront.rank_nonzero_class _ j hn hf]
theorem raw_before_independent (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ)
    (j:TwoResidualCandidates.B) (h:(TwoResidualCandidates.route j).isSome=false):
    TwoResidualCandidates.before T S x w j=TwoResidualCandidates.before T ∅ x w j:=
  before_independent T S x w (fun j h=>rank_indep_from_seeds T S x w j h) j h
theorem template_independent (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r))
    (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid:Bool) (j:Bank) (hj:keep j=false):
    (TwoDirectRoundHost.input side T S x w cur old valid).stk j=template T x w j:=
  template_independent_from side T S x w cur old valid (raw_before_independent T S x w) j hj
theorem refresh_exact (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r))
    (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid:Bool) (best:TwoTrial N r N):
    StaticFrameRefresh.refreshed keep (TwoDirectRoundHost.output side T S x w cur old valid best).stk (template T x w)=
      (TwoDirectRoundHost.input (!side) T (S\best.marks) x w (unionGridBox cur best.box) (nextBest T S x cur old valid) true).stk:=
  refresh_exact_from side T S x w cur old valid best (raw_before_independent T (S\best.marks) x w)
theorem scratch_blank (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ)
    (j:Bank) (hk:keep j=false) (hq:j≠.inl queueKey) (ho:∀ i,j≠slots i):
    (TwoDirectRoundHost.input false T S x w emptyGridBox emptyGridBox false).stk j=[]:=
  scratch_blank_from T S x w (fun j h ho=>TwoDirectRankFront.rank_blank _ j h ho) j hk hq ho
theorem initial_template_eq (T:TwoTable N r N) (x:Fin N) (w:ℕ):
    StaticFrameRefresh.source keep (TwoDirectRoundHost.input false T Finset.univ x w emptyGridBox emptyGridBox false).stk=
      StaticFrameRefresh.source keep (template T x w):=by
  funext i
  exact template_independent false T Finset.univ x w emptyGridBox emptyGridBox false
    (StaticFrameRefresh.slots keep i) ((FiniteDrain.scratchSlots_exact keep _).mp ⟨i,rfl⟩)
theorem initial_seed_value (T:TwoTable N r N) (x:Fin N) (w:ℕ) (i:Fin 11):
    (TwoDirectRoundHost.input false T Finset.univ x w emptyGridBox emptyGridBox false).stk (slots i)=
      ready (List.replicate x.val false) (List.replicate w false) (TwoDirectScratchSeed.route i):=
  (template_independent false T Finset.univ x w emptyGridBox emptyGridBox false (slots i) (seed_keep i)).trans (seed_values T x w i)
end SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
