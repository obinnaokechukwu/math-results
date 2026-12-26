module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefreshData
public import SharpSparseBases.AlgorithmMachineTwoDirectScratchSeedData
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefreshKept
-- Tail/local source imports added after exact seal.
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefreshLocal
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefreshTails
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
open TwoDirectRoundHost TwoSampleRowSource TwoDirectFeedback
open SharpSparseBases.Algorithm
open TwoDirectScratchSeed (slots seedX seedW seedSingle)
open Turing
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
variable {N r:ℕ}
def rankSlot (j:TwoDirectRankFront.Bank):TwoResidualCandidates.B:=.inl (.inl (.inl j))
def hostSlot (j:TwoResidualCandidates.B):TwoDirectRoundHost.Bank:=.inr (.inl (.inr j))
theorem before_independent (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ)
    (rankIndependent:∀ j:TwoDirectRankFront.Bank,(TwoResidualCandidates.route (rankSlot j)).isSome=false→
      (TwoDirectRankFront.initial (relabelTwo T S)).stk j=(TwoDirectRankFront.initial (relabelTwo T ∅)).stk j)
    (j:TwoResidualCandidates.B) (h:(TwoResidualCandidates.route j).isSome=false):
    TwoResidualCandidates.before T S x w j=TwoResidualCandidates.before T ∅ x w j:=by
  cases j with
  | inr j=>exact queue_tail _ _ x w j
  | inl j=>cases j with
    | inr j=>exact pivot_tail _ _ x w j
    | inl j=>cases j with
      | inr j=>exact fixed_tail _ _ x j
      | inl j=>exact rankIndependent j h
theorem template_independent_from (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r))
    (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid:Bool)
    (hRaw:∀ j:TwoResidualCandidates.B,(TwoResidualCandidates.route j).isSome=false→
      TwoResidualCandidates.before T S x w j=TwoResidualCandidates.before T ∅ x w j)
    (j:Bank) (hj:keep j=false):
    (TwoDirectRoundHost.input side T S x w cur old valid).stk j=template T x w j:=by
  cases j with
  | inl j=>
    have h:j=queueKey:=by simpa [keep] using hj
    subst j
    change feedbackWords side T S cur [false] queueKey=feedbackWords false T ∅ emptyGridBox [false] queueKey
    rw [TwoDirectRoundHost.queue_exact,TwoDirectRoundHost.queue_exact]
  | inr j=>cases j with
    | inl j=>cases j with
      | inl j=>
        rw [residual_scratch_empty side T S x w cur old valid j hj]
        exact (residual_scratch_empty false T ∅ x w emptyGridBox emptyGridBox false j hj).symm
      | inr j=>
        change (if (genRoute side (.inr j)).isSome then [] else genWords T S x w false (.inr j))=
          (if (genRoute false (.inr j)).isSome then [] else genWords T ∅ x w false (.inr j))
        rw [gen_alias_independent]
        split
        · rfl
        · change (if (TwoResidualCandidates.route j).isSome then [] else TwoResidualCandidates.before T S x w j)=
            (if (TwoResidualCandidates.route j).isSome then [] else TwoResidualCandidates.before T ∅ x w j)
          split
          · rfl
          · rename_i h;exact hRaw j (by simpa using h)
    | inr j=>
      rw [ledger_scratch_empty side T S x w cur old valid j hj]
      exact (ledger_scratch_empty false T ∅ x w emptyGridBox emptyGridBox false j hj).symm
theorem refresh_exact_from (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r))
    (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid:Bool) (best:TwoTrial N r N)
    (hRaw:∀ j:TwoResidualCandidates.B,(TwoResidualCandidates.route j).isSome=false→
      TwoResidualCandidates.before T (S\best.marks) x w j=TwoResidualCandidates.before T ∅ x w j):
    StaticFrameRefresh.refreshed keep (TwoDirectRoundHost.output side T S x w cur old valid best).stk (template T x w)=
      (TwoDirectRoundHost.input (!side) T (S\best.marks) x w (unionGridBox cur best.box) (nextBest T S x cur old valid) true).stk:=by
  funext j
  unfold StaticFrameRefresh.refreshed
  cases h:keep j
  · simp only [h,Bool.false_eq_true,ite_false]
    exact (template_independent_from (!side) T (S\best.marks) x w (unionGridBox cur best.box)
      (nextBest T S x cur old valid) true hRaw j h).symm
  · simp only [h,ite_true]
    exact kept_exact side T S x w cur old valid best j h
theorem before_blank_from (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ)
    (rankBlank:∀ j:TwoDirectRankFront.Bank,(TwoResidualCandidates.route (rankSlot j)).isSome=false→
      (∀ i,hostSlot (rankSlot j)≠slots i)→(TwoDirectRankFront.initial (relabelTwo T S)).stk j=[])
    (j:TwoResidualCandidates.B)
    (h:(TwoResidualCandidates.route j).isSome=false)
    (hq:j≠.inr (.rev .out)) (ho:∀i,hostSlot j≠slots i):
    TwoResidualCandidates.before T S x w j=[]:=by
  cases j with
  | inr j=>exact queue_tail_blank _ x w j (fun e=>hq (congrArg Sum.inr e))
  | inl j=>cases j with
    | inr j=>
      exact pivot_tail_blank _ x w j (fun e=>ho 1 (congrArg (fun k=>hostSlot (.inl (.inr k))) e))
    | inl j=>cases j with
      | inr j=>
        exact fixed_tail_blank _ x j
          (fun e=>ho 0 (congrArg (fun k=>hostSlot (.inl (.inl (.inr k)))) e))
          (fun e=>ho 10 (congrArg (fun k=>hostSlot (.inl (.inl (.inr k)))) e))
      | inl j=>exact rankBlank j h ho
theorem scratch_blank_from (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ)
    (rankBlank:∀ j:TwoDirectRankFront.Bank,(TwoResidualCandidates.route (rankSlot j)).isSome=false→
      (∀ i,hostSlot (rankSlot j)≠slots i)→(TwoDirectRankFront.initial (relabelTwo T S)).stk j=[])
    (j:Bank) (hk:keep j=false) (hq:j≠.inl queueKey) (ho:∀ i,j≠slots i):
    (TwoDirectRoundHost.input false T S x w emptyGridBox emptyGridBox false).stk j=[]:=by
  cases j with
  | inl j=>
    have hj:j=queueKey:=by simpa [keep] using hk
    exact (hq (congrArg Sum.inl hj)).elim
  | inr j=>cases j with
    | inl j=>cases j with
      | inl j=>exact residual_scratch_empty false T S x w emptyGridBox emptyGridBox false j hk
      | inr j=>
        change (if (genRoute false (.inr j)).isSome then [] else genWords T S x w false (.inr j))=[]
        split
        · rfl
        · rename_i hg
          change (if (TwoResidualCandidates.route j).isSome then [] else TwoResidualCandidates.before T S x w j)=[]
          split
          · rfl
          · rename_i h
            exact before_blank_from T S x w rankBlank j (by simpa using h)
              (by intro e;subst j;exact hg rfl) ho
    | inr j=>exact ledger_scratch_empty false T S x w emptyGridBox emptyGridBox false j hk

end SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
