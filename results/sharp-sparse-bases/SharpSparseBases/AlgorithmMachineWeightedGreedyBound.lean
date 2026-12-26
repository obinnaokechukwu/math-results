module
public import SharpSparseBases.AlgorithmMachineWeightedTrialMask
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGreedyRoute
open CountedStackCompiler
open SharpSparseBases.Algorithm
def sourceBound (R C N B t M:ℕ):ℕ:=R*N+R*C*N+R+C+N+t+M+B*(N+2)+1
def greedyBound (R C N B t M:ℕ):ℕ:=
  Fintype.card GreedyBox.Bank*(2*sourceBound R C N B t M+4)+2+GreedyBox.uniformPrice R C N t B M+1
theorem ranks_valid (word:List (ColumnToken B N)):∀ j∈PrefixSelect.ranks word,j<N:=by
  intro j hj
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp hj
  exact x.2.isLt
theorem source_bound (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (word:List (ColumnToken B N)) (hword:word.length=B) (t:ℕ) (m:List Bool):
    let pre:=PrefixSelect.ranks word
    ∀ q,(source R C N t (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (PrefixRankAppend.wire pre) m q).length≤
      sourceBound R C N B t m.length:=by
  intro pre q
  have hp:pre.length=B:=by simp [pre,PrefixSelect.ranks,hword]
  have hp':(PrefixRankAppend.wire pre).length≤B*(N+2)+1:=by
    simpa [hp] using PrefixSelect.prefixWire_bound pre N (fun j hj=>(ranks_valid word j hj).le)
  have hI:(DenseRowRead.dense I).length=R*N:=DescriptorDataBound.dense_length I
  have hM:(DenseRowRead.markedDense I marks).length=R*C*N:=DescriptorDataBound.marked_length I marks
  cases q <;> simp [source,hI,hM,sourceBound] <;> omega
theorem price_bound (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (word:List (ColumnToken B N)) (hword:word.length=B) (t:ℕ) (m:List Bool):
    let pre:=PrefixSelect.ranks word
    let w:=source R C N t (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (PrefixRankAppend.wire pre) m
    fanPrice w+GreedyBox.price R C N t pre m.length+1≤greedyBound R C N B t m.length:=by
  intro pre w
  have h:=DescriptorTupleEmit.fanout_bound routes ⟨0,by exact Fintype.card_pos_iff.mpr ⟨GreedyBox.Bank.out⟩⟩
      (inputs w) (sourceBound R C N B t m.length) (fun q=>source_bound I marks word hword t m _)
  have hp:=GreedyBox.price_bound R C N t pre m.length (ranks_valid word)
  have hLen:pre.length=B:=by simp [pre,PrefixSelect.ranks,hword]
  rw [hLen] at hp
  unfold greedyBound fanPrice
  change LocalRouteCopy.priceFrom routes _ (inputs w)≤Fintype.card GreedyBox.Bank*(2*sourceBound R C N B t m.length+4)+1 at h
  omega
end SharpSparseBases.Algorithm.Binary.WeightedGreedyRoute
