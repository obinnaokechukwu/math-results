module
public import SharpSparseBases.AlgorithmMachineDescriptorFamilyNumeric
public import SharpSparseBases.AlgorithmMachineWeightedWidthMajorant
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFamilies
open DescriptorCanonicalRanks DescriptorIndexedJobs RawScoreLoop DescriptorDataBound
theorem candidate_dims {R C N B:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (pre:List (ColumnToken B N)) (x:ColumnToken B N)
    (hpre:pre.length<B) (X:ℕ) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q) (hK:∀q,0<DescriptorRanks.pairedRad R C q):
    let ts:=DescriptorActualTerms.terms g k I marks hR hP hK
    let full:=pre++[x]
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let ds:=List.replicate (RawArgmax.termCount R C N B) 1
    ts.length≤X ∧ ∀ j∈sourceJobs (k+2) (N+4) 0 (9*(N+1)) V full ((columnSupports B N).drop full.length) ts,
      j.DimBounds ds X ∧ j.Valid ds:=by
  intro ts full V ds
  let ss:=(columnSupports B N).drop full.length
  have hs:∀ s∈ss,s.length≤N:=by
    intro s hs
    have h':s∈columnSupports B N:=List.mem_of_mem_drop hs
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp h'
    subst s;simp
  have hl:pre.length+1+ss.length≤B:=by
    simp [ss,full,columnSupports];omega
  have hperm: (WeightedIntegerScore.terms B g k I marks).Perm ts:=(DescriptorActualTerms.terms_perm hN g k I marks hR hP hK).symm
  have hd:=DescriptorOrder.perm_candidate_dims hN g k I marks ts hperm pre ss x hs hl
  change (RawArgmax.sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts PrefixSelect.rankToken x).DimBounds ds (RawArgmax.termCount R C N B) (RawArgmax.integerScalar R C N B g k) N at hd
  have hcount:ts.length=RawArgmax.termCount R C N B:=hperm.length_eq.symm.trans (integer_terms_length hN g k I marks)
  refine ⟨?_,?_⟩
  · rw [hcount];exact (show RawArgmax.termCount R C N B≤RawArgmax.integerScalar R C N B g k by unfold RawArgmax.integerScalar;omega).trans hX
  · intro j hj
    have hh:=hd.2.2 j hj
    exact ⟨WeightedWidthMajorant.dim_mono j ds hh.1 hX,hh.2⟩
theorem context_dims (R C N B g k X:ℕ) (hR:R≤X) (hC:C≤X) (hN:N≤X)
    (hX:RawArgmax.integerScalar R C N B g k≤X):
    Dims R C N B k (PrefixSelect.integerCandidateWidth R C N B g k) X:=by
  have hW:B*(N+4)+1≤PrefixSelect.integerCandidateWidth R C N B g k:=by
    unfold PrefixSelect.integerCandidateWidth clearedWidth;omega
  unfold RawArgmax.integerScalar at hX
  exact ⟨hR,hC,hN,by omega,by omega,by omega,hW⟩
end SharpSparseBases.Algorithm.Binary.DescriptorFamilies
