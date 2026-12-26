module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixStep
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixStep
open DescriptorAllCandidates DescriptorCandidateCycle DescriptorCanonicalRanks DescriptorRanks DescriptorDataBound
def selectorP (X:ℕ):ℕ:=X*RawArgmax.candidatePriceBound X X X X+3+2*contextP X+X+2*X+13
theorem candidate_dims_all {R C N B:ℕ} (X g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken B N)) (hlen:pre.length<B) (hN:0<N)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (_hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let ds:=List.replicate (RawArgmax.termCount R C N B) 1
    ∀ c∈candidates g k I marks hR hP hK pre hlen N le_rfl,c.DimBounds ds X X N:=by
  intro ds c hc
  unfold candidates at hc;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hc
  let x:=xAt pre hlen i
  obtain ⟨hcount,hJobs⟩:=DescriptorFamilies.candidate_dims hN g k I marks pre x hlen X hX hR hP hK
  refine ⟨?_,?_,?_⟩
  · simpa [candidate,RawArgmax.sourceCandidate,RawScoreLoop.sourceJobs] using hcount
  · exact by simp [candidate,RawArgmax.sourceCandidate,PrefixSelect.rankToken]
  · exact hJobs
theorem selector_bound {R C N B:ℕ} (X g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken B N)) (hlen:pre.length<B) (hN:0<N)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X) (i:Fin N):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let ds:=List.replicate (RawArgmax.termCount R C N B) 1
    let cs:=candidates g k I marks hR hP hK pre hlen N le_rfl
    PrefixSelect.price V ds N cs (PrefixSelect.ranks pre) i.val≤selectorP X:=by
  intro V ds cs
  have hd:=candidate_dims_all X g k I marks pre hlen hN hR hP hK hNX hX
  have hv:V≤X:=by unfold V;unfold RawArgmax.integerScalar at hX;omega
  have hp:=RawArgmax.uniform_price V X X N ds cs hd
  have hl:cs.length=N:=by simp [cs,candidates]
  rw [hl] at hp
  have hPrice:RawArgmax.candidatePriceBound V X X N≤RawArgmax.candidatePriceBound X X X X:=by
    unfold RawArgmax.candidatePriceBound;omega
  have hm:=Nat.mul_le_mul hNX hPrice
  have hpre:=prefix_bound (R:=R) (C:=C) X g k pre hlen hNX hX
  have hi:=i.isLt
  unfold PrefixSelect.price selectorP
  omega
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixStep
