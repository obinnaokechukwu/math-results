module
public import SharpSparseBases.AlgorithmMachineDescriptorAllCandidates
public import SharpSparseBases.AlgorithmMachinePrefixSelect
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorAllCandidates
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
open DescriptorCanonicalRanks DescriptorRanks DescriptorCandidateCycle
open SharpSparseBases.Algorithm
def tokens {B N:ℕ} (pre:List (ColumnToken B N)) (hlen:pre.length<B):List (ColumnToken B N):=
  List.ofFn (xAt pre hlen)
theorem candidates_tokens {R C N B:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (pre:List (ColumnToken B N)) (hlen:pre.length<B):
    candidates g k I marks hR hP hK pre hlen N le_rfl=(tokens pre hlen).map (candidate g k I marks hR hP hK pre):=by
  simp [candidates,tokens,List.map_ofFn]
  rfl
theorem actual_prefix_select {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (g k:ℕ) (pre:List (ColumnToken B N)) (hlen:pre.length<B) (hN:0<N)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (_hNX:N≤X) (_hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let ds:=List.replicate (RawArgmax.termCount R C N B) 1
    let cs:=candidates g k I marks hR hP hK pre hlen N le_rfl
    let ss:=(columnSupports B N).drop (pre.length+1)
    let score:=fun x=>evalScore (signedTerms B g k I marks) (pre++[x]) ss
    ∃ i:Fin N, argmax score (tokens pre hlen)=some (xAt pre hlen i) ∧
      ∃ n≤PrefixSelect.price V ds N cs (PrefixSelect.ranks pre) i.val,
        Ticks (TM2.step PrefixSelect.machine) n (PrefixSelect.input V ds cs (PrefixSelect.ranks pre))
          (PrefixSelect.output (RawArgmax.scan ds false none cs).1 V ds (PrefixSelect.ranks pre++[i.val])):=by
  intro V ds cs ss score
  let ts:=DescriptorActualTerms.terms g k I marks hR hP hK
  let xs:=tokens (N:=N) pre hlen
  have hxs:xs≠[]:=by intro h;have e:=congrArg List.length h;simp [xs,tokens] at e;omega
  obtain ⟨x,hx⟩:=argmax_some score hxs
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp (argmax_mem_max score hx).1
  subst x
  have hperm: (WeightedIntegerScore.terms B g k I marks).Perm ts:=(DescriptorActualTerms.terms_perm hN g k I marks hR hP hK).symm
  have hs:∀ s∈ss,s.length≤N:=by
    intro s h;have h':s∈columnSupports B N:=List.mem_of_mem_drop h
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h';simp
  have hne:AllNonempty ss:=by
    intro s h;exact columnSupports_nonempty B N hN s (List.mem_of_mem_drop h)
  have hl:pre.length+1+ss.length≤B:=by simp [ss,columnSupports];omega
  have hcs:cs=xs.map (candidate g k I marks hR hP hK pre):=candidates_tokens g k I marks hR hP hK pre hlen
  have he:∀ x:ColumnToken B N,candidate g k I marks hR hP hK pre x=
    RawArgmax.sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts PrefixSelect.rankToken x:=by
      intro x;simp [candidate,ss,ts,V]
  have hc:∀ c∈cs,c.valid V ds ∧ c.guard V ds ∧ c.token.length≤N:=by
    intro c hc;rw [hcs] at hc;obtain ⟨x,_,rfl⟩:=List.mem_map.mp hc
    rw [he];have h:=DescriptorOrder.perm_candidate_valid hN g k I marks ts hperm pre ss x hs hl
    exact ⟨h.1,h.2,by simp [RawArgmax.sourceCandidate,PrefixSelect.rankToken]⟩
  have hb:(RawArgmax.scan ds false none cs).2=some (candidate g k I marks hR hP hK pre (xAt pre hlen i)):=by
    rw [hcs,show xs.map (candidate g k I marks hR hP hK pre)=xs.map (RawArgmax.sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts PrefixSelect.rankToken) by congr;funext x;exact he x]
    have h:=DescriptorOrder.perm_candidate_argmax hN g k I marks ts hperm pre ss xs hne
    change (RawArgmax.scan ds false none _).2=(argmax score xs).map _ at h
    rw [hx] at h
    rw [he];exact h
  refine ⟨i,hx,?_⟩
  exact PrefixSelect.encoded V ds N cs (PrefixSelect.ranks pre) _ i.val hc hb rfl
end SharpSparseBases.Algorithm.Binary.DescriptorAllCandidates
