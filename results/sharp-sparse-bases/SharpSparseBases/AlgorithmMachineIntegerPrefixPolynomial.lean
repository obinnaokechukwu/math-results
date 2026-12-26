module
public import SharpSparseBases.AlgorithmMachineIntegerPrefix
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArgmax
def integerScalar (R C N b g k:ℕ):ℕ:=
  PrefixSelect.integerCandidateWidth R C N b g k+(k+2)+9*(N+1)+(2*k+2)+4+4*(k+1)^2+b+termCount R C N b
theorem integerJob_dims {R C N b:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))) (hnum:pre.length+ss.length≤b):
    let ts:=WeightedIntegerScore.terms b g k I marks
    let V:=PrefixSelect.integerCandidateWidth R C N b g k
    let ds:=SelectedMultiplier.denominators ts
    let S:=integerScalar R C N b g k
    ∀ j∈RawScoreLoop.sourceJobs (k+2) (N+4) 0 (9*(N+1)) V pre ss ts,j.DimBounds ds S := by
  intro ts V ds S j hj
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hj
  subst j
  let t:=ts[i]
  have ht:t∈ts:=List.getElem_mem _
  have hshape:=RawScoreLoop.integer_small hN g k I marks t ht
  have hcount:ts.length=termCount R C N b:=RawScoreLoop.integer_terms_length hN g k I marks
  have hsum:t.caps.sum≤2*k+2:=by
    rcases hshape.1 with h|h <;> simp [h] <;> omega
  have hlen:t.caps.length≤4:=by rcases hshape.1 with h|h <;> simp [h]
  have hD:(degrees t.caps).length≤4*(k+1)^2:=by
    rw [degrees_length]
    rcases hshape.1 with h|h <;> rw [h] <;> simp <;> nlinarith
  have hF:(aggregate (sampleOf t.factors pre ss)).length≤b:=by rw [sampled_aggregate_length];exact hnum
  have hw:FactorLoop.commonWidth (aggregate (sampleOf t.factors pre ss)) (N+4) 0≤V:=by
    unfold FactorLoop.commonWidth
    simp only [sampled_aggregate_length,Nat.add_zero]
    have h:=Nat.mul_le_mul_right (N+4) hnum
    unfold V PrefixSelect.integerCandidateWidth clearedWidth
    omega
  have hd:ds.length=termCount R C N b:=by
    simp only [ds,SelectedMultiplier.denominators,List.length_map,hcount]
  change (k+2)≤S ∧ FactorLoop.commonWidth (aggregate (sampleOf t.factors pre ss)) (N+4) 0≤S ∧
    V-FactorLoop.commonWidth (aggregate (sampleOf t.factors pre ss)) (N+4) 0≤S ∧
    9*(N+1)≤S ∧ t.caps.sum≤S ∧ t.caps.length≤S ∧ (degrees t.caps).length≤S ∧
    (aggregate (sampleOf t.factors pre ss)).length≤S ∧ ds.length≤S
  unfold S integerScalar
  repeat constructor <;> omega
theorem integerCandidate_dims {R C N b:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))) (x:ColumnToken b N)
    (hs:∀ s∈ss,s.length≤N) (hnum:pre.length+1+ss.length≤b):
    let ts:=WeightedIntegerScore.terms b g k I marks
    let V:=PrefixSelect.integerCandidateWidth R C N b g k
    let ds:=SelectedMultiplier.denominators ts
    let S:=integerScalar R C N b g k
    (sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts PrefixSelect.rankToken x).DimBounds
      ds (termCount R C N b) S N := by
  intro ts V ds S
  have hcount:ts.length=termCount R C N b:=RawScoreLoop.integer_terms_length hN g k I marks
  have h₁:=integerJob_dims hN g k I marks (pre++[x]) ss (by simpa using hnum)
  have h₂:=integer_candidate_valid hN g k I marks pre ss PrefixSelect.rankToken x hs hnum
  dsimp only at h₂
  have hv:clearedWidth ts.length (RawScoreLoop.integerWidth R C N b g k) (b*(N+4)+1)+1=V:=by
    rw [hcount];rfl
  rw [hv] at h₂
  refine ⟨?_,?_,?_⟩
  · change (RawScoreLoop.sourceJobs (k+2) (N+4) 0 (9*(N+1)) V (pre++[x]) ss ts).length≤_
    simp [RawScoreLoop.sourceJobs,hcount]
  · exact by simp [sourceCandidate,PrefixSelect.rankToken]
  · intro j hj
    exact ⟨h₁ j hj,(h₂.1.1 j hj).1⟩

end SharpSparseBases.Algorithm.Binary.RawArgmax

namespace SharpSparseBases.Algorithm.Binary.PrefixSelect
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
def integerClock (R C N b g k:ℕ):ℕ:=
  let V:=integerCandidateWidth R C N b g k
  let J:=RawArgmax.termCount R C N b
  let S:=RawArgmax.integerScalar R C N b g k
  clockLimit V J S N N J b

theorem integer_step_uniform_one_tape {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))) (xs:List (ColumnToken b N))
    (hs:∀ s∈ss,s.length≤N) (hl:pre.length+1+ss.length≤b)
    (hne:AllNonempty ss) (hx:xs≠[]) (hxs:xs.length≤N):
    let ts:=WeightedIntegerScore.terms b g k I marks
    let V:=integerCandidateWidth R C N b g k
    let ds:=List.replicate (RawArgmax.termCount R C N b) 1
    let c:=RawArgmax.sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts rankToken
    let cs:=xs.map c
    ∃ x,argmax (fun x=>evalScore (signedTerms b g k I marks) (pre++[x]) ss) xs=some x ∧
      ∃ z:TapeCfg Alphabet Phase Register,∃ t ≤ integerClock R C N b g k,
        TrCfg (output (RawArgmax.scan ds false none cs).1 V ds (ranks (pre++[x]))) z ∧
        Ticks (TM1.step (tr machine)) t (packedTape (inputLength V ds cs (ranks pre)) (input V ds cs (ranks pre))) z := by
  intro ts V ds c cs
  have hcount:ts.length=RawArgmax.termCount R C N b:=RawScoreLoop.integer_terms_length hN g k I marks
  have h:=integer_step_one_tape hN g k I marks pre ss xs hs hl hne hx
  dsimp only at h
  obtain ⟨x,hx,z,t,ht,hr,htrace⟩:=h
  refine ⟨x,hx,z,t,ht.trans ?_,hr,htrace⟩
  change clock V ds N cs (ranks pre) x.2.val≤_
  unfold integerClock
  dsimp only
  apply uniform_clock
  · intro a ha
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp ha
    have h:=RawArgmax.integerCandidate_dims hN g k I marks pre ss y hs hl
    dsimp only at h
    rw [RawScoreLoop.integer_denominators,hcount] at h
    exact h
  · simpa [cs] using hxs
  · simp [ds]
  · simp [ranks];omega
  · intro r hr
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hr
    exact Nat.le_of_lt y.2.isLt
  · exact Nat.le_of_lt x.2.isLt
end SharpSparseBases.Algorithm.Binary.PrefixSelect
