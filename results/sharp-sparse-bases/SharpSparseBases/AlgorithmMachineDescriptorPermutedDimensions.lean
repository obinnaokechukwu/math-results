module
public import SharpSparseBases.AlgorithmMachineDescriptorPermutedScore
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorOrder
open RawScoreLoop RawArgmax
theorem perm_job_dims {R C N b:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (ts:List (CoefficientTerm (ColumnToken b N))) (hperm:(WeightedIntegerScore.terms b g k I marks).Perm ts)
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))) (hnum:pre.length+ss.length≤b):
    let V:=PrefixSelect.integerCandidateWidth R C N b g k
    let ds:=SelectedMultiplier.denominators ts
    let S:=integerScalar R C N b g k
    ∀ j∈sourceJobs (k+2) (N+4) 0 (9*(N+1)) V pre ss ts,j.DimBounds ds S :=by
  intro V ds S j hj
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hj
  subst j
  let t:=ts[i]
  have ht:t∈ts:=List.getElem_mem _
  have hshape:=integer_small hN g k I marks t (hperm.mem_iff.mpr ht)
  have hcount:ts.length=termCount R C N b:=(hperm.length_eq.symm.trans (integer_terms_length hN g k I marks))
  have hsum:t.caps.sum≤2*k+2:=by rcases hshape.1 with h|h <;> simp [h] <;> omega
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
  have hd:ds.length=termCount R C N b:=by simp only [ds,SelectedMultiplier.denominators,List.length_map,hcount]
  change (k+2)≤S ∧ FactorLoop.commonWidth (aggregate (sampleOf t.factors pre ss)) (N+4) 0≤S ∧
    V-FactorLoop.commonWidth (aggregate (sampleOf t.factors pre ss)) (N+4) 0≤S ∧
    9*(N+1)≤S ∧ t.caps.sum≤S ∧ t.caps.length≤S ∧ (degrees t.caps).length≤S ∧
    (aggregate (sampleOf t.factors pre ss)).length≤S ∧ ds.length≤S
  unfold S integerScalar
  repeat constructor <;> omega

theorem perm_candidate_dims {R C N b:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (ts:List (CoefficientTerm (ColumnToken b N))) (hperm:(WeightedIntegerScore.terms b g k I marks).Perm ts)
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))) (x:ColumnToken b N)
    (hs:∀ s∈ss,s.length≤N) (hnum:pre.length+1+ss.length≤b):
    let V:=PrefixSelect.integerCandidateWidth R C N b g k
    let ds:=List.replicate (termCount R C N b) 1
    let S:=integerScalar R C N b g k
    (sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts PrefixSelect.rankToken x).DimBounds
      ds (termCount R C N b) S N :=by
  intro V ds S
  have hcount:ts.length=termCount R C N b:=(hperm.length_eq.symm.trans (integer_terms_length hN g k I marks))
  have h₁:=perm_job_dims hN g k I marks ts hperm (pre++[x]) ss (by simpa using hnum)
  have h₂:=perm_candidate_valid hN g k I marks ts hperm pre ss x hs hnum
  have he:SelectedMultiplier.denominators ts=ds:=by
    rw [show SelectedMultiplier.denominators ts=ts.map (fun t=>t.multiplier.den) by rfl]
    rw [WeightedIntegerScore.denominator_words _ (fun t ht=>WeightedIntegerScore.terms_integral b g k I marks t (hperm.mem_iff.mpr ht)),hcount]
  dsimp only at h₁ h₂
  change ∀ j∈sourceJobs (k+2) (N+4) 0 (9*(N+1)) V (pre++[x]) ss ts,j.DimBounds (SelectedMultiplier.denominators ts) S at h₁
  rw [he] at h₁
  refine ⟨?_,?_,?_⟩
  · change (sourceJobs (k+2) (N+4) 0 (9*(N+1)) V (pre++[x]) ss ts).length≤_
    simp [sourceJobs,hcount]
  · exact by simp [sourceCandidate,PrefixSelect.rankToken]
  · intro j hj
    exact ⟨h₁ j hj,(h₂.1.1 j hj).1⟩
end SharpSparseBases.Algorithm.Binary.DescriptorOrder
