module
public import SharpSparseBases.AlgorithmMachineDescriptorOrder
public import SharpSparseBases.AlgorithmMachineWeightedWidthMajorant
public import SharpSparseBases.AlgorithmMachineInitialCounts
import Mathlib.Tactic

/-! Reordered literal descriptor candidate validity, exact integer
weight normalization and stable first maximum. Every reordered
summand is retained; only physical summand traversal order changes. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorOrder
open RawArgmax RawScoreLoop

theorem length_exact {b N C R:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)):
    (terms b g k I marks).length=termCount R C N b:=by
  rw [←(terms_perm b g k I marks).length_eq]
  exact integer_terms_length hN g k I marks

theorem candidate_valid {b N C R:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N)))
    (x:ColumnToken b N) (hs:∀ s∈ss,s.length≤N) (hl:pre.length+1+ss.length≤b):
    let ts:=terms b g k I marks
    let V:=PrefixSelect.integerCandidateWidth R C N b g k
    let ds:=List.replicate (termCount R C N b) 1
    let c:=sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts PrefixSelect.rankToken x
    c.valid V ds ∧ c.guard V ds:=by
  intro ts V ds c
  let A:=integerWidth R C N b g k
  have hlen:ts.length=termCount R C N b:=length_exact hN g k I marks
  have he:SelectedMultiplier.denominators ts=ds:=by
    rw [show SelectedMultiplier.denominators ts=ts.map (fun t=>t.multiplier.den) by rfl]
    rw [denominators,hlen]
  have hmem:∀ t∈ts,t∈WeightedIntegerScore.terms b g k I marks:=fun t ht=>(terms_perm b g k I marks).mem_iff.mpr ht
  have hV:clearedWidth ts.length A (b*(N+4)+1)<V:=by
    rw [hlen];unfold V PrefixSelect.integerCandidateWidth A;omega
  obtain ⟨hv,hP,hM⟩:=literal_jobs_valid N b k A V ts (pre++[x]) ss hs (by simpa using hl)
    (fun t ht=>integer_small hN g k I marks t (hmem t ht))
    (fun t ht=>integer_exponents hN g k I marks t (hmem t ht))
    (fun t ht=>(integer_normalized_bounds hN g k I marks t (hmem t ht)).1)
    (fun t ht=>(integer_normalized_bounds hN g k I marks t (hmem t ht)).2) hV
  have hp:c.pos ds=(scoreParts (clearedTerms ts) (pre++[x]) ss).1:=by
    rw [←he];exact sourceJobs_pos _ _ _ _ _ _ _ _
  have hm:c.neg ds=(scoreParts (clearedTerms ts) (pre++[x]) ss).2:=by
    rw [←he];exact sourceJobs_neg _ _ _ _ _ _ _ _
  have hVe:V=clearedWidth ts.length A (b*(N+4)+1)+1:=by rw [hlen];rfl
  have ht:2^(clearedWidth ts.length A (b*(N+4)+1))<2^V:=Nat.pow_lt_pow_right (by decide) hV
  refine ⟨⟨?_,by rw [hp];exact hP.trans ht,by rw [hm];exact hM.trans ht⟩,?_⟩
  · rw [←he]
    exact hv
  · unfold Candidate.guard
    rw [hp,hm,hVe,pow_succ]
    constructor <;> omega

theorem candidate_argmax {b N C R:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N)))
    (xs:List (ColumnToken b N)) (hne:AllNonempty ss):
    let ts:=terms b g k I marks
    let V:=PrefixSelect.integerCandidateWidth R C N b g k
    let ds:=List.replicate (termCount R C N b) 1
    let c:=sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts PrefixSelect.rankToken
    (scan ds false none (xs.map c)).2=
      (argmax (fun x=>evalScore (signedTerms b g k I marks) (pre++[x]) ss) xs).map c:=by
  intro ts V ds c
  have hlen:ts.length=termCount R C N b:=length_exact hN g k I marks
  have he:SelectedMultiplier.denominators ts=ds:=by
    rw [show SelectedMultiplier.denominators ts=ts.map (fun t=>t.multiplier.den) by rfl]
    rw [denominators,hlen]
  rw [←he,scan_argmax]
  exact argmax_map_order _ _ c (fun x y=>
    (sourceCandidate_order _ _ _ _ _ _ _ _ _ x y hne).trans (score_order hN b g k I marks (pre++[x]) (pre++[y]) ss)) xs
end SharpSparseBases.Algorithm.Binary.DescriptorOrder
