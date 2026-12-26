module
public import SharpSparseBases.AlgorithmMachineTwoAllClock
public import SharpSparseBases.AlgorithmMachineRawArgmaxMeaning

/-! Exact stable raw H2 candidate comparison and source coefficient
maximizer, not a separate comparison oracle. Candidate rank order is
the original source Fin N order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoArgmaxMeaning
open TwoTableLoopSource TwoScoreSource TwoCountJobs TwoCandidateCycle TwoAllCandidates
open RawArgmax
variable {N R r p:ℕ} {Z:Fin 0→Type}

theorem count_snoc (pre:Fin p→Fin N) (i:Fin N):
    occurrenceCount (Fin.snoc pre i)=bumpCount (occurrenceCount pre) i:=by
  funext j
  classical
  unfold occurrenceCount bumpCount
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
  split <;> simp_all [eq_comm,add_comm]

theorem candidates_eq_map (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    candidates T k B l pre hR hr N le_rfl=(List.ofFn (id:Fin N→Fin N)).map (fun i=>candidate T k B l pre i hR hr):=by
  simp [candidates,List.map_ofFn]

theorem valid_candidate (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N) (i:Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hf:∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B) (hk:k≤B+1):
    let V:=scaleWidth N B R r
    let c:=candidate T k B l pre i hR hr
    c.valid V [1] ∧ c.guard V [1] ∧ c.token.length≤N:=by
  intro V c
  let pre':Fin (p+1)→Fin N:=Fin.snoc pre i
  let U:=2*initialTwoKCount T k B
  let D:=initialTwoJCount T k B
  have hfit:=candidate_fit T k B l pre' hR hr hf
  have hv:=scaleWidth_le N B R r
  have hguard:=TwoWidthMajorant.candidate_guard T k B l pre' hR hr hf
  refine ⟨⟨?_,hfit.2.2.1,hfit.2.2.2⟩,hguard,?_⟩
  · intro j hj
    change j∈generatedJobs false true B V l k U T pre' hR hr++generatedJobs true false B V l k D T pre' hR hr at hj
    rw [List.mem_append] at hj
    rcases hj with hj|hj
    · refine ⟨generated_valid false true B V l k U T pre' hR hr hN hf hk hv hfit.1 j hj,?_⟩
      rw [generatedJobs,List.mem_reverse,List.mem_ofFn] at hj;obtain ⟨n,rfl⟩:=hj
      exact accWidth B V l k U true _ _ hv
    · refine ⟨generated_valid true false B V l k D T pre' hR hr hN hf hk hv hfit.2.1 j hj,?_⟩
      rw [generatedJobs,List.mem_reverse,List.mem_ofFn] at hj;obtain ⟨n,rfl⟩:=hj
      exact accWidth B V l k D false _ _ hv
  · change (List.replicate i.val false).length≤N;rw [List.length_replicate];exact i.isLt.le

theorem candidates_valid (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B) (hk:k≤B+1):
    let V:=scaleWidth N B R r
    ∀ c∈candidates T k B l pre hR hr N le_rfl,c.valid V [1] ∧ c.guard V [1] ∧ c.token.length≤N:=by
  intro V c hc
  unfold candidates at hc
  rw [List.mem_ofFn] at hc
  obtain ⟨i,rfl⟩:=hc
  exact valid_candidate T k B l pre i hR hr hN (hf i) hk

theorem order (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N) (i j:Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hJ:0 < initialTwoJCount T k B):
    (candidate T k B l pre i hR hr).score [1]≤(candidate T k B l pre j hR hr).score [1] ↔
      coeffCountScore (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k (bumpCount (occurrenceCount pre) i)≤
      coeffCountScore (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k (bumpCount (occurrenceCount pre) j):=by
  rw [←keep_iff]
  unfold keep
  rw [decide_eq_true_eq]
  change RawScoreLoop.sumPos [1] (candidateGenerated T k B l (Fin.snoc pre i) hR hr)+
    RawScoreLoop.sumNeg [1] (candidateGenerated T k B l (Fin.snoc pre j) hR hr)≤
    RawScoreLoop.sumPos [1] (candidateGenerated T k B l (Fin.snoc pre j) hR hr)+
    RawScoreLoop.sumNeg [1] (candidateGenerated T k B l (Fin.snoc pre i) hR hr) ↔ _
  have hi:=candidate_generated T k B l (Fin.snoc pre i) hR hr
  have hj:=candidate_generated T k B l (Fin.snoc pre j) hR hr
  rw [hi.1,hi.2,hj.1,hj.2,count_snoc,count_snoc]
  exact (candidate_comparison T k B l _ _ hN hJ).symm

theorem chosen_source (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hJ:0 < initialTwoJCount T k B):
    (scan [1] false none (candidates T k B l pre hR hr N le_rfl)).2=
      (chooseCountStep (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k (occurrenceCount pre)).map
        (fun i=>candidate T k B l pre i hR hr):=by
  rw [scan_argmax,candidates_eq_map]
  exact argmax_map_order _ _ _ (fun i j=>order T k B l pre i j hR hr hN hJ) _
end SharpSparseBases.Algorithm.Binary.TwoArgmaxMeaning
