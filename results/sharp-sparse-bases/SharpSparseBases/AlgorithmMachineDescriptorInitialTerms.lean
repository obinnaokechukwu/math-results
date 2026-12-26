module
public import SharpSparseBases.AlgorithmMachineDescriptorFamiliesCandidateSource
public import SharpSparseBases.AlgorithmMachineInitialCounts
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorInitialTerms
open DescriptorCanonicalRanks DescriptorActualTerms RawScoreLoop DescriptorIndexedJobs
def jterms {R C N B:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q):List (CoefficientTerm (ColumnToken B N)):=
  ((hits R hR).reverse.map (hit I k (g*k)))++((penalties R B N hP).reverse.map (penalty I marks k (g*k)))
def kterms {R C N B:ℕ} (k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hK:∀q,0<DescriptorRanks.pairedRad R C q):List (CoefficientTerm (ColumnToken B N)):=
  (pairs R C hK).reverse.map (paired I marks k (-1))
theorem canonical_hit_initial {R C N B:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (canonicalHits R).map (hit (b:=B) I k (g*k))=DescriptorOrder.jhits g k I marks:=by
  simp [canonicalHits,DescriptorOrder.jhits,List.map_ofFn]
  funext x; simp [hit]
theorem canonical_penalty_initial {R C N B:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (canonicalPenalties R B N).map (penalty I marks k (g*k))=DescriptorOrder.jpenalty g k I marks:=by
  simp only [canonicalPenalties,penalty,DescriptorOrder.jpenalty,penaltyTerms,scaleTerms,List.map_flatten,List.map_ofFn,Function.comp_def,pairTerm,scaleTerm,pairScoreTerm]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext x
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext a
  apply congrArg List.ofFn
  funext d
  by_cases h:i<j ∧ ¬Disjoint (marks x a) (marks x d) <;> simp [h]
theorem canonical_pair_initial {R C N B:ℕ} (k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (canonicalPairs R C).map (paired (b:=B) I marks k (-1))=Kterms k I marks:=by
  simp [canonicalPairs,paired,Kterms,List.map_flatten,List.map_ofFn,Function.comp_def,pairedScoreTerm]
theorem j_perm {R C N B:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q):
    (jterms g k I marks hR hP).Perm (Jterms (b:=B) g k I marks):=by
  have h₁:((hits R hR).reverse.map (hit (b:=B) I k (g*k))).Perm _:=(hit_perm R hR).map _
  have h₂:((penalties R B N hP).reverse.map (penalty I marks k (g*k))).Perm _:=(penalty_perm R B N hP).map _
  have h:=h₁.append h₂
  rw [canonical_hit_initial g k I marks,canonical_penalty_initial g k I marks] at h
  exact h.trans (DescriptorOrder.jterms_perm g k I marks).symm
theorem k_perm {R C N B:ℕ} (k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hK:∀q,0<DescriptorRanks.pairedRad R C q):
    (kterms (B:=B) k I marks hK).Perm (Kterms (b:=B) k I marks):=by
  have h:((pairs R C hK).reverse.map (paired (b:=B) I marks k (-1))).Perm _:=(paired_perm R C hK).map _
  rw [canonical_pair_initial k I marks] at h
  exact h
theorem numerator_perm {α:Type} (ts us:List (CoefficientTerm α)) (h:ts.Perm us)
    (hi:WeightedIntegerScore.integral us) (pre:List α) (ss:List (List α)) (hs:AllNonempty ss):
    numeratorSum (clearedTerms ts) pre ss=numeratorSum (clearedTerms us) pre ss:=by
  have ht:WeightedIntegerScore.integral ts:=fun t hmem=>hi t (h.mem_iff.mp hmem)
  have he:(numeratorSum (clearedTerms ts) pre ss:ℚ)=(numeratorSum (clearedTerms us) pre ss:ℚ):=by
    rw [WeightedIntegerScore.scoreNumerator_value _ _ _ ht hs,WeightedIntegerScore.scoreNumerator_value _ _ _ hi hs,DescriptorOrder.evalScore_perm h]
  exact_mod_cast he
theorem initial_perm_bounds {R C N B:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (side:Bool) (ts:List (CoefficientTerm (ColumnToken B N)))
    (hperm:ts.Perm (if side then Kterms k I marks else Jterms g k I marks)):
    let V:=initialWidth R C N B g k
    let ss:=columnSupports B N
    let jobs:=sourceJobs (k+2) (N+4) 0 (9*(N+1)) V [] ss ts
    (∀ j∈jobs,j.Valid (SelectedMultiplier.denominators ts) ∧ j.accWidth=V) ∧
      (scoreParts (clearedTerms ts) [] ss).1<2^V ∧ (scoreParts (clearedTerms ts) [] ss).2<2^V:=by
  intro V ss jobs
  let A:=integerWidth R C N B g k
  let U:=B*(N+4)+1
  have hshape:∀ t∈ts,t.SmallShape k:=by
    intro t ht;have h:=hperm.mem_iff.mp ht;cases side
    · exact Jterms_small g k I marks t h
    · exact Kterms_small k I marks t h
  have hexp:∀ t∈ts,t.ExponentShape:=by
    intro t ht;have h:=hperm.mem_iff.mp ht;cases side
    · exact Jterms_exponents g k I marks t h
    · exact Kterms_exponents k I marks t h
  have hm:∀ t∈ts,RationalFits A t.multiplier:=by
    intro t ht;have h:=hperm.mem_iff.mp ht;cases side
    · apply RationalFits_mono _ (Jterms_multiplier g k I marks t h)
      unfold A integerWidth signedTermWidth;omega
    · apply RationalFits_mono _ (Kterms_multiplier k I marks t h)
      unfold A integerWidth signedTermWidth;omega
  have hlen:ts.length≤RawArgmax.termCount R C N B:=by
    rw [hperm.length_eq];cases side <;> simp [RawArgmax.termCount,Jterms_length,Kterms_length]
  have hV:clearedWidth ts.length A U<V:=by
    have h:=Nat.mul_le_mul_right A hlen
    unfold A at h
    unfold V initialWidth clearedWidth A U
    omega
  obtain ⟨hj,hp,hn⟩:=literal_jobs_valid N B k A V ts [] ss
    (fun s hs=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hs;simp)
    (by simp [ss,columnSupports]) hshape hexp
    (fun t ht=>(RationalFits_normalized (hm t ht)).1)
    (fun t ht=>(RationalFits_normalized (hm t ht)).2) hV
  have h:=Nat.pow_lt_pow_right (by decide : 1<2) hV
  exact ⟨hj,hp.trans h,hn.trans h⟩

theorem initial_perm_dims {R C N B:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (side:Bool) (ts:List (CoefficientTerm (ColumnToken B N))) (hperm:ts.Perm (if side then Kterms k I marks else Jterms g k I marks))
    (X:ℕ) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=initialWidth R C N B g k
    let ds:=List.replicate ts.length 1
    let ss:=columnSupports B N
    ts.length≤X ∧ ∀ j∈sourceJobs (k+2) (N+4) 0 (9*(N+1)) V [] ss ts,j.DimBounds ds X ∧ j.Valid ds:=by
  intro V ds ss
  let S:=RawArgmax.integerScalar R C N B g k
  have hcount:ts.length≤RawArgmax.termCount R C N B:=by
    rw [hperm.length_eq];cases side <;> simp [RawArgmax.termCount,Jterms_length,Kterms_length]
  have hct:ts.length≤S:=by unfold S RawArgmax.integerScalar;omega
  have hi:WeightedIntegerScore.integral ts:=by
    intro t ht;have h:=hperm.mem_iff.mp ht;cases side
    · exact WeightedIntegerScore.integral_J g k I marks t h
    · exact WeightedIntegerScore.integral_K k I marks t h
  have he:SelectedMultiplier.denominators ts=ds:=WeightedIntegerScore.denominator_words ts hi
  have hv:∀ j∈sourceJobs (k+2) (N+4) 0 (9*(N+1)) V [] ss ts,j.Valid ds:=by
    have h:= (initial_perm_bounds g k I marks side ts hperm).1
    rw [he] at h;exact fun j hj=>(h j hj).1
  refine ⟨hct.trans hX,fun j hj=>⟨?_,hv j hj⟩⟩
  obtain ⟨i,hi'⟩:=List.mem_ofFn.mp hj
  subst j
  let t:=ts[i]
  have ht:t∈ts:=List.getElem_mem _
  have hshape:t.SmallShape k:=by
    have h:=hperm.mem_iff.mp ht;cases side
    · exact Jterms_small g k I marks t h
    · exact Kterms_small k I marks t h
  have hsum:t.caps.sum≤2*k+2:=by rcases hshape.1 with h|h <;> simp [h] <;> omega
  have hlen:t.caps.length≤4:=by rcases hshape.1 with h|h <;> simp [h]
  have hD:(degrees t.caps).length≤4*(k+1)^2:=by rw [degrees_length];rcases hshape.1 with h|h <;> rw [h] <;> simp <;> nlinarith
  have hF:(aggregate (sampleOf t.factors [] ss)).length≤B:=by rw [sampled_aggregate_length];simp [ss,columnSupports]
  have hw:FactorLoop.commonWidth (aggregate (sampleOf t.factors [] ss)) (N+4) 0≤V:=by
    unfold FactorLoop.commonWidth; simp [sampled_aggregate_length,ss,columnSupports,V,initialWidth,clearedWidth];omega
  have hd:ds.length≤RawArgmax.termCount R C N B:=by simp [ds,hcount]
  change k+2≤X ∧ FactorLoop.commonWidth (aggregate (sampleOf t.factors [] ss)) (N+4) 0≤X ∧
    V-FactorLoop.commonWidth (aggregate (sampleOf t.factors [] ss)) (N+4) 0≤X ∧ 9*(N+1)≤X ∧
    t.caps.sum≤X ∧ t.caps.length≤X ∧ (degrees t.caps).length≤X ∧ (aggregate (sampleOf t.factors [] ss)).length≤X ∧ ds.length≤X
  unfold RawArgmax.integerScalar at hX
  have hV:V=PrefixSelect.integerCandidateWidth R C N B g k:=rfl
  rw [←hV] at hX
  repeat constructor <;> omega

theorem initial_perm_magnitude {R C N B:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (side:Bool) (ts:List (CoefficientTerm (ColumnToken B N))) (hperm:ts.Perm (if side then Kterms k I marks else Jterms g k I marks)):
    let V:=initialWidth R C N B g k
    let ds:=List.replicate ts.length 1
    let ss:=columnSupports B N
    let jobs:=sourceJobs (k+2) (N+4) 0 (9*(N+1)) V [] ss ts
    let p:=(scoreParts (clearedTerms ts) [] ss).1
    let q:=(scoreParts (clearedTerms ts) [] ss).2
    let v:=if side then WeightedIntegerScore.Knum B k I marks else WeightedIntegerScore.Jnum B g k I marks
    ∃ n≤price ds jobs+5*V+7,
      ConditionalTM2.Ticks (Turing.TM2.step ScoreMagnitude.machine) n (ScoreMagnitude.input V ds jobs)
        (ScoreMagnitude.output V p q ds) ∧
      (ScoreMagnitude.output V p q ds).var=some (decide (0≤v)) ∧
      (ScoreMagnitude.output V p q ds).stk (.mag .out)=(bits V v.natAbs).reverse:=by
  intro V ds ss jobs p q v
  have hi:WeightedIntegerScore.integral (if side then Kterms (b:=B) k I marks else Jterms g k I marks):=by
    cases side
    · exact WeightedIntegerScore.integral_J g k I marks
    · exact WeightedIntegerScore.integral_K k I marks
  have ht:WeightedIntegerScore.integral ts:=fun t hmem=>hi t (hperm.mem_iff.mp hmem)
  have he:SelectedMultiplier.denominators ts=ds:=WeightedIntegerScore.denominator_words ts ht
  have hv:numeratorSum (clearedTerms ts) [] ss=v:=by
    rw [numerator_perm ts _ hperm hi [] ss (columnSupports_nonempty B N hN)]
    cases side <;> rfl
  obtain ⟨hj,hp,hn⟩:=initial_perm_bounds g k I marks side ts hperm
  have h:=ScoreMagnitude.source_magnitude (k+2) (N+4) 0 (9*(N+1)) V [] ss ts hj hp hn
  dsimp only at h
  rw [he,hv] at h
  exact h
end SharpSparseBases.Algorithm.Binary.DescriptorInitialTerms
