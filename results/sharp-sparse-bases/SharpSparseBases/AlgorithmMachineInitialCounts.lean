module
public import SharpSparseBases.AlgorithmMachineIntegerRawScore
public import SharpSparseBases.AlgorithmMachineScoreMagnitude
import Mathlib.Tactic

/-! Source initial J/K integer count jobs: exact same fixed global
width and literal raw score evaluator; no precomputed mean values. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScoreLoop

theorem literal_jobs_valid {α:Type} (N b k A V:ℕ) (ts:List (CoefficientTerm α))
    (pre:List α) (supports:List (List α)) (hsupport:∀ s∈supports,s.length≤N)
    (hnum:pre.length+supports.length≤b)
    (hsmall:∀ t∈ts,t.SmallShape k) (hexp:∀ t∈ts,t.ExponentShape)
    (hn:∀ t∈ts,t.multiplier.num.natAbs≤2^A) (hd:∀ t∈ts,t.multiplier.den≤2^A)
    (hV:clearedWidth ts.length A (b*(N+4)+1)<V):
    let U:=b*(N+4)+1
    let jobs:=sourceJobs (k+2) (N+4) 0 (9*(N+1)) V pre supports ts
    (∀ j∈jobs,j.Valid (SelectedMultiplier.denominators ts) ∧ j.accWidth=V) ∧
      (scoreParts (clearedTerms ts) pre supports).1<2^(clearedWidth ts.length A U) ∧
      (scoreParts (clearedTerms ts) pre supports).2<2^(clearedWidth ts.length A U) := by
  intro U jobs
  have hc : ∀ t∈ts,coefficientCount t pre supports≤2^U := by
    intro t ht
    exact (sampled_coefficient_word t k b N (hsmall t ht) pre supports hsupport hnum).1.le
  have hparts:=scoreParts_fits ts pre supports A U hn hd hc
  have hWbound:clearedWidth ts.length A U<V:=hV
  refine ⟨?_,hparts⟩
  intro j hj
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hj
  subst j
  let t:=ts[i]
  have ht' : t∈ts:=List.getElem_mem _
  have hshape:=hsmall t ht'
  have hk:k<2^(k+2) := by
    have h:=pow_two_ge_succ (k+2);omega
  have h1:1<2^(k+2) := by
    have h:=pow_two_ge_succ (k+2);omega
  obtain ⟨hcap,hquery,hmon⟩:=scoreJob_exponent_fits t k (k+2) hshape (hexp t ht') hk h1 pre supports
  have hM : ∀ f∈aggregate (sampleOf t.factors pre supports),f.length≤9*(N+1) :=
    fun f hf=>sampled_factor_size _ _ _ N (fun a=>(hshape.2.2 a).1) hsupport f hf
  have hT : ∀ f∈aggregate (sampleOf t.factors pre supports),f.length≤2^(N+4) := by
    intro f hf
    refine (hM f hf).trans ?_
    rw [pow_add]
    have h:=pow_two_ge_succ N
    norm_num
    omega
  have hW : ∀ f∈aggregate (sampleOf t.factors pre supports),∀ m∈f,m.2≤2^0 :=
    fun f hf=>sampled_factor_weights _ _ _ (fun a=>(hshape.2.2 a).2) f hf
  have hv : U≤V:=by unfold clearedWidth at hWbound;omega
  have hw : FactorLoop.commonWidth (aggregate (sampleOf t.factors pre supports)) (N+4) 0≤V := by
    unfold FactorLoop.commonWidth
    simp only [sampled_aggregate_length,Nat.add_zero]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hnum) 1).trans hv
  let ds:=SelectedMultiplier.denominators ts
  have hidx:=cleared_at_index ts i
  have hmem : (t.multiplier.num*((otherDen ds i.val).prod:ℤ),t)∈clearedTerms ts :=
    List.mem_iff_getElem?.mpr ⟨i.val,hidx⟩
  have hAV:ts.length*A<V:=by unfold clearedWidth at hWbound;omega
  have hm : t.multiplier.num.natAbs*(otherDen ds i.val).prod<2^V := by
    have h:=(clearedTerms_weight ts A hn hd _ hmem).trans_lt
      (Nat.pow_lt_pow_right (by decide) hAV)
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h
  have hlen:1≤ts.length:=by have h:=i.isLt;omega
  have hA:A<V:=by
    have h:=Nat.mul_le_mul_right A hlen
    unfold clearedWidth at hWbound
    omega
  have hn':t.multiplier.num.natAbs<2^V:=(hn t ht').trans_lt (Nat.pow_lt_pow_right (by decide) hA)
  have hd':∀ d∈ds,0<d ∧ d<2^V:=by
    intro d hd0
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hd0
    exact ⟨u.multiplier.den_pos,(hd u hu).trans_lt (Nat.pow_lt_pow_right (by decide) hA)⟩
  have hv':(sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre supports t i.val).accWidth=V := by
    unfold sourceJob Job.accWidth Job.width
    exact Nat.add_sub_of_le hw
  refine ⟨?_,hv'⟩
  unfold Job.Valid
  rw [hv']
  exact ⟨hcap,hmon,hquery,hT,hW,hM,hn',hd',by simp [sourceJob,SelectedMultiplier.denominators],hm⟩

end SharpSparseBases.Algorithm.Binary.RawScoreLoop

namespace SharpSparseBases.Algorithm.Binary.RawScoreLoop
open Turing
open ConditionalTM2 (Ticks)
def initialWidth (R C N b g k:ℕ):ℕ:=
  clearedWidth (RawArgmax.termCount R C N b) (integerWidth R C N b g k) (b*(N+4)+1)+1
theorem initial_count_job_bounds {b N C R:ℕ} (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (side:Bool):
    let ts:=if side then Kterms (b:=b) k I marks else Jterms g k I marks
    let _U:=b*(N+4)+1
    let _A:=integerWidth R C N b g k
    let V:=initialWidth R C N b g k
    let ss:=columnSupports b N
    let jobs:=sourceJobs (k+2) (N+4) 0 (9*(N+1)) V [] ss ts
    (∀ j∈jobs,j.Valid (SelectedMultiplier.denominators ts) ∧ j.accWidth=V) ∧
      (scoreParts (clearedTerms ts) [] ss).1<2^V ∧
      (scoreParts (clearedTerms ts) [] ss).2<2^V := by
  intro ts U A V ss jobs
  have hshape:∀ t∈ts,t.SmallShape k:=by
    intro t ht;cases side
    · exact Jterms_small g k I marks t ht
    · exact Kterms_small k I marks t ht
  have hexp:∀ t∈ts,t.ExponentShape:=by
    intro t ht;cases side
    · exact Jterms_exponents g k I marks t ht
    · exact Kterms_exponents k I marks t ht
  have hm:∀ t∈ts,RationalFits A t.multiplier:=by
    intro t ht;cases side
    · apply RationalFits_mono _ (Jterms_multiplier g k I marks t ht)
      unfold A integerWidth signedTermWidth;omega
    · apply RationalFits_mono _ (Kterms_multiplier k I marks t ht)
      unfold A integerWidth signedTermWidth;omega
  have hlen:ts.length≤RawArgmax.termCount R C N b:=by
    cases side <;> simp [ts,RawArgmax.termCount,Jterms_length,Kterms_length]
  have hV:clearedWidth ts.length A U<V:=by
    have h:=Nat.mul_le_mul_right A hlen
    unfold A at h
    unfold V initialWidth clearedWidth A U
    omega
  obtain ⟨hj,hp,hn⟩:=literal_jobs_valid N b k A V ts [] ss
    (fun s hs=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hs;simp)
    (by simp [ss,columnSupports]) hshape hexp
    (fun t ht=>(RationalFits_normalized (hm t ht)).1)
    (fun t ht=>(RationalFits_normalized (hm t ht)).2) hV
  have h:=Nat.pow_lt_pow_right (by decide : 1<2) hV
  exact ⟨hj,hp.trans h,hn.trans h⟩

theorem initial_count_magnitude {b N C R:ℕ} (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (side:Bool):
    let ts:=if side then Kterms (b:=b) k I marks else Jterms g k I marks
    let V:=initialWidth R C N b g k
    let ds:=List.replicate ts.length 1
    let ss:=columnSupports b N
    let jobs:=sourceJobs (k+2) (N+4) 0 (9*(N+1)) V [] ss ts
    let p:=(scoreParts (clearedTerms ts) [] ss).1
    let q:=(scoreParts (clearedTerms ts) [] ss).2
    let v:=if side then WeightedIntegerScore.Knum b k I marks else WeightedIntegerScore.Jnum b g k I marks
    ∃ n≤price ds jobs+5*V+7,
      Ticks (TM2.step ScoreMagnitude.machine) n (ScoreMagnitude.input V ds jobs)
        (ScoreMagnitude.output V p q ds) ∧
      (ScoreMagnitude.output V p q ds).var=some (decide (0≤v)) ∧
      (ScoreMagnitude.output V p q ds).stk (.mag .out)=(bits V v.natAbs).reverse := by
  intro ts V ds ss jobs p q v
  have hi:WeightedIntegerScore.integral ts:=by
    cases side
    · exact WeightedIntegerScore.integral_J g k I marks
    · exact WeightedIntegerScore.integral_K k I marks
  have he:SelectedMultiplier.denominators ts=ds:=WeightedIntegerScore.denominator_words ts hi
  have hv:numeratorSum (clearedTerms ts) [] ss=v:=by cases side <;> rfl
  obtain ⟨hj,hp,hn⟩:=initial_count_job_bounds (b:=b) g k I marks side
  have h:=ScoreMagnitude.source_magnitude (k+2) (N+4) 0 (9*(N+1)) V [] ss ts hj hp hn
  dsimp only at h
  rw [he,hv] at h
  exact h

end SharpSparseBases.Algorithm.Binary.RawScoreLoop
