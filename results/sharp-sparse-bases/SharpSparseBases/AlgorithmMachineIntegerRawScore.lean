module
public import SharpSparseBases.AlgorithmMachinePrefixPolynomial
public import SharpSparseBases.AlgorithmWeightedIntegerScore
import Mathlib.Tactic

/-! Exact positive integer rescaling: actual normalized source term
width, unchanged shape, denominator-one wire and guarded raw jobs.
This removes any need to physically normalize rational J/K means. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScoreLoop

def integerWidth (R C N b g k : ℕ) : ℕ := signedTermWidth R C N b g k+b*N

theorem integer_scale_fits (N b:ℕ):RationalFits (b*N) ((N:ℚ)^b):=by
  induction b with
  | zero=>exact ⟨⟨1,1,by decide⟩,by simp [Fraction.value],by simp [Fraction.Fits]⟩
  | succ b ih=>
    rw [pow_succ,Nat.succ_mul]
    exact RationalFits_mul ih (RationalFits_nat N)

theorem integer_normalized_bounds {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (t:CoefficientTerm (ColumnToken b N)) (ht:t∈WeightedIntegerScore.terms b g k I marks):
    t.multiplier.num.natAbs≤2^integerWidth R C N b g k ∧
      t.multiplier.den≤2^integerWidth R C N b g k := by
  rw [WeightedIntegerScore.terms_exact _ _ _ _ _ hN] at ht
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ht
  apply RationalFits_normalized
  unfold integerWidth
  rw [Nat.add_comm]
  exact RationalFits_mul (integer_scale_fits N b) (signedTerm_multiplier hN g k I marks a ha)

theorem integer_small {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (t:CoefficientTerm (ColumnToken b N)) (ht:t∈WeightedIntegerScore.terms b g k I marks):
    t.SmallShape k := by
  rw [WeightedIntegerScore.terms_exact _ _ _ _ _ hN] at ht
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ht
  exact (scaleTerm_small _).mpr (signedTerms_small g k I marks a ha)

theorem integer_exponents {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (t:CoefficientTerm (ColumnToken b N)) (ht:t∈WeightedIntegerScore.terms b g k I marks):
    t.ExponentShape := by
  rw [WeightedIntegerScore.terms_exact _ _ _ _ _ hN] at ht
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ht
  exact (scaleTerm_exponents _).mpr (signedTerms_exponents g k I marks a ha)

theorem integer_terms_length {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (WeightedIntegerScore.terms b g k I marks).length=RawArgmax.termCount R C N b := by
  rw [WeightedIntegerScore.terms_exact _ _ _ _ _ hN]
  simpa [scaleTerms,RawArgmax.termCount] using signedTerms_length g k I marks

theorem integer_denominators {b N C R:ℕ} (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    SelectedMultiplier.denominators (WeightedIntegerScore.terms b g k I marks)=
      List.replicate (WeightedIntegerScore.terms b g k I marks).length 1 :=
  WeightedIntegerScore.source_denominators b g k I marks

theorem integer_raw_jobs_valid {b N C R : ℕ} (hN : 0<N) (g k : ℕ)
    (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C))
    (pre : List (ColumnToken b N)) (supports : List (List (ColumnToken b N)))
    (hsupport : ∀ s∈supports,s.length≤N) (hnum : pre.length+supports.length≤b) :
    let ts:=WeightedIntegerScore.terms b g k I marks
    let A:=integerWidth R C N b g k
    let U:=b*(N+4)+1
    let V:=clearedWidth ts.length A U+1
    let jobs:=sourceJobs (k+2) (N+4) 0 (9*(N+1)) V pre supports ts
    (∀ j∈jobs,j.Valid (SelectedMultiplier.denominators ts) ∧ j.accWidth=V) ∧
      (scoreParts (clearedTerms ts) pre supports).1<2^(clearedWidth ts.length A U) ∧
      (scoreParts (clearedTerms ts) pre supports).2<2^(clearedWidth ts.length A U) := by
  intro ts A U V jobs
  have hn : ∀ t∈ts,t.multiplier.num.natAbs≤2^A :=
    fun t ht=>(integer_normalized_bounds hN g k I marks t ht).1
  have hd : ∀ t∈ts,t.multiplier.den≤2^A :=
    fun t ht=>(integer_normalized_bounds hN g k I marks t ht).2
  have hc : ∀ t∈ts,coefficientCount t pre supports≤2^U := by
    intro t ht
    exact (sampled_coefficient_word t k b N (integer_small hN g k I marks t ht) pre supports hsupport hnum).1.le
  have hparts:=scoreParts_fits ts pre supports A U hn hd hc
  refine ⟨?_,hparts⟩
  intro j hj
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hj
  subst j
  let t:=ts[i]
  have ht' : t∈ts:=List.getElem_mem _
  have hshape:=integer_small hN g k I marks t ht'
  have hk:k<2^(k+2) := by
    have h:=pow_two_ge_succ (k+2);omega
  have h1:1<2^(k+2) := by
    have h:=pow_two_ge_succ (k+2);omega
  obtain ⟨hcap,hquery,hmon⟩:=scoreJob_exponent_fits t k (k+2) hshape (integer_exponents hN g k I marks t ht') hk h1 pre supports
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
  have hv : U≤V:=by unfold V clearedWidth;omega
  have hw : FactorLoop.commonWidth (aggregate (sampleOf t.factors pre supports)) (N+4) 0≤V := by
    unfold FactorLoop.commonWidth
    simp only [sampled_aggregate_length,Nat.add_zero]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hnum) 1).trans hv
  let ds:=SelectedMultiplier.denominators ts
  have hidx:=cleared_at_index ts i
  have hmem : (t.multiplier.num*((otherDen ds i.val).prod:ℤ),t)∈clearedTerms ts :=
    List.mem_iff_getElem?.mpr ⟨i.val,hidx⟩
  have hAV:ts.length*A<V:=by unfold V clearedWidth;omega
  have hm : t.multiplier.num.natAbs*(otherDen ds i.val).prod<2^V := by
    have h:=(clearedTerms_weight ts A hn hd _ hmem).trans_lt
      (Nat.pow_lt_pow_right (by decide) hAV)
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h
  have hlen:1≤ts.length:=by have h:=i.isLt;omega
  have hA:A<V:=by
    have h:=Nat.mul_le_mul_right A hlen
    unfold V clearedWidth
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
