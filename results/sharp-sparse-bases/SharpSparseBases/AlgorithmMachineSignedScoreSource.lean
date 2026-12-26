module
public import SharpSparseBases.AlgorithmMachineScoreSource
public import SharpSparseBases.AlgorithmClearedScoreBounds
public import SharpSparseBases.AlgorithmTermExponentShape
public import SharpSparseBases.AlgorithmRatNormalizeWidth
public import SharpSparseBases.AlgorithmFrameWidth

/-! # Actual literal weighted score jobs and sufficient polynomial widths
The numeric and degree bounds are derived from the actual manuscript
coefficient terms and conditional supports, not supplied giant words.
The resulting packet supplies physical encoded job inputs; the
preparation of the source term list itself is separate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ScoreLoop
set_option synthInstance.maxSize 1000
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

theorem weighted_jobs_valid {b N C R : ℕ} (hN : 0<N) (g k : ℕ)
    (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C))
    (pre : List (ColumnToken b N)) (supports : List (List (ColumnToken b N)))
    (hsupport : ∀ s∈supports,s.length≤N) (hnum : pre.length+supports.length≤b) :
    let ts:=signedTerms b g k I marks
    let A:=signedTermWidth R C N b g k
    let U:=b*(N+4)+1
    let V:=clearedWidth ts.length A U
    let jobs:=(clearedTerms ts).map (jobOf (k+2) (N+4) 0 (9*(N+1)) V pre supports)
    (∀ j∈jobs,j.Valid ∧ j.accWidth=V) ∧
      (scoreParts (clearedTerms ts) pre supports).1<2^V ∧
      (scoreParts (clearedTerms ts) pre supports).2<2^V := by
  intro ts A U V jobs
  have hn : ∀ t∈ts,t.multiplier.num.natAbs≤2^A :=
    fun t ht=>(signedTerm_normalized_bounds hN g k I marks t ht).1
  have hd : ∀ t∈ts,t.multiplier.den≤2^A :=
    fun t ht=>(signedTerm_normalized_bounds hN g k I marks t ht).2
  have hc : ∀ t∈ts,coefficientCount t pre supports≤2^U := by
    intro t ht
    exact (sampled_coefficient_word t k b N (signedTerms_small g k I marks t ht) pre supports hsupport hnum).1.le
  have hparts:=scoreParts_fits ts pre supports A U hn hd hc
  refine ⟨?_,hparts⟩
  intro j hj
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hj
  have ht' := clearedTerms_member ts t ht
  have hshape:=signedTerms_small g k I marks t.2 ht'
  have hk:k<2^(k+2) := by
    have h:=pow_two_ge_succ (k+2);omega
  have h1:1<2^(k+2) := by
    have h:=pow_two_ge_succ (k+2);omega
  obtain ⟨hcap,hquery,hmon⟩:=signedScoreJob_exponent_fits g k (k+2) I marks hk h1 t.2 ht' pre supports
  have hM : ∀ f∈aggregate (sampleOf t.2.factors pre supports),f.length≤9*(N+1) :=
    fun f hf=>sampled_factor_size _ _ _ N (fun a=>(hshape.2.2 a).1) hsupport f hf
  have hT : ∀ f∈aggregate (sampleOf t.2.factors pre supports),f.length≤2^(N+4) := by
    intro f hf
    refine (hM f hf).trans ?_
    rw [pow_add]
    have h:=pow_two_ge_succ N
    norm_num
    omega
  have hW : ∀ f∈aggregate (sampleOf t.2.factors pre supports),∀ m∈f,m.2≤2^0 :=
    fun f hf=>sampled_factor_weights _ _ _ (fun a=>(hshape.2.2 a).2) f hf
  have hv : U≤V:=by unfold V clearedWidth;omega
  have hw : FactorLoop.commonWidth (aggregate (sampleOf t.2.factors pre supports)) (N+4) 0≤V := by
    unfold FactorLoop.commonWidth
    rw [sampled_aggregate_length,Nat.add_zero]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hnum) 1).trans hv
  have hm : t.1.natAbs<2^V := by
    exact (clearedTerms_weight ts A hn hd t ht).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by unfold V clearedWidth;omega))
  exact jobOf_valid (k+2) (N+4) 0 (9*(N+1)) V pre supports t
    hcap hquery hmon hT hW hM hw hm

theorem weighted_score_one_tape {b N C R : ℕ} (hN : 0<N) (g k : ℕ)
    (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C))
    (pre : List (ColumnToken b N)) (supports : List (List (ColumnToken b N)))
    (hsupport : ∀ s∈supports,s.length≤N) (hnum : pre.length+supports.length≤b) :
    let ts:=signedTerms b g k I marks
    let A:=signedTermWidth R C N b g k
    let U:=b*(N+4)+1
    let V:=clearedWidth ts.length A U
    let js:=(clearedTerms ts).map (jobOf (k+2) (N+4) 0 (9*(N+1)) V pre supports)
    let parts:=scoreParts (clearedTerms ts) pre supports
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤clock V js,
      TrCfg (output V parts.1 parts.2) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength V js) (input V 0 0 js)) z := by
  intro ts A U V js parts
  obtain ⟨hj,hp,hn⟩:=weighted_jobs_valid hN g k I marks pre supports hsupport hnum
  exact actual_score_one_tape (k+2) (N+4) 0 (9*(N+1)) V pre supports ts hj hp hn

end SharpSparseBases.Algorithm.Binary.ScoreLoop
