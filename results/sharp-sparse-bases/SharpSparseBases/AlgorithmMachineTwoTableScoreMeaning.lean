module
public import SharpSparseBases.AlgorithmMachineTwoTableLoopOrder
public import SharpSparseBases.AlgorithmMachineTwoScoreSource

/-! Exact integer score meaning of the streams generated from the
original h2 table. Order is immaterial because both signed accumulators
are literal nonnegative sums. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTableLoopSource
open RawScoreLoop TwoCountJobs TwoScoreSource
variable {N R r p:ℕ} {Z:Fin 0→Type}

theorem first_positive (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    sumPos [1] (generatedJobs false true B V l k weight T pre hR hr)=
      weight*twoJCount (actualTwoRows T) l k (occurrenceCount pre):=by
  unfold sumPos
  rw [first_sums B V l k weight T pre hR hr]
  exact first_pos B V l k weight (occurrenceCount pre) (actualTwoRows T)
theorem first_negative (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    sumNeg [1] (generatedJobs false true B V l k weight T pre hR hr)=0:=by
  unfold sumNeg
  rw [first_sums B V l k weight T pre hR hr]
  exact first_neg B V l k weight (occurrenceCount pre) (actualTwoRows T)
theorem pair_positive (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    sumPos [1] (generatedJobs true true B V l k weight T pre hR hr)=
      weight*twoKCount (actualTwoPairs T) l k (occurrenceCount pre):=by
  unfold sumPos
  rw [pair_sums true B V l k weight T pre hR hr]
  exact pair_pos B V l k weight (occurrenceCount pre) (actualTwoPairs T)
theorem pair_negative_zero (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    sumNeg [1] (generatedJobs true true B V l k weight T pre hR hr)=0:=by
  unfold sumNeg
  rw [pair_sums true B V l k weight T pre hR hr]
  exact pair_neg_zero B V l k weight (occurrenceCount pre) (actualTwoPairs T)
theorem pair_positive_zero (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    sumPos [1] (generatedJobs true false B V l k weight T pre hR hr)=0:=by
  unfold sumPos
  rw [pair_sums false B V l k weight T pre hR hr]
  exact pair_pos_zero B V l k weight (occurrenceCount pre) (actualTwoPairs T)
theorem pair_negative (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    sumNeg [1] (generatedJobs true false B V l k weight T pre hR hr)=
      weight*twoKCount (actualTwoPairs T) l k (occurrenceCount pre):=by
  unfold sumNeg
  rw [pair_sums false B V l k weight T pre hR hr]
  exact pair_neg B V l k weight (occurrenceCount pre) (actualTwoPairs T)

def emptyPrefix : Fin 0→Fin N:=Fin.elim0
theorem empty_count : occurrenceCount (emptyPrefix (N:=N))=fun _=>0:=by
  funext i;simp [occurrenceCount]
def initialJGenerated (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):List Job :=
  generatedJobs false true B (scaleWidth N B R r) B k 1 T emptyPrefix hR hr
def initialKGenerated (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):List Job :=
  generatedJobs true true B (scaleWidth N B R r) B k 1 T emptyPrefix hR hr
theorem initialJ_generated (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):
    sumPos [1] (initialJGenerated T k B hR hr)=initialTwoJCount T k B ∧
    sumNeg [1] (initialJGenerated T k B hR hr)=0 :=by
  constructor
  · rw [initialJGenerated,first_positive,empty_count,Nat.one_mul];rfl
  · exact first_negative _ _ _ _ _ T emptyPrefix hR hr
theorem initialK_generated (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):
    sumPos [1] (initialKGenerated T k B hR hr)=initialTwoKCount T k B ∧
    sumNeg [1] (initialKGenerated T k B hR hr)=0 :=by
  constructor
  · rw [initialKGenerated,pair_positive,empty_count,Nat.one_mul];rfl
  · exact pair_negative_zero _ _ _ _ _ T emptyPrefix hR hr
def candidateGenerated (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):List Job :=
  generatedJobs false true B (scaleWidth N B R r) l k (2*initialTwoKCount T k B) T pre hR hr++
  generatedJobs true false B (scaleWidth N B R r) l k (initialTwoJCount T k B) T pre hR hr
theorem candidate_generated (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    sumPos [1] (candidateGenerated T k B l pre hR hr)=
      2*initialTwoKCount T k B*twoJCount (actualTwoRows T) l k (occurrenceCount pre) ∧
    sumNeg [1] (candidateGenerated T k B l pre hR hr)=
      initialTwoJCount T k B*twoKCount (actualTwoPairs T) l k (occurrenceCount pre):=by
  constructor
  · simp [candidateGenerated,sumPos,List.sum_append]
    change sumPos [1] _+sumPos [1] _=_
    rw [first_positive,pair_positive_zero,Nat.add_zero]
  · simp [candidateGenerated,sumNeg,List.sum_append]
    change sumNeg [1] _+sumNeg [1] _=_
    rw [first_negative,pair_negative,Nat.zero_add]

theorem candidate_fit (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hf:∀ j,occurrenceCount pre j+l≤B):
    let v:=scaleWidth N B R r
    (2*initialTwoKCount T k B<2^v) ∧ (initialTwoJCount T k B<2^v) ∧
    sumPos [1] (candidateGenerated T k B l pre hR hr)<2^v ∧
    sumNeg [1] (candidateGenerated T k B l pre hR hr)<2^v :=by
  intro v
  let U:=2*initialTwoKCount T k B
  let D:=initialTwoJCount T k B
  let A:=htwoAggregateWidth N B R r
  have H:=actualTwoCounts_bound T B k B (fun _=>0) (by simp)
  change D≤2^A ∧ initialTwoKCount T k B≤2^A at H
  have hU:U≤2^(A+1):=by rw [pow_succ];unfold U;omega
  have hPow:2^(A+1+A)<2^v:=by
    apply Nat.pow_lt_pow_right (by decide)
    unfold v scaleWidth htwoCompareWidth htwoWeightWidth A;omega
  have hPow':2^A<2^v:=by
    apply Nat.pow_lt_pow_right (by decide)
    unfold v scaleWidth htwoCompareWidth htwoWeightWidth A;omega
  refine ⟨hU.trans_lt ((Nat.pow_le_pow_right (by decide) (by omega:A+1≤A+1+A)).trans_lt hPow),
    H.1.trans_lt hPow',?_⟩
  have Hc:=actualTwoCounts_bound T l k B (occurrenceCount pre) hf
  change twoJCount (actualTwoRows T) l k (occurrenceCount pre)≤2^A ∧
    twoKCount (actualTwoPairs T) l k (occurrenceCount pre)≤2^A at Hc
  have hg:=candidate_generated T k B l pre hR hr
  rw [hg.1,hg.2]
  constructor
  · have h:=Nat.mul_le_mul hU Hc.1
    rw [←pow_add] at h
    exact h.trans_lt hPow
  · have h:=Nat.mul_le_mul H.1 Hc.2
    rw [←pow_add] at h
    exact h.trans_lt ((Nat.pow_le_pow_right (by decide) (by omega:A+A≤A+1+A)).trans_lt hPow)

theorem candidate_integer_score (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hJ:0 < initialTwoJCount T k B):
    (sumPos [1] (candidateGenerated T k B l pre hR hr):ℤ)-
      (sumNeg [1] (candidateGenerated T k B l pre hR hr):ℤ)=
      twoIntegerScore (actualTwoRows T) (actualTwoPairs T) (initialTwoWeightFraction T k B hJ) l k (occurrenceCount pre):=by
  have h:=candidate_generated T k B l pre hR hr
  rw [h.1,h.2]
  unfold twoIntegerScore initialTwoWeightFraction
  push_cast
  rfl
end SharpSparseBases.Algorithm.Binary.TwoTableLoopSource
