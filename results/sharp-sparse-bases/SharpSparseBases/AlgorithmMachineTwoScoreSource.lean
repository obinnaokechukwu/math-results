module
public import SharpSparseBases.AlgorithmMachineTwoCountJobs
public import SharpSparseBases.AlgorithmMachineTwoInitialScale

/-! Actual source J/K initial count and weighted score identities for the
raw h2 physical coefficient jobs. The shared factorial normalization
cancels in every comparison; one denominator word is used. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoScoreSource
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 0
open TwoCountJobs RawScoreLoop
open Turing ConditionalTM2
variable {N R r : ℕ} {Z : Fin 0→Type}

def firstJobs (B V l k u : ℕ) (f : Fin N→ℕ) (rows : List (Fin N→ColumnKind)) : List Job :=
  rows.map fun x=>job B V l k u true f (.first x)
def pairJobs (B V l k u : ℕ) (sign : Bool) (f : Fin N→ℕ) (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) : List Job :=
  pairs.map fun x=>job B V l k u sign f (.pair x.1 x.2)
def scoreJobs (B V l k U D : ℕ) (f : Fin N→ℕ) (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) : List Job :=
  firstJobs B V l k U f (actualTwoRows T)++pairJobs B V l k D false f (actualTwoPairs T)

theorem first_pos (B V l k u : ℕ) (f : Fin N→ℕ) (rows : List (Fin N→ColumnKind)) :
    sumPos [1] (firstJobs B V l k u f rows)=u*twoJCount rows l k f := by
  induction rows with
  | nil=>simp [sumPos,firstJobs,twoJCount]
  | cons x xs ih=>
    change (job B V l k u true f (.first x)).contribution [1]+sumPos [1] (firstJobs B V l k u f xs)=
      u*(firstTwoCoefficient l k f x+twoJCount xs l k f)
    rw [job_contribution,ih,Nat.mul_add]
    rfl
theorem first_neg (B V l k u : ℕ) (f : Fin N→ℕ) (rows : List (Fin N→ColumnKind)) :
    sumNeg [1] (firstJobs B V l k u f rows)=0 := by
  induction rows <;> simp_all [sumNeg,firstJobs,job]
theorem pair_pos (B V l k u : ℕ) (f : Fin N→ℕ) (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) :
    sumPos [1] (pairJobs B V l k u true f pairs)=u*twoKCount pairs l k f := by
  induction pairs with
  | nil=>simp [sumPos,pairJobs,twoKCount]
  | cons x xs ih=>
    change (job B V l k u true f (.pair x.1 x.2)).contribution [1]+sumPos [1] (pairJobs B V l k u true f xs)=
      u*(pairTwoCoefficient l k f x.1 x.2+twoKCount xs l k f)
    rw [job_contribution,ih,Nat.mul_add]
    rfl
theorem pair_neg_zero (B V l k u : ℕ) (f : Fin N→ℕ) (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) :
    sumNeg [1] (pairJobs B V l k u true f pairs)=0 := by
  induction pairs <;> simp_all [sumNeg,pairJobs,job]
theorem pair_pos_zero (B V l k u : ℕ) (f : Fin N→ℕ) (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) :
    sumPos [1] (pairJobs B V l k u false f pairs)=0 := by
  induction pairs <;> simp_all [sumPos,pairJobs,job]
theorem pair_neg (B V l k u : ℕ) (f : Fin N→ℕ) (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) :
    sumNeg [1] (pairJobs B V l k u false f pairs)=u*twoKCount pairs l k f := by
  induction pairs with
  | nil=>simp [sumNeg,pairJobs,twoKCount]
  | cons x xs ih=>
    change (job B V l k u false f (.pair x.1 x.2)).contribution [1]+sumNeg [1] (pairJobs B V l k u false f xs)=
      u*(pairTwoCoefficient l k f x.1 x.2+twoKCount xs l k f)
    rw [job_contribution,ih,Nat.mul_add]
    rfl

theorem actual_pos (B V l k U D : ℕ) (f : Fin N→ℕ) (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) :
    sumPos [1] (scoreJobs B V l k U D f T)=U*twoJCount (actualTwoRows T) l k f := by
  have h : sumPos [1] (scoreJobs B V l k U D f T)=
      sumPos [1] (firstJobs B V l k U f (actualTwoRows T))+
        sumPos [1] (pairJobs B V l k D false f (actualTwoPairs T)):=by simp [scoreJobs,sumPos]
  rw [h,first_pos,pair_pos_zero,Nat.add_zero]
theorem actual_neg (B V l k U D : ℕ) (f : Fin N→ℕ) (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) :
    sumNeg [1] (scoreJobs B V l k U D f T)=D*twoKCount (actualTwoPairs T) l k f := by
  have h : sumNeg [1] (scoreJobs B V l k U D f T)=
      sumNeg [1] (firstJobs B V l k U f (actualTwoRows T))+
        sumNeg [1] (pairJobs B V l k D false f (actualTwoPairs T)):=by simp [scoreJobs,sumNeg]
  rw [h,first_neg,pair_neg,Nat.zero_add]

theorem first_valid (B V l k u : ℕ) (f : Fin N→ℕ) (rows : List (Fin N→ColumnKind))
    (hN : 0<N) (hf : ∀ j,f j+l≤B) (hk : k≤B+1)
    (hV : width N B≤V) (hu : u<2^V) :
    ∀ j∈firstJobs B V l k u f rows,j.Valid [1] ∧ j.accWidth=V := by
  intro j hj;rw [firstJobs,List.mem_map] at hj
  obtain ⟨x,_,rfl⟩:=hj
  exact ⟨valid_job B V l k u true f (.first x) hN hf hk hV hu,accWidth B V l k u true f (.first x) hV⟩
theorem pair_valid (B V l k u : ℕ) (sign : Bool) (f : Fin N→ℕ) (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind)))
    (hN : 0<N) (hf : ∀ j,f j+l≤B) (hk : k≤B+1)
    (hV : width N B≤V) (hu : u<2^V) :
    ∀ j∈pairJobs B V l k u sign f pairs,j.Valid [1] ∧ j.accWidth=V := by
  intro j hj;rw [pairJobs,List.mem_map] at hj
  obtain ⟨x,_,rfl⟩:=hj
  exact ⟨valid_job B V l k u sign f (.pair x.1 x.2) hN hf hk hV hu,accWidth B V l k u sign f (.pair x.1 x.2) hV⟩

def scaleWidth (N B R r : ℕ):ℕ:=htwoCompareWidth N B R r+1
theorem scaleWidth_le (N B R r : ℕ) : width N B≤scaleWidth N B R r := by
  unfold width scaleWidth htwoCompareWidth htwoWeightWidth htwoAggregateWidth
  omega

def initialJJobs (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B : ℕ) : List Job :=
  firstJobs B (scaleWidth N B R r) B k 1 (fun _=>0) (actualTwoRows T)
def initialKJobs (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B : ℕ) : List Job :=
  pairJobs B (scaleWidth N B R r) B k 1 true (fun _=>0) (actualTwoPairs T)

theorem initial_scale (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B : ℕ)
    (hN : 0<N) (hk : k≤B+1) :
    let v:=scaleWidth N B R r
    let js:=initialJJobs T k B
    let ks:=initialKJobs T k B
    ∃ t ≤ price [1] js+price [1] ks+11*v+13,
      Ticks (TM2.step TwoInitialScale.machine) t (TwoInitialScale.input v js ks)
        (TwoInitialScale.output v (initialTwoJCount T k B) (initialTwoKCount T k B)) := by
  dsimp
  let v:=scaleWidth N B R r
  have hV:=scaleWidth_le N B R r
  have hv : 0<v := by unfold v scaleWidth;omega
  have h1 : 1<2^v := by have hp:=pow_two_ge_succ v;omega
  have hj:=first_valid B v B k 1 (fun _=>0) (actualTwoRows T) hN (by simp) hk hV h1
  have hq:=pair_valid B v B k 1 true (fun _=>0) (actualTwoPairs T) hN (by simp) hk hV h1
  have hJ := first_pos B v B k 1 (fun _=>0) (actualTwoRows T)
  have hK := pair_pos B v B k 1 (fun _=>0) (actualTwoPairs T)
  simp only [Nat.one_mul] at hJ hK
  change sumPos [1] (initialJJobs T k B)=initialTwoJCount T k B at hJ
  change sumPos [1] (initialKJobs T k B)=initialTwoKCount T k B at hK
  have H:=actualTwoCounts_bound T B k B (fun _=>0) (by simp)
  change initialTwoJCount T k B≤_ ∧ initialTwoKCount T k B≤_ at H
  have hp : 2^(htwoAggregateWidth N B R r+1)<2^v:=by
    apply Nat.pow_lt_pow_right (by decide)
    unfold v scaleWidth htwoCompareWidth htwoWeightWidth;omega
  have hp2 : 2^(htwoAggregateWidth N B R r+1)=2*2^(htwoAggregateWidth N B R r):=by rw [pow_succ];omega
  have hpos : sumPos [1] (initialJJobs T k B)<2^v:=by
    rw [hJ];omega
  have hpair : sumPos [1] (initialKJobs T k B)+sumPos [1] (initialKJobs T k B)<2^v:=by
    rw [hK];omega
  obtain ⟨t,ht,hT⟩:=TwoInitialScale.encoded_scale v (initialJJobs T k B) (initialKJobs T k B) hj hq hpos hpair
    (first_neg B v B k 1 (fun _=>0) (actualTwoRows T)) (pair_neg_zero B v B k 1 (fun _=>0) (actualTwoPairs T))
  refine ⟨t,ht,?_⟩
  have hJ' : sumPos [1] (initialJJobs T k B)=initialTwoJCount T k B:=hJ
  have hK' : sumPos [1] (initialKJobs T k B)=initialTwoKCount T k B:=hK
  rw [hJ',hK'] at hT
  exact hT


def candidateJobs (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ) : List Job :=
  scoreJobs B (scaleWidth N B R r) l k (2*initialTwoKCount T k B) (initialTwoJCount T k B) f T

theorem candidate_score (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ)
    (hN : 0<N) (hk : k≤B+1) (hf : ∀ j,f j+l≤B)
    (hJ : 0 < initialTwoJCount T k B) :
    let V:=scaleWidth N B R r
    let js:=candidateJobs T k B l f
    let P:=2*initialTwoKCount T k B*twoJCount (actualTwoRows T) l k f
    let Q:=initialTwoJCount T k B*twoKCount (actualTwoPairs T) l k f
    ∃ t ≤ price [1] js,Ticks (TM2.step RawScoreLoop.machine) t (RawScoreLoop.input V 0 0 [1] js)
      (RawScoreLoop.output V P Q [1]) ∧
      (P:ℤ)-(Q:ℤ)=twoIntegerScore (actualTwoRows T) (actualTwoPairs T)
        (initialTwoWeightFraction T k B hJ) l k f := by
  dsimp
  let V:=scaleWidth N B R r
  let U:=2*initialTwoKCount T k B
  let D:=initialTwoJCount T k B
  let A:=htwoAggregateWidth N B R r
  have hV:=scaleWidth_le N B R r
  have H:=actualTwoCounts_bound T B k B (fun _=>0) (by simp)
  change D≤2^A ∧ initialTwoKCount T k B≤2^A at H
  have hU : U≤2^(A+1):=by rw [pow_succ];unfold U;omega
  have hPow : 2^(A+1+A)<2^V := by
    apply Nat.pow_lt_pow_right (by decide)
    unfold V scaleWidth htwoCompareWidth htwoWeightWidth A;omega
  have hPow' : 2^A < 2^V := by
    apply Nat.pow_lt_pow_right (by decide)
    unfold V scaleWidth htwoCompareWidth htwoWeightWidth A;omega
  have hUfit : U<2^V := hU.trans_lt ((Nat.pow_le_pow_right (by decide) (by omega : A+1≤A+1+A)).trans_lt hPow)
  have hDfit : D<2^V := H.1.trans_lt hPow'
  have hvalid : ∀ j∈candidateJobs T k B l f,j.Valid [1] ∧ j.accWidth=V := by
    intro j hj
    change j∈firstJobs B V l k U f (actualTwoRows T)++pairJobs B V l k D false f (actualTwoPairs T) at hj
    rw [List.mem_append] at hj
    rcases hj with hj|hj
    · exact first_valid B V l k U f (actualTwoRows T) hN hf hk hV hUfit j hj
    · exact pair_valid B V l k D false f (actualTwoPairs T) hN hf hk hV hDfit j hj
  have Hc:=actualTwoCounts_bound T l k B f hf
  change twoJCount (actualTwoRows T) l k f≤2^A ∧ twoKCount (actualTwoPairs T) l k f≤2^A at Hc
  have hp : U*twoJCount (actualTwoRows T) l k f<2^V:=by
    have h:=Nat.mul_le_mul hU Hc.1
    rw [←pow_add] at h
    exact h.trans_lt hPow
  have hn : D*twoKCount (actualTwoPairs T) l k f<2^V:=by
    have h:=Nat.mul_le_mul H.1 Hc.2
    rw [←pow_add] at h
    exact h.trans_lt ((Nat.pow_le_pow_right (by decide) (by omega : A+A≤A+1+A)).trans_lt hPow)
  have hpos : sumPos [1] (candidateJobs T k B l f)=U*twoJCount (actualTwoRows T) l k f:=actual_pos B V l k U D f T
  have hneg : sumNeg [1] (candidateJobs T k B l f)=D*twoKCount (actualTwoPairs T) l k f:=actual_neg B V l k U D f T
  obtain ⟨t,ht,hT⟩:=RawScoreLoop.encoded V 0 0 [1] (candidateJobs T k B l f) hvalid
    (by rw [Nat.zero_add,hpos];exact hp) (by rw [Nat.zero_add,hneg];exact hn)
  rw [Nat.zero_add,Nat.zero_add,hpos,hneg] at hT
  refine ⟨t,ht,hT,?_⟩
  unfold twoIntegerScore initialTwoWeightFraction
  push_cast
  rfl

theorem candidate_comparison (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f g : Fin N→ℕ)
    (hN : 0<N) (hJ : 0 < initialTwoJCount T k B) :
    coeffCountScore (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k f≤
      coeffCountScore (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k g ↔
    2*initialTwoKCount T k B*twoJCount (actualTwoRows T) l k f +
      initialTwoJCount T k B*twoKCount (actualTwoPairs T) l k g ≤
    2*initialTwoKCount T k B*twoJCount (actualTwoRows T) l k g +
      initialTwoJCount T k B*twoKCount (actualTwoPairs T) l k f := by
  rw [←initialTwoWeightFraction_value hN T k B hJ,coeffCountScore_integer_le hN]
  unfold twoIntegerScore initialTwoWeightFraction
  zify
  omega

end SharpSparseBases.Algorithm.Binary.TwoScoreSource
