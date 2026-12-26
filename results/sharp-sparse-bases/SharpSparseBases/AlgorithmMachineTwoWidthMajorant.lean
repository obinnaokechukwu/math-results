module
public import SharpSparseBases.AlgorithmMachineTwoTableScoreMeaning
public import SharpSparseBases.AlgorithmMachineRawJobPolynomial
public import SharpSparseBases.AlgorithmMachineRawArgmaxHead
import Mathlib.Tactic

/-! A single explicit h=2 arithmetic, degree-state and score-width
polynomial. Under the source small guard N≤m^4 and m≤compact size S,
all dimensions are bounded by S^4. Actual wire lengths are separately
polynomial in the chosen common width and original compact size. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoWidthMajorant
open RawScoreLoop TwoCountJobs TwoScoreSource TwoTableLoopSource
variable {N R r p:ℕ} {Z:Fin 0→Type}

def base (X:ℕ):ℕ:=8*(X+2)^3
def P_h2 (S:ℕ):ℕ:=base (S^4)

theorem coefficient_le (X N B:ℕ) (hN:N≤X) (hB:B≤X):
    width N B≤2*(X+2)^3:=by
  unfold width htwoCoefficientWidth
  have hB2:=Nat.mul_le_mul hB hB
  have h:=Nat.mul_le_mul hN (show (B+2)+(B*B+2*B)≤(X+2)+(X*X+2*X) by omega)
  nlinarith

theorem scale_le (X N B R r:ℕ) (hN:N≤X) (hB:B≤X) (hR:R≤X) (hr:r≤X):
    scaleWidth N B R r≤base X:=by
  have hcoef:=coefficient_le X N B hN hB
  have hrr:=Nat.mul_le_mul hr hR
  have hrrr:=Nat.mul_le_mul hrr hR
  unfold scaleWidth htwoCompareWidth htwoWeightWidth htwoAggregateWidth base
  unfold width at hcoef
  have hnon : 0≤X*X := Nat.zero_le _
  nlinarith

theorem small_width (S m N B R r:ℕ) (hm:m≤S) (hsmall:N≤m^4)
    (hB:B≤N) (hR:R≤N) (hr:r≤N):
    width N B≤P_h2 S ∧ scaleWidth N B R r≤P_h2 S :=by
  have hN:N≤S^4:=hsmall.trans (Nat.pow_le_pow_left hm 4)
  have h:=scale_le (S^4) N B R r hN (hB.trans hN) (hR.trans hN) (hr.trans hN)
  exact ⟨(scaleWidth_le N B R r).trans h,h⟩

theorem caps_sum_le (l k:ℕ) (x:Kind N) (hl:l≤B) (hk:k≤B+1):
    (caps l k x).sum≤3*B:=by
  cases x <;> simp [caps] <;> omega
theorem caps_states_le (l k:ℕ) (x:Kind N) (hl:l≤B) (hk:k≤B+1):
    (degrees (caps l k x)).length≤(B+1)^3:=by
  rw [degrees_length]
  have h₁:l+1≤B+1:=by omega
  have h₂:k-1+1≤B+1:=by omega
  have h₃:=Nat.mul_le_mul h₁ h₂
  have h₄:=Nat.mul_le_mul h₃ h₂
  cases x <;> simp [caps]
  · calc
      (l+1)*(k-1+1)≤(B+1)*(B+1):=h₃
      _≤(B+1)^3:=by
        rw [pow_succ,pow_two]
        exact Nat.le_mul_of_pos_right _ (by omega)
  · simpa [pow_succ,pow_two,Nat.mul_assoc] using h₄

/-- Scalar bound for the real raw-score dimensions, including all
degree states, not merely binary word width. V may be the larger shared
common accumulator width used by the whole outer machine. -/
theorem job_dims (X B V l k weight:ℕ) (a:Bool) (f:Fin N→ℕ) (x:Kind N)
    (hN:N≤X) (hB:B≤X) (hl:l≤B) (hk:k≤B+1):
    (job B V l k weight a f x).DimBounds [1] (base X+V):=by
  let j:=job B V l k weight a f x
  have hw:=coefficient_le X N B hN hB
  have hw':width N B≤base X:=by unfold base;omega
  have hcap:=caps_sum_le (B:=B) l k x hl hk
  have hD:=caps_states_le (B:=B) l k x hl hk
  have hD':(B+1)^3≤(X+2)^3:=Nat.pow_le_pow_left (by omega) 3
  have hcl:(caps l k x).length≤3:=by cases x <;> simp [caps]
  have hXX:(X+2)≤(X+2)^3:=by
    have H:=Nat.mul_le_mul_left (X+2) (show 1≤(X+2)^2 by exact Nat.one_le_pow 2 (X+2) (by omega))
    exact (by simpa only [Nat.mul_one,Nat.one_mul,pow_succ,Nat.mul_comm] using H)
  have hM:4*(l+1)≤base X:=by unfold base; omega
  have hS:3*B≤base X:=by unfold base;omega
  have hX:X≤base X:=by unfold base;omega
  have h3:3≤base X:=by unfold base;omega
  have hD'':(X+2)^3≤base X:=by unfold base;omega
  change j.b≤_ ∧ j.width≤_ ∧ j.pad≤_ ∧ j.M≤_ ∧ j.caps.sum≤_ ∧ j.caps.length≤_ ∧
    (degrees j.caps).length≤_ ∧ j.factors.length≤_ ∧ ([1]:List ℕ).length≤_ 
  rw [show j.b=width N B from rfl,show j.width=width N B from job_width B V l k weight a f x,
    show j.pad=V-width N B from rfl,show j.M=4*(l+1) from rfl,
    show j.caps=caps l k x from rfl,show j.factors.length=N from factors_length l f x]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,by omega,by simp;omega⟩
  exact (hD.trans (hD'.trans hD'')).trans (Nat.le_add_right _ _)

theorem small_job_dims (S m N' B V l k weight:ℕ) (a:Bool) (f:Fin N→ℕ) (x:Kind N)
    (hN':N=N') (hm:m≤S) (hsmall:N'≤m^4) (hB:B≤N') (hl:l≤B) (hk:k≤B+1):
    (job B V l k weight a f x).DimBounds [1] (P_h2 S+V):=by
  subst N'
  have hN:N≤S^4:=hsmall.trans (Nat.pow_le_pow_left hm 4)
  exact job_dims (S^4) B V l k weight a f x hN (hB.trans hN) hl hk

def packetMajorant (X V:ℕ):ℕ:=RawScoreLoop.packetLimit (base X+V)+2

theorem job_wire_bound (X B V l k weight:ℕ) (a:Bool) (f:Fin N→ℕ) (x:Kind N)
    (hN:0<N) (hNX:N≤X) (hB:B≤X) (hf:∀ j,f j+l≤B) (hk:k≤B+1)
    (hV:width N B≤V) (hw:weight<2^V):
    ((job B V l k weight a f x).wire).length≤packetMajorant X V:=by
  have hl:l≤B:=by have h:=hf ⟨0,hN⟩;omega
  have hD:=job_dims X B V l k weight a f x hNX hB hl hk
  have hv:=valid_job B V l k weight a f x hN hf hk hV hw
  have hp:=packet_bound _ _ _ hD hv
  simp only [Job.wire,List.length_cons,packetMajorant]
  omega

def candidateMajorant (X V:ℕ):ℕ:=2*X+3+(X^2+X^3)*packetMajorant X V

theorem candidate_count (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    (candidateGenerated T k B l pre hR hr).length=R*r+R*R*r:=by
  simp [candidateGenerated,generatedJobs,count_first hR hr,count_pair hR hr]

theorem candidate_guard (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hf:∀ j,occurrenceCount pre j+l≤B):
    let v:=scaleWidth N B R r
    2*sumPos [1] (candidateGenerated T k B l pre hR hr)<2^v ∧
    2*sumNeg [1] (candidateGenerated T k B l pre hR hr)<2^v:=by
  intro v
  let U:=2*initialTwoKCount T k B
  let D:=initialTwoJCount T k B
  let A:=htwoAggregateWidth N B R r
  have H:=actualTwoCounts_bound T B k B (fun _=>0) (by simp)
  change D≤2^A ∧ initialTwoKCount T k B≤2^A at H
  have hU:U≤2^(A+1):=by rw [pow_succ];unfold U;omega
  have Hc:=actualTwoCounts_bound T l k B (occurrenceCount pre) hf
  change twoJCount (actualTwoRows T) l k (occurrenceCount pre)≤2^A ∧
    twoKCount (actualTwoPairs T) l k (occurrenceCount pre)≤2^A at Hc
  have hP:2^(A+1+A+1)<2^v:=by
    apply Nat.pow_lt_pow_right (by decide)
    unfold v scaleWidth htwoCompareWidth htwoWeightWidth A;omega
  have hg:=candidate_generated T k B l pre hR hr
  rw [hg.1,hg.2]
  constructor
  · have hh:=Nat.mul_le_mul hU Hc.1
    rw [←pow_add] at hh
    have h₂:=Nat.mul_le_mul_left 2 hh
    rw [show 2*2^(A+1+A)=2^(A+1+A+1) by rw [pow_succ];omega] at h₂
    exact h₂.trans_lt hP
  · have hh:=Nat.mul_le_mul H.1 Hc.2
    rw [←pow_add] at hh
    have h₂:=Nat.mul_le_mul_left 2 hh
    rw [show 2*2^(A+A)=2^(A+A+1) by rw [pow_succ];omega] at h₂
    exact h₂.trans_lt ((Nat.pow_le_pow_right (by decide) (by omega:A+A+1≤A+1+A+1)).trans_lt hP)

private theorem flat_job_bound (js:List Job) (L:ℕ) (h:∀ j∈js,j.wire.length≤L):
    (js.flatMap Job.wire).length≤js.length*L:=by
  induction js with
  | nil=>simp
  | cons j js ih=>
    have hj:=h j (by simp)
    have ht:=ih (fun j hj=>h j (by simp [hj]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem candidate_record_bound (X B l k i:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hB:B≤X) (hi:i≤X)
    (hf:∀ j,occurrenceCount pre j+l≤B) (hk:k≤B+1):
    (RawArgmax.Candidate.mk (List.replicate i false) (candidateGenerated T k B l pre hR hr)).wire.length≤
      candidateMajorant X (scaleWidth N B R r):=by
  let V:=scaleWidth N B R r
  let U:=2*initialTwoKCount T k B
  let D:=initialTwoJCount T k B
  let js:=candidateGenerated T k B l pre hR hr
  have hfit:=candidate_fit T k B l pre hR hr hf
  have hV:=scaleWidth_le N B R r
  have hJ : ∀ j∈js,j.wire.length≤packetMajorant X V :=by
    intro j hj
    change j∈generatedJobs false true B V l k U T pre hR hr++generatedJobs true false B V l k D T pre hR hr at hj
    rw [List.mem_append] at hj
    rcases hj with hj|hj
    · rw [generatedJobs,List.mem_reverse,List.mem_ofFn] at hj
      obtain ⟨n,rfl⟩:=hj
      exact job_wire_bound X B V l k U true _ _ hN hNX hB hf hk hV hfit.1
    · rw [generatedJobs,List.mem_reverse,List.mem_ofFn] at hj
      obtain ⟨n,rfl⟩:=hj
      exact job_wire_bound X B V l k D false _ _ hN hNX hB hf hk hV hfit.2.1
  have hblock:=flat_job_bound js (packetMajorant X V) hJ
  have hRR:=Nat.mul_le_mul hRX hRX
  have hcount:js.length≤X^2+X^3:=by
    rw [show js.length=R*r+R*R*r from candidate_count T k B l pre hR hr]
    have h₁:=Nat.mul_le_mul hRX hrX
    have h₂:=Nat.mul_le_mul hRR hrX
    nlinarith
  have hb:=hblock.trans (Nat.mul_le_mul_right _ hcount)
  change (true::(CoeffLoad.bitField (List.replicate i false).reverse++js.flatMap Job.wire++[false])).length≤_
  simp only [List.length_cons,List.length_append,List.length_nil,FieldPacket.bitField_length,List.length_reverse,List.length_replicate]
  change _≤2*X+3+(X^2+X^3)*packetMajorant X V
  omega

end SharpSparseBases.Algorithm.Binary.TwoWidthMajorant
