module
public import SharpSparseBases.AlgorithmMachineTwoResidualCandidatesSource
public import SharpSparseBases.AlgorithmMachineDirectPivotHostTape

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectAllQueue
open TwoSampleRowSource TwoDirectFeedback
variable {N r:ℕ}
theorem sample_count (T:TwoTable N r N):
    (sample T).length≤r^3:=by
  unfold sample
  rw [List.length_map,←TwoThresholdTriples.attempts_source T]
  exact (List.length_filterMap_le _ _).trans (TwoAllTrials.attempts_count r)
theorem pivot_count (T:TwoTable N r N):
    (pivot T).length≤N*N:=by
  unfold pivot
  simp only [List.length_map,List.length_reverse]
  rw [←PivotAttemptCycle.directJobs_exact T]
  exact (List.length_filterMap_le _ _).trans (by rw [PivotAttemptCycle.directJobs_length];gcongr;omega)
theorem single_count (T:TwoTable N r N) (x:Fin N):(single T x).length=r:=by simp [single,directSingleTrials]
theorem sample_length (T:TwoTable N r N):∀ b∈sample T,b.length=2*N:=by
  intro b hb
  obtain ⟨t,_,rfl⟩:=List.mem_map.mp hb
  simp [Bitmap.mask_length];omega
theorem pivot_length (T:TwoTable N r N):∀ b∈pivot T,b.length=2*N:=by
  intro b hb
  obtain ⟨t,_,rfl⟩:=List.mem_map.mp hb
  simp [Bitmap.mask_length];omega
theorem single_length (T:TwoTable N r N) (x:Fin N):∀ b∈single T x,b.length=2*N:=by
  intro b hb
  obtain ⟨t,_,rfl⟩:=List.mem_map.mp hb
  simp [Bitmap.mask_length];omega
theorem payload_length (xs:List (List Bool)) (K:ℕ) (h:∀ b∈xs,b.length=K):
    (CandidateQueueAppend.payload xs).length=xs.length*(2*K+2):=by
  induction xs with
  | nil=>simp [CandidateQueueAppend.payload]
  | cons b bs ih=>
    have h1:=h b (by simp)
    have h2:=ih (fun q hq=>h q (by simp [hq]))
    simp [CandidateQueueAppend.payload,h1,h2,FieldParse.wire]
    ring
def queueClock (X:ℕ):ℕ:=X^3*(14*X+11)+2+(2*(X^2*(4*X+2))+5)+(2*(X*(4*X+2))+5)+1
theorem queue_bound (X:ℕ) (T:TwoTable N r N) (x:Fin N) (hN:N≤X) (hr:r≤X):
    TwoDirectQueue.price (sample T) (pivot T) (single T x)≤queueClock X:=by
  have hS:((sample T).map (fun b=>7*b.length+11)).sum≤(sample T).length*(14*X+11):=by
    have h:∀ n∈(sample T).map (fun b=>7*b.length+11),n≤14*X+11:=by
      intro n hn
      obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hn
      rw [sample_length T b hb];omega
    simpa [nsmul_eq_mul] using List.sum_le_length_nsmul _ _ h
  have hS':((sample T).map (fun b=>7*b.length+11)).sum≤X^3*(14*X+11):=
    hS.trans (Nat.mul_le_mul_right _ ((sample_count T).trans (by gcongr)))
  have hp:(pivot T).length≤X^2:=(pivot_count T).trans (by rw [pow_two];gcongr)
  have hP:(CandidateQueueAppend.payload (pivot T)).length≤X^2*(4*X+2):=by
    rw [payload_length _ _ (pivot_length T)]
    exact Nat.mul_le_mul hp (by omega)
  have hL:(CandidateQueueAppend.payload (single T x)).length≤X*(4*X+2):=by
    rw [payload_length _ _ (single_length T x),single_count]
    exact Nat.mul_le_mul hr (by omega)
  unfold TwoDirectQueue.price queueClock
  omega
def clockMax (X w:ℕ):ℕ:=TwoDirectSampleFixed.clockMax X+1+DirectPivotHost.hostP X w+1+queueClock X+1
theorem clock_le (X w:ℕ) (T:TwoTable N r N) (x:Fin N) (hN:N≤X) (hr:r≤X):
    price X X w T x≤clockMax X w:=by
  have hp:=DirectPivotHost.host_bound T X w hN hr hN
  change DirectPivotHost.hostClock N N r w (TwoFixedRow.table T).length X≤_ at hp
  have hq:=queue_bound X T x hN hr
  unfold price clockMax;omega
end SharpSparseBases.Algorithm.Binary.TwoDirectAllQueue
