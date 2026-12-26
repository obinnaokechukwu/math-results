module
public import SharpSparseBases.AlgorithmMachineTwoAllTrialsClock

/-! Every actual raw direct trial is interpreted, in reverse source
order, with scratch rearmed after each. Exact record order and
bounded total runtime (one common polynomial bound, not recursive
growth in prior intermediate stack size). -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoAllTrials
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
local instance childEq3 : DecidableEq Child := inferInstance
local instance retireEq3 : DecidableEq TwoTrialRetire.Bank := inferInstance
local instance selfEq3 : DecidableEq Bank := inferInstance
abbrev Attempt:=ℕ×ℕ×ℕ
variable {N R r:ℕ}
def validAttempt (r X:ℕ) (z:Attempt):Prop:=
  0<z.2.1 ∧ z.2.1≤z.1 ∧ z.1≤r ∧ z.1≤X ∧ z.2.2≤X
def evaluate (T:TwoTable R r N) (z:Attempt):Option (TwoTrial R r N):=directSampleTrial T z.2.1 z.1 z.2.2
noncomputable def collect (T:TwoTable R r N) (zs:List Attempt) (queue:List Bool):List Bool:=
  zs.foldl (fun acc z=>match evaluate T z with | some tr=>trialRecord tr++acc | none=>acc) queue
theorem record_length (tr:TwoTrial R r N):(trialRecord tr).length=2*(R+N)+2:=by
  simp [trialRecord,FieldParse.wire,Bitmap.mask_length,List.length_append]
  omega

theorem run_all (X L:ℕ) (T:TwoTable R r N) (zs:List Attempt) (queue:List Bool)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X)
    (hv:∀ z∈zs,validAttempt r X z)
    (hL:queue.length+zs.length*(2*(R+N)+2)≤L):
    ∃ n≤zs.length*oneMax X L+2,Ticks (TM2.step machine) n
      (cfg (some .next) (ready T queue) (zs.flatMap TwoThresholdTriples.tripleRecord++[false]) [] [])
      (cfg none (ready T (collect T zs queue)) [] [] []):=by
  induction zs generalizing queue with
  | nil=>exact ⟨2,by simp,by simpa [collect] using finish_run (ready T queue)⟩
  | cons z zs ih=>
    obtain ⟨hk,hkb,hbr,hBX,htX⟩:=hv z (by simp)
    have hq:queue.length≤L:=by omega
    obtain ⟨tr,htr,n,hn,h⟩:=one X T z.2.1 z.1 z.2.2 (zs.flatMap TwoThresholdTriples.tripleRecord++[false])
      queue hR hr hN hk hkb hbr hNX hRX hrX hBX htX
    have hclock:oneClock X T z.2.1 z.1 z.2.2 queue≤oneMax X L:=
      one_clock_le X L T z.2.1 z.1 z.2.2 queue hR hr hNX hRX hrX hBX (hkb.trans hBX) htX hq
    let queue':=trialRecord tr++queue
    have hL':queue'.length+zs.length*(2*(R+N)+2)≤L:=by
      simp only [queue',List.length_append,record_length]
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at hL
      omega
    obtain ⟨m,hm,hm'⟩:=ih queue' (fun z hz=>hv z (by simp [hz])) hL'
    refine ⟨n+m,?_,?_⟩
    · simp only [List.length_cons,Nat.succ_mul];omega
    · have he:collect T (z::zs) queue=collect T zs queue':=by simp [collect,evaluate,htr,queue']
      rw [he]
      have hh:=ticks_join h hm'
      simpa [TwoThresholdTriples.tripleRecord,List.flatMap_cons,List.append_assoc,queue'] using hh

theorem collect_reverse (T:TwoTable R r N) (zs:List Attempt) (queue:List Bool):
    collect T zs queue=(zs.reverse.filterMap (evaluate T)).flatMap trialRecord++queue:=by
  induction zs generalizing queue with
  | nil=>rfl
  | cons z zs ih=>
    change collect T zs (match evaluate T z with | some tr=>trialRecord tr++queue | none=>queue)=_
    cases h:evaluate T z with
    | none=>rw [ih];simp [List.reverse_cons,List.filterMap_append,h]
    | some tr=>rw [ih];simp [List.reverse_cons,List.filterMap_append,h,List.append_assoc]

theorem attempts_valid (r X:ℕ) (hr:r≤X) (z:Attempt) (hz:z∈TwoThresholdTriples.directAttempts r):validAttempt r X z:=by
  rw [TwoThresholdTriples.directAttempts_eq] at hz
  obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp hz
  obtain ⟨k,hk,h⟩:=List.mem_flatMap.mp h
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp h
  simp only [List.mem_range] at hb hk ht
  change 0<k+2 ∧ k+2≤b+1 ∧ b+1≤r ∧ b+1≤X ∧ t+1≤X
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem flat_len_bound {A B:Type} (l:List A) (f:A→List B) (L:ℕ)
    (h:∀ x∈l,(f x).length≤L):(l.flatMap f).length≤l.length*L:=by
  induction l with
  | nil=>simp
  | cons x xs ih=>
    have h1:=h x (by simp)
    have h2:=ih (fun y hy=>h y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega
theorem attempts_count (r:ℕ):(TwoThresholdTriples.directAttempts r).length≤r^3:=by
  rw [TwoThresholdTriples.directAttempts_eq]
  have hf (b:ℕ) (hb:b<r):
      ((List.range b).flatMap fun k=>(List.range (k+2)).map (fun t=>(b+1,k+2,t+1))).length≤r*r:=by
    have h:=flat_len_bound (l:=List.range b) (f:=fun k=>(List.range (k+2)).map (fun t=>(b+1,k+2,t+1))) r (by
      intro k hk;have hk':k<b:=List.mem_range.mp hk;simp;omega)
    exact h.trans (by simp;gcongr)
  have h:=flat_len_bound (l:=List.range r) (f:=fun b=>((List.range b).flatMap fun k=>(List.range (k+2)).map fun t=>(b+1,k+2,t+1))) (r*r)
    (fun b hb=>hf b (List.mem_range.mp hb))
  simpa [pow_succ,Nat.mul_assoc] using h

def payload (tr:TwoTrial R r N):List Bool:=Bitmap.mask tr.box.rows++Bitmap.mask tr.box.last
theorem queue_records (trs:List (TwoTrial R r N)):
    trs.flatMap trialRecord++[false]=TrialList.queueWire (trs.map payload):=by
  induction trs with
  | nil=>rfl
  | cons tr trs ih=>simp [trialRecord,payload,TrialList.queueWire,List.append_assoc,ih]

def allClock (X:ℕ):ℕ:=X^3*oneMax X (1+X^3*(4*X+2))+2
theorem actual_all_direct (X:ℕ) (T:TwoTable R r N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X):
    ∃ n≤allClock X,Ticks (TM2.step machine) n
      (cfg (some .next) (ready T [false]) ((TwoThresholdTriples.directAttempts r).reverse.flatMap TwoThresholdTriples.tripleRecord++[false]) [] [])
      (cfg none (ready T (TrialList.queueWire ((directSampleTrials T).map payload))) [] [] []):=by
  let zs:=(TwoThresholdTriples.directAttempts r).reverse
  let L:=1+X^3*(4*X+2)
  have hlen:zs.length≤X^3:=by
    rw [show zs.length=(TwoThresholdTriples.directAttempts r).length from by simp [zs]]
    exact (attempts_count r).trans (by gcongr)
  have hL:[false].length+zs.length*(2*(R+N)+2)≤L:=by
    have hh:zs.length*(2*(R+N)+2)≤X^3*(4*X+2):=Nat.mul_le_mul hlen (by omega)
    simp [L];omega
  obtain ⟨n,hn,h⟩:=run_all X L T zs [false] hR hr hN hNX hRX hrX
    (by intro z hz;exact attempts_valid r X hrX z (by simpa [zs] using hz)) hL
  have he:collect T zs [false]=TrialList.queueWire ((directSampleTrials T).map payload):=by
    rw [collect_reverse]
    simp only [zs,List.reverse_reverse]
    rw [show (TwoThresholdTriples.directAttempts r).filterMap (evaluate T)=directSampleTrials T from TwoThresholdTriples.attempts_source T,queue_records]
  rw [he] at h
  refine ⟨n,?_,h⟩
  unfold allClock
  have hh:=Nat.mul_le_mul_right (oneMax X L) hlen
  change _≤X^3*oneMax X L+2
  omega

theorem actual_all_with_tail (X:ℕ) (T:TwoTable R r N) (queue:List Bool)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X):
    ∃ n≤X^3*oneMax X (queue.length+X^3*(4*X+2))+2,Ticks (TM2.step machine) n
      (cfg (some .next) (ready T queue) ((TwoThresholdTriples.directAttempts r).reverse.flatMap TwoThresholdTriples.tripleRecord++[false]) [] [])
      (cfg none (ready T ((directSampleTrials T).flatMap trialRecord++queue)) [] [] []):=by
  let zs:=(TwoThresholdTriples.directAttempts r).reverse
  let L:=queue.length+X^3*(4*X+2)
  have hlen:zs.length≤X^3:=by
    rw [show zs.length=(TwoThresholdTriples.directAttempts r).length from by simp [zs]]
    exact (attempts_count r).trans (by gcongr)
  have hL:queue.length+zs.length*(2*(R+N)+2)≤L:=by
    have hh:=Nat.mul_le_mul hlen (show 2*(R+N)+2≤4*X+2 from by omega)
    unfold L;omega
  obtain ⟨n,hn,h⟩:=run_all X L T zs queue hR hr hN hNX hRX hrX
    (by intro z hz;exact attempts_valid r X hrX z (by simpa [zs] using hz)) hL
  have he:collect T zs queue=(directSampleTrials T).flatMap trialRecord++queue:=by
    rw [collect_reverse]
    simp only [zs,List.reverse_reverse]
    rw [show (TwoThresholdTriples.directAttempts r).filterMap (evaluate T)=directSampleTrials T from TwoThresholdTriples.attempts_source T]
  rw [he] at h
  exact ⟨n,hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _),h⟩
end SharpSparseBases.Algorithm.Binary.TwoAllTrials
