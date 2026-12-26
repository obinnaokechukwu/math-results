module
public import SharpSparseBases.AlgorithmMachineTwoLibraryFanoutBound

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLibraryFanout
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoFrameLibrary TwoSampleRowSource TwoCountJobs
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
variable {N R r:ℕ}
def clock (X:ℕ) (T:TwoTable R r N) (B t:ℕ) (out:List Bool):ℕ:=
  let V:=TwoScoreSource.scaleWidth N B R r
  let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
  let I:=DenseRowRead.dense (available T)
  let M:=DenseRowRead.markedDense (available T) (marks T)
  TwoLibrarySource.clockBound X V+D*(2*wordBound X V tab I M out+4)+TwoSampleTrialMachine.trialClock X B t T+3
theorem actual_trial_bounded (X:ℕ) (T:TwoTable R r N) (k B t:ℕ) (hR:0<R) (hr:0<r) (hN:0<N)
    (hk:0<k) (hkb:k≤B) (hbr:B≤r) (out:List Bool)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X) (htX:t≤X):
    ∃ trial:TwoTrial R r N,directSampleTrial T k B t=some trial ∧
      ∃ n≤clock X T B t out,∃ z,Ticks (TM2.step machine) n (initial T k B t out) z ∧
      z.l=none ∧ z.var=none ∧
      z.stk recordOwner=true::FieldParse.wire (Bitmap.mask trial.box.rows++Bitmap.mask trial.box.last)++out ∧
      (∀ j:Base,z.stk (.inl (TwoLibraryOps.base j))=
        TwoFrameLibrary.value N R r B k t (TwoTableRead.tableWire (TwoTableRead.sourceRows T))
          (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)) out j):=by
  let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
  let I:=DenseRowRead.dense (available T)
  let M:=DenseRowRead.markedDense (available T) (marks T)
  have hW:=width_fit N B hN
  have hp:=pow_two_ge_succ (width N B)
  have hB:B<2^width N B:=by omega
  have hK:k-1<2^width N B:=by omega
  obtain ⟨p,hpb,lib,hp',hlib⟩:=TwoLibrarySource.actual N R r B k t tab I M out hB hK
  have hstage:=prep_stage (TwoLibrarySource.input N R r B k t tab I M out) lib p hp'
  have hfan:=fan_stage lib
  have hframe:(fun j=>lib (TwoLibraryOps.base (route (TwoFramePlanTrial.plan j))))=
      (TwoSampleTrialMachine.input T k B t hR hr out).stk:=by
    funext j
    rw [hlib,←TwoFrameLibrary.route_exact,←TwoFramePlanTrial.exact_input]
  rw [hframe] at hfan
  obtain ⟨tr,htr,n,hn,u,ht,hout⟩:=TwoSampleTrialMachine.actual_trial_bounded X T k B t hR hr hN hk hkb hbr out hNX hRX hrX hBX
  have hpb':p≤TwoLibrarySource.clockBound X (TwoScoreSource.scaleWidth N B R r):=
    hpb.trans (TwoLibrarySource.steps_bound N R r B k t X tab I M out hRX hrX hBX (hkb.trans hBX))
  have hfanB:=price_bound lib (wordBound X (TwoScoreSource.scaleWidth N B R r) tab I M out) (by
    intro j;rw [hlib];exact word_bound N R r B k t X tab I M out hNX hRX hrX hBX (hkb.trans hBX) htX j)

  have htrial:=trial_stage lib _ u _ n ht
  refine ⟨tr,htr,p+(price lib+1)+(n+1),?_,cfg none lib u,?_,rfl,rfl,hout,hlib⟩
  · change p+(price lib+1)+(n+1)≤TwoLibrarySource.clockBound X (TwoScoreSource.scaleWidth N B R r)+D*(2*wordBound X (TwoScoreSource.scaleWidth N B R r) tab I M out+4)+TwoSampleTrialMachine.trialClock X B t T+3
    omega
  · exact ticks_join (ticks_join hstage hfan) htrial
end SharpSparseBases.Algorithm.Binary.TwoLibraryFanout
