module
public import SharpSparseBases.AlgorithmMachineTwoAllTrialsStages

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoAllTrials
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
local instance childEq'' : DecidableEq Child := inferInstance
local instance retireEq'' : DecidableEq TwoTrialRetire.Bank := inferInstance
local instance selfEq'' : DecidableEq Bank := inferInstance
variable {N R r:ℕ}
def trialRecord (trial:TwoTrial R r N):List Bool:=
  true::FieldParse.wire (Bitmap.mask trial.box.rows++Bitmap.mask trial.box.last)
def occupancy (X:ℕ) (T:TwoTable R r N) (B t:ℕ) (queue:List Bool):ℕ:=
  TwoRawWidthAlias.inputBound X T queue+5*TwoRawWidthAlias.clock X T B t queue
def oneClock (X:ℕ) (T:TwoTable R r N) (k B t:ℕ) (queue:List Bool):ℕ:=
  1+(3*(B+k+t)+8)+TwoRawWidthAlias.clock X T B t queue+
    Fintype.card Child*(occupancy X T B t queue+1)+2*occupancy X T B t queue+6

theorem one (X:ℕ) (T:TwoTable R r N) (k B t:ℕ) (stream queue:List Bool)
    (hR:0<R) (hr:0<r) (hN:0<N) (hk:0<k) (hkb:k≤B) (hbr:B≤r)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X) (htX:t≤X):
    ∃ trial:TwoTrial R r N,directSampleTrial T k B t=some trial ∧
      ∃ n≤oneClock X T k B t queue,Ticks (TM2.step machine) n
        (cfg (some .next) (ready T queue) (TwoThresholdTriples.record B k t++stream) [] [])
        (cfg (some .next) (ready T (trialRecord trial++queue)) stream [] []):=by
  have hnext:=next_run (ready T queue) (FieldParse.wire (TwoThresholdTriples.tok B)++
      FieldParse.wire (TwoThresholdTriples.tok k)++FieldParse.wire (TwoThresholdTriples.tok t)++stream)
  have hparse:=parse_run T k B t stream queue
  have hnext':Ticks (TM2.step machine) 1
        (cfg (some .next) (ready T queue) (TwoThresholdTriples.record B k t++stream) [] [])
        (cfg (some (.parse .head)) (ready T queue) (TwoThresholdTriples.record B k t++stream) [] []):=by
    simpa [TwoThresholdTriples.record,List.append_assoc] using hnext
  obtain ⟨trial,htrial,n,hn,z,hraw,hz,hvar,hout,hlib,hw⟩:=
    TwoRawWidthAlias.actual_trial_bounded X T k B t hR hr hN hk hkb hbr queue hNX hRX hrX hBX htX
  have hrun:=trial_run T k B t stream queue n z hraw hz hvar
  have hU:∀ j:Child,(z.stk j).length≤occupancy X T B t queue:=by
    have hin:=TwoRawWidthAlias.input_bound X T k B t queue hNX hRX hrX (hkb.trans hBX) hBX htX
    have h:=CountedStackCompiler.run_bound TwoRawWidthAlias.machine hraw (TwoRawWidthAlias.inputBound X T queue) 5 hin TwoRawWidthAlias.calls
    intro j
    exact (h j).trans (by unfold occupancy;omega)
  obtain ⟨m,hm,hret⟩:=retire_run z.stk stream (occupancy X T B t queue) hU
  have hreset:=TwoTrialRetire.reset_exact T k B t queue (trialRecord trial++queue) z.stk (by simpa [trialRecord] using hout) hlib hw
  rw [hreset] at hret
  refine ⟨trial,htrial,1+(3*(B+k+t)+8)+n+m,?_,?_⟩
  · unfold oneClock;omega
  · exact ticks_join (ticks_join (ticks_join hnext' hparse) hrun) hret
end SharpSparseBases.Algorithm.Binary.TwoAllTrials
