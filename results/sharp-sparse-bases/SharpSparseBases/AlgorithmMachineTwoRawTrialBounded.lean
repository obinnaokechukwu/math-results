module
public import SharpSparseBases.AlgorithmMachineTwoRawTrial
public import SharpSparseBases.AlgorithmMachineTwoLibraryTrialBounded

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoRawWidthAlias
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
variable {N R r:ℕ}
def clock (X:ℕ) (T:TwoTable R r N) (B t:ℕ) (out:List Bool):ℕ:=
  TwoWidthCircuit.clockBound X+TwoLibraryFanout.clock X T B t out+1
theorem actual_trial_bounded (X:ℕ) (T:TwoTable R r N) (k B t:ℕ) (hR:0<R) (hr:0<r) (hN:0<N)
    (hk:0<k) (hkb:k≤B) (hbr:B≤r) (out:List Bool)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X) (htX:t≤X):
    ∃ trial:TwoTrial R r N,directSampleTrial T k B t=some trial ∧
      ∃ n≤clock X T B t out,∃ z,Ticks (TM2.step machine) n (rawInput T k B t out) z ∧ z.l=none ∧ z.var=none ∧
      z.stk resultOwner=true::FieldParse.wire (Bitmap.mask trial.box.rows++Bitmap.mask trial.box.last)++out ∧
      (∀ j:TwoFrameLibrary.Base,z.stk (.inr (.inl (TwoLibraryOps.base j)))=
        TwoFrameLibrary.value N R r B k t (TwoTableRead.tableWire (TwoTableRead.sourceRows T))
          (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)) out j) ∧
      (∀ j:WBank,z.stk (.inl j)=
        (prepared N R r B k t (TwoTableRead.tableWire (TwoTableRead.sourceRows T))
          (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)) out).stk (.inl j)):=by
  let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
  let I:=DenseRowRead.dense (available T)
  let M:=DenseRowRead.markedDense (available T) (marks T)
  have hwidth:=width_stage N R r B k t tab I M out
  obtain ⟨trial,htr,n,hn,z,hz,hzl,hzv,hout,hlib⟩:=TwoLibraryFanout.actual_trial_bounded X T k B t hR hr hN hk hkb hbr out hNX hRX hrX hBX htX
  have hv:∀ j:Fin TwoWidthCircuit.S,TwoWidthCircuit.values N B R r j≤X+3:=by
    intro j;fin_cases j <;> simp [TwoWidthCircuit.values] <;> omega
  have hwb:UnaryHornerCircuit.priceFrom TwoWidthCircuit.gates 0 (TwoWidthCircuit.values N B R r)≤TwoWidthCircuit.clockBound X:=by
    simpa [TwoWidthCircuit.clockBound] using TwoWidthCircuit.price_bound TwoWidthCircuit.gates 0 (TwoWidthCircuit.values N B R r) (X+3) hv

  have hr':Related trialLayout Phase.trial (fun _=>.done) (TwoLibraryFanout.initial T k B t out)
      (prepared N R r B k t tab I M out):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((prepared N R r B k t tab I M out).stk (.inr j)).map id=(TwoLibraryFanout.initial T k B t out).stk j
    rw [List.map_id];rfl
  have hf:Ticks (TM2.step TwoLibraryFanout.machine) n (TwoLibraryFanout.initial T k B t out) ⟨none,none,z.stk⟩:=by
    rcases z with ⟨l,v,s⟩;simp_all
  obtain ⟨u,hu,hproj,hfr⟩:=halt_to_next trialLayout Phase.trial (fun _=>.done)
    TwoLibraryFanout.machine machine (fun _=>rfl) hf hr'
  have hh:Ticks (TM2.step machine) 1 ⟨some .done,none,u⟩ ⟨none,none,u⟩:=ticks_one rfl
  refine ⟨trial,htr,_,?_,_,ticks_join (ticks_join hwidth hu) hh,rfl,rfl,?_,?_,?_⟩
  · unfold clock;omega
  · have h:=congrFun hproj TwoLibraryFanout.recordOwner
    change (u resultOwner).map id=z.stk TwoLibraryFanout.recordOwner at h
    rw [List.map_id] at h
    exact h.trans hout
  · intro j
    have h:=congrFun hproj (.inl (TwoLibraryOps.base j))
    change (u (.inr (.inl (TwoLibraryOps.base j)))).map id=z.stk (.inl (TwoLibraryOps.base j)) at h
    rw [List.map_id] at h
    exact h.trans (hlib j)
  · intro j
    exact hfr (.inl j) (by intro q e;cases e)
end SharpSparseBases.Algorithm.Binary.TwoRawWidthAlias
