module
public import SharpSparseBases.AlgorithmMachineTwoRawWidthAlias
public import SharpSparseBases.AlgorithmMachineTwoLibraryTrial

/-! Actual single direct trial from raw original table/marks and unary
parameters, with genuine width, cap/query, score, selection and
threshold row-cover physical operations. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoRawWidthAlias
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
def resultOwner:Bank:=.inr TwoLibraryFanout.recordOwner
variable {N R r:ℕ}
def rawInput (T:TwoTable R r N) (k B t:ℕ) (out:List Bool):Cfg:=
  input N R r B k t (TwoTableRead.tableWire (TwoTableRead.sourceRows T))
    (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)) out
theorem actual_trial (T:TwoTable R r N) (k B t:ℕ) (hR:0<R) (hr:0<r) (hN:0<N)
    (hk:0<k) (hkb:k≤B) (hbr:B≤r) (out:List Bool):
    ∃ trial:TwoTrial R r N,directSampleTrial T k B t=some trial ∧
      ∃ n z,Ticks (TM2.step machine) n (rawInput T k B t out) z ∧ z.l=none ∧ z.var=none ∧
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
  obtain ⟨trial,htr,n,z,hz,hzl,hzv,hout,hlib⟩:=TwoLibraryFanout.actual_trial T k B t hR hr hN hk hkb hbr out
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
  refine ⟨trial,htr,_,_,ticks_join (ticks_join hwidth hu) hh,rfl,rfl,?_,?_,?_⟩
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
