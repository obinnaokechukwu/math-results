module
public import SharpSparseBases.AlgorithmMachineTwoLibraryFanout
public import SharpSparseBases.AlgorithmMachineTwoSampleTrialTape

/-! Actual complete trial with physical dynamic template generation.
No prepared sample frame or arithmetic width-derived cap/queries
are provided: the fixed library machine computes them and fanout
copies them before actual conditional selection/greedy rows. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLibraryFanout
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoFrameLibrary TwoSampleRowSource TwoCountJobs
set_option maxRecDepth 20000
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 500000
variable {N R r:ℕ}
def recordOwner:Bank:=.inr (.inl (TwoSampleTrialMachine.emitSlot .out))
def initial (T:TwoTable R r N) (k B t:ℕ) (out:List Bool):Cfg:=
  cfg (some (.prep (TwoLibraryProgram.entry TwoLibrarySource.ops 0)))
    (TwoLibrarySource.input N R r B k t (TwoTableRead.tableWire (TwoTableRead.sourceRows T))
      (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)) out) (fun _=>[])
theorem trial_stage (lib:TwoLibraryOps.Bank→List Bool) (s u:Child→List Bool) (q:TwoSampleTrialMachine.Phase) (n:ℕ)
    (h:Ticks (TM2.step TwoSampleTrialMachine.machine) n ⟨some q,none,s⟩ ⟨none,none,u⟩):
    Ticks (TM2.step machine) (n+1) (cfg (some (.trial q)) lib s) (cfg none lib u):=by
  have hr:Related trialLayout Phase.trial (fun _=>.done) ⟨some q,none,s⟩ (cfg (some (.trial q)) lib s):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (s j).map id=s j;simp
  obtain ⟨v,hv,hp,hf⟩:=halt_to_next trialLayout Phase.trial (fun _=>.done)
      TwoSampleTrialMachine.machine machine (fun _=>rfl) h hr
  have he:v=owners lib u:=by
    funext j;cases j with
    | inl j=>exact hf (.inl j) (by intro k e;cases e)
    | inr j=>cases j with
      | inl j=>have hh:=congrFun hp j;change (v (.inr (.inl j))).map id=u j at hh;change v (.inr (.inl j))=u j;simpa using hh
      | inr j=>exact hf (.inr (.inr j)) (by intro k e;cases e)
  subst v
  exact ticks_join hv (ticks_one rfl)

theorem actual_trial (T:TwoTable R r N) (k B t:ℕ) (hR:0<R) (hr:0<r) (hN:0<N)
    (hk:0<k) (hkb:k≤B) (hbr:B≤r) (out:List Bool):
    ∃ trial:TwoTrial R r N,directSampleTrial T k B t=some trial ∧
      ∃ n z,Ticks (TM2.step machine) n (initial T k B t out) z ∧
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
  obtain ⟨p,_,lib,hp',hlib⟩:=TwoLibrarySource.actual N R r B k t tab I M out hB hK
  have hstage:=prep_stage (TwoLibrarySource.input N R r B k t tab I M out) lib p hp'
  have hfan:=fan_stage lib
  have hframe:(fun j=>lib (TwoLibraryOps.base (route (TwoFramePlanTrial.plan j))))=
      (TwoSampleTrialMachine.input T k B t hR hr out).stk:=by
    funext j
    rw [hlib,←TwoFrameLibrary.route_exact,←TwoFramePlanTrial.exact_input]
  rw [hframe] at hfan
  obtain ⟨tr,htr,n,u,ht,hout⟩:=TwoSampleTrialMachine.actual_trial T k B t hR hr hN hk hkb hbr out
  have htrial:=trial_stage lib _ u _ n ht
  refine ⟨tr,htr,p+(price lib+1)+(n+1),cfg none lib u,?_,rfl,rfl,hout,hlib⟩
  exact ticks_join (ticks_join hstage hfan) htrial
end SharpSparseBases.Algorithm.Binary.TwoLibraryFanout
