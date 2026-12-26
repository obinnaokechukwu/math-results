module
public import SharpSparseBases.AlgorithmMachineTwoAllTrialsParam

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoAllTrials
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option linter.unusedSimpArgs false
local instance childEq' : DecidableEq Child := inferInstance
local instance retireEq' : DecidableEq TwoTrialRetire.Bank := inferInstance
local instance selfEq' : DecidableEq Bank := inferInstance
variable {N R r:ℕ}
theorem parse_run (T:TwoTable R r N) (k B t:ℕ) (stream queue:List Bool):
    Ticks (TM2.step machine) (3*(B+k+t)+8)
      (cfg (some (.parse .head)) (ready T queue) (TwoThresholdTriples.record B k t++stream) [] [])
      (cfg (some trialStart) (TwoRawWidthAlias.rawInput T k B t queue).stk stream [] []):=by
  let old:=ready T queue
  let new:Child→List Bool:=(TwoRawWidthAlias.rawInput T k B t queue).stk
  have h:=TwoAttemptRead.encoded B k t stream
  have hr:Related parseLayout Phase.parse (fun _=>trialStart)
      (TwoAttemptRead.cfg (some .head) none (TwoThresholdTriples.record B k t++stream) [] (fun _=>[]))
      (cfg (some (.parse .head)) old (TwoThresholdTriples.record B k t++stream) [] []):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    cases j with
    | stream | count=>simp [project,parseLayout,parseSlot,cfg,owners,streamOwner,countOwner,TwoAttemptRead.cfg,TwoAttemptRead.owners]
    | out i=>fin_cases i <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next parseLayout Phase.parse (fun _=>trialStart)
      TwoAttemptRead.machine machine (fun _=>rfl) h hr
  have e:u=owners new stream [] []:=by
    funext j
    by_cases hj:∃ k,j=parseSlot k
    · obtain ⟨q,rfl⟩:=hj
      have h:=congrFun hp q
      change (u (parseSlot q)).map id=TwoAttemptRead.owners stream [] ![List.replicate B false,List.replicate k false,List.replicate t false] q at h
      rw [List.map_id] at h
      cases q with
      | stream=>exact h
      | count=>exact h
      | out i=>fin_cases i <;> exact h
    · have h:=hf j (fun k e=>hj ⟨k,e⟩)
      rw [h]
      cases j with
      | inr b=>
        cases b with
        | false=>exact (hj ⟨.stream,rfl⟩).elim
        | true=>exact (hj ⟨.count,rfl⟩).elim
      | inl j=>cases j with
        | inr _=>rfl
        | inl j=>
          have h0:j≠param 0:=fun e=>hj ⟨.out 0,congrArg childSlot e⟩
          have h1:j≠param 1:=fun e=>hj ⟨.out 1,congrArg childSlot e⟩
          have h2:j≠param 2:=fun e=>hj ⟨.out 2,congrArg childSlot e⟩
          change old j=new j
          rw [show new=(TwoRawWidthAlias.rawInput T k B t queue).stk from rfl,input_param T k B t queue,
            Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h0]
  subst u;exact hu

theorem trial_run (T:TwoTable R r N) (k B t:ℕ) (stream queue:List Bool) (n:ℕ) (z:TwoRawWidthAlias.Cfg)
    (h:Ticks (TM2.step TwoRawWidthAlias.machine) n (TwoRawWidthAlias.rawInput T k B t queue) z)
    (hz:z.l=none) (hv:z.var=none):
    Ticks (TM2.step machine) n
      (cfg (some trialStart) (TwoRawWidthAlias.rawInput T k B t queue).stk stream [] [])
      (cfg (some (.retire (.drain (FiniteDrain.start TwoTrialRetire.D)))) z.stk stream [] []):=by
  have h':Ticks (TM2.step TwoRawWidthAlias.machine) n (TwoRawWidthAlias.rawInput T k B t queue) ⟨none,none,z.stk⟩:=by
    cases z;simp_all
  have hr:Related trialLayout Phase.trial (fun _=>.retire (.drain (FiniteDrain.start TwoTrialRetire.D)))
    (TwoRawWidthAlias.rawInput T k B t queue) (cfg (some trialStart) (TwoRawWidthAlias.rawInput T k B t queue).stk stream [] []):=by
      refine ⟨rfl,rfl,?_⟩;funext j;change (((TwoRawWidthAlias.rawInput T k B t queue).stk j)).map id=_;simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next trialLayout Phase.trial (fun _=>.retire (.drain (FiniteDrain.start TwoTrialRetire.D)))
    TwoRawWidthAlias.machine machine (fun _=>rfl) h' hr
  have e:u=owners z.stk stream [] []:=by
    funext j;cases j with
    | inr b=>rw [hf (.inr b) (by intro k e;change Sum.inr b=childSlot k at e;cases e)];cases b <;> rfl
    | inl j=>cases j with
      | inr j=>exact hf (.inl (.inr j)) (by intro k e;change Sum.inl (Sum.inr j)=childSlot k at e;cases e)
      | inl j=>have h:=congrFun hp j;change (u (childSlot j)).map id=z.stk j at h;change u (childSlot j)=z.stk j;simpa using h
  subst u;exact hu

theorem retire_run (g:Child→List Bool) (stream:List Bool) (U:ℕ) (hU:∀ j,(g j).length≤U):
    ∃ n≤Fintype.card Child*(U+1)+2*U+6,Ticks (TM2.step machine) n
      (cfg (some (.retire (.drain (FiniteDrain.start TwoTrialRetire.D)))) g stream [] [])
      (cfg (some .next) (TwoTrialRetire.output g) stream [] []):=by
  obtain ⟨n,hn,h⟩:=TwoTrialRetire.encoded g U hU
  have hr:Related retireLayout Phase.retire (fun _=>.next)
      (TwoTrialRetire.cfg (some (.drain (FiniteDrain.start TwoTrialRetire.D))) g [])
      (cfg (some (.retire (.drain (FiniteDrain.start TwoTrialRetire.D)))) g stream [] []):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((owners g stream [] [] (.inl j))).map id=TwoTrialRetire.owners g [] j
    rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next retireLayout Phase.retire (fun _=>.next)
      TwoTrialRetire.machine machine (fun _=>rfl) h hr
  have e:u=owners (TwoTrialRetire.output g) stream [] []:=by
    funext j;cases j with
    | inr b=>cases b <;> exact hf _ (by intro k e;cases e)
    | inl j=>cases j with
      | inl j=>have h:=congrFun hp (.inl j);change (u (.inl (.inl j))).map id=TwoTrialRetire.output g j at h;change u (.inl (.inl j))=TwoTrialRetire.output g j;simpa using h
      | inr j=>have h:=congrFun hp (.inr j);change (u (.inl (.inr j))).map id=[] at h;change u (.inl (.inr j))=[];simpa using h
  subst u;exact ⟨n,hn,hu⟩
end SharpSparseBases.Algorithm.Binary.TwoAllTrials
