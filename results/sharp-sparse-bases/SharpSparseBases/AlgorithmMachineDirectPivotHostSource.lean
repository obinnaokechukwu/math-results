module
public import SharpSparseBases.AlgorithmMachineDirectPivotHostCycle
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectPivotHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm PivotAttemptCycle
variable {R r N:ℕ}

def inputBound (R N r w L:ℕ):ℕ:=R+N+r+w+L
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem input_bound (tab:List Bool) (R N r w:ℕ):
 Bounded (input tab R N r w).stk (inputBound R N r w tab.length):=by
 intro j
 cases j with
 | token k=>cases k with
   | field i k=>fin_cases i <;> cases k <;> simp [input,cfg,owners,dimensions,inputBound] <;> omega
 | request k=>cases k with
   | row k=>cases k with
     | packet a=>cases a <;> simp [input,cfg,owners,inputBound]
     | _=>simp [input,cfg,owners,inputBound]
   | _=>simp [input,cfg,owners,inputBound]
 | cycle k=>cases k with
   | static a=>cases a <;> simp [input,cfg,owners,inputBound]
   | _=>simp [input,cfg,owners,inputBound]
 | _=>simp [input,cfg,owners,inputBound] <;> omega

theorem source_params_frame (i:Fin 3):∀k,source i≠paramsSlot k:=by
 intro k h;cases k with
 | loop l=>cases l with
   | emit a=>cases a <;> cases h
   | odo a=>cases h
 | _=>cases h
theorem source_cycle_frame (i:Fin 3):∀k,source i≠cycleSlot k:=by
 intro k h;cases k with
 | static a=>cases a <;> cases h
 | _=>cases h
theorem table_params_frame:∀k,table≠paramsSlot k:=by
 intro k h;cases k with
 | loop l=>cases l with
   | emit a=>cases a <;> cases h
   | odo a=>cases h
 | _=>cases h
theorem table_cycle_frame:∀k,table≠cycleSlot k:=by
 intro k h;cases k with
 | static a=>cases a <;> cases h
 | _=>cases h
theorem width_params_frame:∀k,Bank.width≠paramsSlot k:=by
 intro k h;cases k with
 | loop l=>cases l with
   | emit a=>cases a <;> cases h
   | odo a=>cases h
 | _=>cases h
theorem width_cycle_frame:∀k,Bank.width≠cycleSlot k:=by
 intro k h;cases k with
 | static a=>cases a <;> cases h
 | _=>cases h

theorem afterReq_source (T:TwoTable R r N) (w:ℕ) (i:Fin 3):
 afterReq T w (source i)=dimensions R N r i:=by fin_cases i <;> rfl
theorem afterReq_table (T:TwoTable R r N) (w:ℕ):
 afterReq T w table=sourceTable T:=rfl
theorem afterReq_width (T:TwoTable R r N) (w:ℕ):
 afterReq T w .width=List.replicate w false:=rfl

theorem drained_owners (s:Store) (tab:List Bool) (R N r w:ℕ) (out:List Bool)
 (hs:∀i,s (source i)=dimensions R N r i) (ht:s table=tab)
 (hw:s .width=List.replicate w false) (hq:s queue=out):
 (fun k=>if keep k then s k else [])=owners tab R N r w out:=by
 funext j
 cases j with
 | token k=>cases k with
   | field i k=>cases k <;> first | exact hs i | rfl
 | request k=>cases k with
   | row k=>cases k with
     | packet a=>cases a <;> first | exact ht | rfl
     | _=>rfl
   | _=>rfl
 | cycle k=>cases k with
   | static a=>cases a <;> first | exact hq | rfl
   | _=>rfl
 | width=>exact hw
 | _=>rfl

def preDrainClock (R N r w L P:ℕ):ℕ:=
 prepClock R N r w+DirectRequestLoop.clock R r N L+paramClock R N P+
 compactClock 0 P w (DirectRequestLoop.requestSize P)
def hostClock (R N r w L P:ℕ):ℕ:=
 preDrainClock R N r w L P+Fintype.card Bank*(inputBound R N r w L+preDrainClock R N r w L P*4+1)+2
set_option maxHeartbeats 4000000 in
theorem encoded_source (T:TwoTable R r N) (S P w:ℕ)
 (hw:AxisCompactWidth.pivotWidth 0 S P≤w) (hwpos:0<w) (hP:P<2^w)
 (hR:R≤P) (hr:r≤P) (hN:N≤P) (hRpos:0<R) (hNpos:0<N):
 ∃n≤hostClock R N r w (sourceTable T).length P,Ticks (TM2.step machine) n
 (input (sourceTable T) R N r w) (output (sourceTable T) R N r w (expected T)):=by
 let tab:=sourceTable T
 have h1:=readyRun tab R N r w hwpos
 obtain ⟨n2,hn2,h2⟩:=requestRun T w
 obtain ⟨n3,hn3,s3,h3,hp,hcap,hf⟩:=paramsRun (afterReq T w) R N P hRpos hR (params_project T w)
 obtain ⟨n4,hn4,s4,h4,hq,hF⟩:=cycleRun T S P w hw hwpos hP hR hr hN hRpos hNpos s3
  (cycle_project T w s3 hp hcap hf)
 have hRun:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
 let t:=prepClock R N r w+n2+n3+n4
 have ht:t≤preDrainClock R N r w tab.length P:=by
   unfold t preDrainClock
   change n2≤DirectRequestLoop.clock R r N tab.length at hn2
   omega
 have hsrc:∀i,s4 (source i)=dimensions R N r i:=fun i=>
   (hF _ (source_cycle_frame i)).trans ((hf _ (source_params_frame i)).trans (afterReq_source T w i))
 have htab:s4 table=tab:=(hF _ table_cycle_frame).trans ((hf _ table_params_frame).trans (afterReq_table T w))
 have hwidth:s4 .width=List.replicate w false:=(hF _ width_cycle_frame).trans ((hf _ width_params_frame).trans (afterReq_width T w))
 obtain ⟨n5,hn5,z,h5,hzl,hzv,hzs⟩:=FiniteDrain.actual_clear_after keep machine
   (input tab R N r w) (cfg (some (.drain (FiniteDrain.start DrainCount))) none s4)
    t (inputBound R N r w tab.length) 4 hRun (input_bound tab R N r w) stack_calls
 have he:z.stk=owners tab R N r w (expected T):=
   (funext hzs).trans (drained_owners s4 tab R N r w (expected T) hsrc htab hwidth hq)
 have hz:z=FiniteDrain.cfg none none (owners tab R N r w (expected T)):=by
   cases z;simp_all [FiniteDrain.cfg]
 rw [hz] at h5
 let e:Layout Alphabet Alphabet:=⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
 obtain ⟨u,hu,p,_⟩:=childRun e Phase.drain (fun _=>.done) (FiniteDrain.machine (FiniteDrain.scratchSlots keep)) (fun _=>rfl) h5
   (fun _=>rfl) (by intro j;rfl)
 have eu:u=owners tab R N r w (expected T):=funext p
 rw [eu] at hu
 have hlast:Ticks (TM2.step machine) 1 (cfg (some .done) none (owners tab R N r w (expected T))) (output tab R N r w (expected T)):=ticks_one rfl
 have H:=ticks_join (ticks_join hRun hu) hlast
 refine ⟨_,?_,H⟩
 have hDrain:=Nat.mul_le_mul_left (Fintype.card Bank) (show inputBound R N r w tab.length+t*4+1≤
    inputBound R N r w tab.length+preDrainClock R N r w tab.length P*4+1 by omega)
 change t+n5+1≤preDrainClock R N r w tab.length P+Fintype.card Bank*(inputBound R N r w tab.length+preDrainClock R N r w tab.length P*4+1)+2
 omega

end SharpSparseBases.Algorithm.Binary.DirectPivotHost
