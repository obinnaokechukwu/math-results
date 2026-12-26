module
public import SharpSparseBases.AlgorithmMachineGridNumericFrames
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridNumericGuard
open Turing ConditionalTM2 StackLinker
theorem caps_run {d:ℕ} (w globalN R r A v:ℕ) (b:Fin d→ℕ) (n:ℕ) (z:SampleT0Caps.Bank d→List Bool)
    (h:Ticks (TM2.step SampleT0Caps.machine) n (SampleT0Caps.input r A v (2^v) b) ⟨none,none,z⟩):
    Ticks (TM2.step machine) n (initial w globalN R r A v b)
      (cfg (some .guard) none z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (fun _=>[]) (fun _=>[])):=by
  apply liftExact (capsLayout d) Phase.caps (fun _=>.guard) SampleT0Caps.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
  · funext j;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | caps j=>exact False.elim (hj j rfl)
    | _=>rfl
def rawGuardNext {d:ℕ} (Q:ℕ):Phase d:=if Q=0 then .done false else .B bStart
theorem guard_run {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (N R zero one:List Bool) (Q:ℕ)
    (hQ:z (.child (SampleT0.quotaKey d))=List.replicate Q true):
    Ticks (TM2.step machine) 1 (cfg (some .guard) none z N R zero one (fun _=>[]) (fun _=>[]))
      (cfg (some (rawGuardNext Q)) none z N R zero one (fun _=>[]) (fun _=>[])):=by
  apply ticks_one
  have hh:frame z N R zero one (fun _=>[]) (fun _=>[]) (quota d)=List.replicate Q true:=hQ
  cases Q with
  | zero=>simp [TM2.step,TM2.stepAux,machine,cfg,rawGuardNext,hh]
  | succ Q=>
    simp [TM2.step,TM2.stepAux,machine,cfg,rawGuardNext,hh,List.replicate_succ]
def Binit (w globalN T:ℕ):GridBMachine.Bank→List Bool:=GridInitCommand.owners (GridBMachine.start w globalN T)
def Bfinal (d w globalN T:ℕ):GridBMachine.Bank→List Bool:=
  GridInitCommand.owners (GridBMachine.output (4*(d+2)) (GridPrep.sampleA d) w globalN T)
def RTfinal (w R T:ℕ):GridRT.Bank→List Bool:=(GridRT.output w R T).stk
theorem run_B {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (w globalN R T:ℕ)
    (hT:z (.child .T)=List.replicate T true) (n:ℕ)
    (h:Ticks (TM2.step (GridBMachine.machine (4*(d+2)) (GridPrep.sampleA d))) n
      (GridBMachine.cfg (some bStart) none (GridBMachine.start w globalN T))
      (GridBMachine.cfg none none (GridBMachine.output (4*(d+2)) (GridPrep.sampleA d) w globalN T))):
    Ticks (TM2.step machine) n
      (cfg (some (.B bStart)) none z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (fun _=>[]) (fun _=>[]))
      (cfg (some (.RT rtStart)) none z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (Bfinal d w globalN T) (fun _=>[])):=by
  have he:=b_blank_frame z w globalN T (List.replicate R false) (bits w 0) (bits w 1) (fun _=>[])
  unfold cfg;rw [he]
  apply liftExact (bLayout d) Phase.B (fun _=>.RT rtStart) (GridBMachine.machine (4*(d+2)) (GridPrep.sampleA d)) (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    apply b_project <;> first | rfl | exact hT.symm
  · apply b_project <;> first | rfl | exact hT.symm
  · intro j hj;exact b_frame_outside _ _ _ _ _ _ _ _ j hj
theorem run_RT {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (w globalN R T:ℕ)
    (hT:z (.child .T)=List.replicate T true) (n:ℕ)
    (h:Ticks (TM2.step GridRT.machine) n (GridRT.input w R T) (GridRT.output w R T)):
    Ticks (TM2.step machine) n
      (cfg (some (.RT rtStart)) none z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (Bfinal d w globalN T) (fun _=>[]))
      (cfg (some (.done true)) none z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (Bfinal d w globalN T) (RTfinal w R T)):=by
  have he:=rt_blank_frame z w R T (bits w globalN) (bits w 0) (bits w 1) (Bfinal d w globalN T)
  unfold cfg;rw [he]
  apply liftExact (rtLayout d) Phase.RT (fun _=>.done true) GridRT.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;apply rt_project <;> first | rfl | exact hT.symm
  · apply rt_project <;> first | rfl | exact hT.symm
  · intro j hj;exact rt_frame_outside _ _ _ _ _ _ _ _ j hj
theorem result_B {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (w globalN R T:ℕ):
    frame z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (Bfinal d w globalN T) (RTfinal w R T) Bword=
      bits w ((T/(2*ceilRoot (4*(d+2)) globalN))^(GridPrep.sampleA d)):=rfl
theorem result_RT {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (w globalN R T:ℕ):
    frame z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (Bfinal d w globalN T) (RTfinal w R T) RTword=bits w (R*T):=rfl
end SharpSparseBases.Algorithm.Binary.GridNumericGuard
