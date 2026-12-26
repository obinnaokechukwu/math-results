module
public import SharpSparseBases.AlgorithmMachineGridRootMachine
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRootMachine
open Turing ConditionalTM2 StackLinker
theorem copy_run (k:ℕ) (p:Bool) (s:Host→List Bool) (h:s (copyCmd p).dst=[]):
    ∃ t≤2*(s (.inr .one)).length+5,Ticks (TM2.step (machine k)) t
      ⟨some (.copy p (.copy .take)),none,GridInitCommand.owners s⟩
      ⟨some (copyNext p),none,GridInitCommand.owners (Function.update s (copyCmd p).dst (s (.inr .one)))⟩:=by
  obtain ⟨t,ht,hc⟩:=GridInitCommand.encoded (copyCmd p) s none h (by intro e;cases e)
  refine ⟨t,ht,?_⟩
  apply liftExact k copyLayout (Phase.copy p) (fun _=>copyNext p) (GridInitCommand.machine (copyCmd p)) (fun _=>rfl) hc
  · refine ⟨rfl,rfl,?_⟩;funext j;change (GridInitCommand.owners s j).map id=_;simp [GridInitCommand.cfg]
  · funext j;change (GridInitCommand.owners (Function.update s (copyCmd p).dst (s (.inr .one))) j).map id=_;simp [copyCmd,GridInitCommand.value]
  · intro j hj;exact False.elim (hj j rfl)
theorem initial_copy (k w N:ℕ):
    ∃ t≤2*w+5,Ticks (TM2.step (machine k)) t
      (cfg (some (.copy false (.copy .take))) none (bits w N) (bits w 1) [] [] [] [])
      (cfg (some (.copy true (.copy .take))) none (bits w N) (bits w 1) (bits w 1) [] [] []) :=by
  obtain ⟨t,ht,h⟩:=copy_run k false (words (bits w N) (bits w 1) [] [] [] []) rfl
  refine ⟨t,by simpa [words,bits_length] using ht,?_⟩
  have e:Function.update (words (bits w N) (bits w 1) [] [] [] []) factor (bits w 1)=words (bits w N) (bits w 1) (bits w 1) [] [] []:=by
    funext j;cases j with
    | inl j=>cases j with
      | inl j=>cases j <;> rfl
      | inr j=>cases j <;> rfl
    | inr j=>cases j <;> rfl
  simpa only [copyNext,copyCmd,Bool.false_eq_true,ite_false,words,e,cfg] using h
theorem power_copy (k w N x:ℕ):
    ∃ t≤2*w+5,Ticks (TM2.step (machine k)) t
      (cfg (some (.copy true (.copy .take))) none (bits w N) (bits w 1) (bits w x) [] [] [])
      (cfg (some .tokens) none (bits w N) (bits w 1) (bits w x) (bits w 1) [] []):=by
  obtain ⟨t,ht,h⟩:=copy_run k true (words (bits w N) (bits w 1) (bits w x) [] [] []) rfl
  refine ⟨t,by simpa [words,bits_length] using ht,?_⟩
  have e:Function.update (words (bits w N) (bits w 1) (bits w x) [] [] []) pow (bits w 1)=words (bits w N) (bits w 1) (bits w x) (bits w 1) [] []:=by
    funext j;cases j with
    | inl j=>cases j with
      | inl j=>cases j <;> rfl
      | inr j=>cases j <;> rfl
    | inr j=>cases j <;> rfl
  simpa only [copyNext,copyCmd,ite_true,words,e,cfg] using h
theorem pushCount_aux (k:ℕ) (s:Bank→List Bool):
    TM2.stepAux (pushCount k (.goto fun _=>.power .initial)) (none:Reg) s=
      TM2.stepAux (.goto fun _=>.power .initial) (none:Reg)
        (Function.update s count (List.replicate k false++s count)):=by
  induction k generalizing s with
  | zero=>simp [pushCount,Function.update_eq_self]
  | succ k ih=>
    simp only [pushCount,TM2.stepAux.eq_1]
    rw [ih]
    congr 1
    funext j;by_cases h:j=count
    · subst j;simp [List.replicate_succ',List.append_assoc]
    · simp [Function.update_of_ne h]
theorem prepare_count (k w N x:ℕ):
    Ticks (TM2.step (machine k)) 1
      (cfg (some .tokens) none (bits w N) (bits w 1) (bits w x) (bits w 1) [] [])
      (cfg (some (.power .initial)) none (bits w N) (bits w 1) (bits w x) (bits w 1) (List.replicate k false) []):=by
  apply ticks_one
  simp only [TM2.step.eq_2,machine,cfg,pushCount_aux,TM2.stepAux]
  congr 2
  funext j
  cases j with
  | inr j=>cases j;rfl
  | inl j=>cases j with
    | inr j=>cases j <;> rfl
    | inl j=>cases j with
      | inl j=>cases j <;> rfl
      | inr j=>cases j <;> simp [count,GridInitCommand.owners,words,FixedPower.owners,FixedPower.count]
theorem power_run (k w N x:ℕ) (hx:x<2^w) (h1:1<2^w) (hf:x^k<2^w):
    ∃ t≤FixedPower.clock w k,Ticks (TM2.step (machine k)) t
      (cfg (some (.power .initial)) none (bits w N) (bits w 1) (bits w x) (bits w 1) (List.replicate k false) [])
      (cfg (some (.compare (.left false))) none (bits w N) (bits w 1) (bits w x) (bits w (x^k)) [] []):=by
  obtain ⟨t,ht,h⟩:=FixedPower.encoded_pure_power w x k hx h1 hf
  refine ⟨t,ht,?_⟩
  apply liftExact k powerLayout Phase.power (fun _=>.compare (.left false)) FixedPower.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
  · funext j;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | inr j=>rfl
    | inl j=>cases j with
      | inr j=>cases j <;> rfl
      | inl j=>exact False.elim (hj j rfl)
theorem compare_run (k w N x:ℕ) (hN:N<2^w) (hx:x^k<2^w):
    Ticks (TM2.step (machine k)) (4*w+4)
      (cfg (some (.compare (.left false))) none (bits w N) (bits w 1) (bits w x) (bits w (x^k)) [] [])
      (cfg (some (.retire (decide (N≤x^k)))) (some (decide (N≤x^k))) (bits w N) (bits w 1) (bits w x) (bits w (x^k)) [] []):=by
  have h:=WordCompare.encoded_compare w (x^k) N hx hN
  apply liftExact k cmpLayout Phase.compare (fun r=>.retire (r.getD false)) WordCompare.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,cmpLayout,cmpSlot,words,GridInitCommand.owners,WordCompare.cfg,WordCompare.owners,pow,FixedPower.result,FixedPower.owners]
  · funext j;cases j <;> simp [project,cmpLayout,cmpSlot,words,GridInitCommand.owners,WordCompare.owners,pow,FixedPower.result,FixedPower.owners]
  · intro j hj;rfl
end SharpSparseBases.Algorithm.Binary.GridRootMachine
