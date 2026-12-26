module
public import SharpSparseBases.AlgorithmMachineGridRootTrace
public import SharpSparseBases.AlgorithmMachineGridRootSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRootMachine
open Turing ConditionalTM2 StackLinker
def retireNext (ok:Bool):Phase:=if ok then .done else .increment .next
def retireInc (ok:Bool):List Bool:=if ok then [] else [false]
theorem retire_run (k:ℕ) (n one x p:List Bool) (ok:Bool) (r:Reg):
    Ticks (TM2.step (machine k)) (p.length+1)
      (cfg (some (.retire ok)) r n one x p [] [])
      (cfg (some (retireNext ok)) none n one x [] [] (retireInc ok)):=by
  induction p generalizing r with
  | nil=>
    apply ticks_one;cases ok <;> simp [TM2.step,TM2.stepAux,machine,cfg,words,GridInitCommand.owners,pow,retireNext,retireInc,FixedPower.owners,FixedPower.result]
    funext j;cases j with
      | inr j=>rfl
      | inl j=>cases j with
        | inr j=>cases j <;> rfl
        | inl j=>cases j with
          | inl j=>cases j <;> rfl
          | inr j=>cases j <;> rfl
  | cons b p ih=>
    have hs:TM2.step (machine k) (cfg (some (.retire ok)) r n one x (b::p) [] [])=
      some (cfg (some (.retire ok)) (some b) n one x p [] []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,GridInitCommand.owners,words,pow,FixedPower.owners,FixedPower.result]
      funext j;cases j with
      | inr j=>rfl
      | inl j=>cases j with
        | inr j=>cases j <;> rfl
        | inl j=>cases j with
          | inl j=>cases j <;> rfl
          | inr j=>cases j <;> rfl
    exact Ticks.cons hs (ih (some b))
theorem increment_run (k w N x:ℕ) (h:x+1<2^w):
    Ticks (TM2.step (machine k)) (2*w+5)
      (cfg (some (.increment .next)) none (bits w N) (bits w 1) (bits w x) [] [] [false])
      (cfg (some (.copy true (.copy .take))) none (bits w N) (bits w 1) (bits w (x+1)) [] [] []):=by
  have hc:=UnaryBinary.convert_run w x [false] none (by simpa using h)
  simp only [List.length_cons,List.length_nil,zero_add,one_mul] at hc
  apply liftExact k incLayout Phase.increment (fun _=>.copy true (.copy .take)) UnaryBinary.machine (fun _=>rfl) hc
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,incLayout,incSlot,words,GridInitCommand.owners,factor,FixedPower.owners,UnaryBinary.cfg,UnaryBinary.owners]
  · funext j;cases j <;> simp [project,incLayout,incSlot,words,GridInitCommand.owners,factor,FixedPower.owners,UnaryBinary.owners]
  · intro j hj
    cases j with
    | inr j=>rfl
    | inl j=>cases j with
      | inr j=>cases j <;> first | rfl | exact False.elim (hj .count rfl)
      | inl j=>cases j with
        | inr j=>cases j <;> rfl
        | inl j=>cases j <;> first | rfl | exact False.elim (hj .word rfl)
def trialPrice (k w:ℕ):ℕ:=FixedPower.clock w k+9*w+20
theorem trial_run (k w N x:ℕ) (hx:x<2^w) (hN:N<2^w) (h1:1<2^w) (hf:x^k<2^w):
    ∃ t≤trialPrice k w,Ticks (TM2.step (machine k)) t
      (cfg (some (.copy true (.copy .take))) none (bits w N) (bits w 1) (bits w x) [] [] [])
      (cfg (some (retireNext (decide (N≤x^k)))) none (bits w N) (bits w 1) (bits w x) [] [] (retireInc (decide (N≤x^k)))):=by
  obtain ⟨u,hu,hc⟩:=power_copy k w N x
  have hs:=prepare_count k w N x
  obtain ⟨v,hv,hp⟩:=power_run k w N x hx h1 hf
  have hcmp:=compare_run k w N x hN hf
  have hret:=retire_run k (bits w N) (bits w 1) (bits w x) (bits w (x^k)) (decide (N≤x^k)) (some (decide (N≤x^k)))
  rw [bits_length] at hret
  exact ⟨u+1+v+(4*w+4)+(w+1),by unfold trialPrice;omega,ticks_join (ticks_join (ticks_join (ticks_join hc hs) hp) hcmp) hret⟩
def scanPrice (k w:ℕ):ℕ:=trialPrice k w+2*w+5
theorem scan (k w N x target:ℕ) (hx:1≤x) (hxt:x≤target) (htN:target≤N)
    (hN:N<2^w) (h1:1<2^w) (hf:N^k<2^w)
    (hfit:N≤target^k) (hprev:∀j<target,j^k<N):
    ∃ t≤(target-x+1)*scanPrice k w,
      Ticks (TM2.step (machine k)) t
        (cfg (some (.copy true (.copy .take))) none (bits w N) (bits w 1) (bits w x) [] [] [])
        (cfg (some .done) none (bits w N) (bits w 1) (bits w target) [] [] []) :=by
  induction hdiff:target-x generalizing x with
  | zero=>
    have hx':x=target:=by omega
    subst x
    obtain ⟨t,ht,h⟩:=trial_run k w N target (by omega) hN h1 ((Nat.pow_le_pow_left htN _).trans_lt hf)
    refine ⟨t,by simp [scanPrice];omega,?_⟩
    simpa [hfit,retireNext,retireInc] using h
  | succ j ih=>
    have hlt:x<target:=by omega
    have hnot:=Nat.not_le.mpr (hprev x hlt)
    obtain ⟨t,ht,h⟩:=trial_run k w N x (by omega) hN h1 ((Nat.pow_le_pow_left (show x≤N by omega) _).trans_lt hf)
    have hi:=increment_run k w N x (by omega)
    have h' := h
    simp [hnot,retireNext,retireInc] at h'
    obtain ⟨u,hu,hm⟩:=ih (x+1) (by omega) (by omega) (by omega)
    refine ⟨t+(2*w+5)+u,?_ ,ticks_join (ticks_join h' hi) hm⟩
    rw [Nat.add_mul,Nat.one_mul]
    unfold scanPrice at hu ⊢;omega
theorem encoded_root (k w N:ℕ) (hk:0<k) (hN:0<N) (hNw:N<2^w) (h1:1<2^w) (hf:N^k<2^w):
    ∃ t≤2*w+5+N*scanPrice k w+1,
      Ticks (TM2.step (machine k)) t
        (cfg (some (.copy false (.copy .take))) none (bits w N) (bits w 1) [] [] [] [])
        (cfg none none (bits w N) (bits w 1) (bits w (ceilRoot k N)) [] [] []):=by
  obtain ⟨hlo,hhi,hroot,hprev⟩:=ceilRoot_spec k N hk hN
  obtain ⟨t,ht,hc⟩:=initial_copy k w N
  obtain ⟨u,hu,hs⟩:=scan k w N 1 (ceilRoot k N) (by omega) hlo hhi hNw h1 hf hroot hprev
  have he:ceilRoot k N-1+1=ceilRoot k N:=by omega
  rw [he] at hu
  have hU:=hu.trans (Nat.mul_le_mul_right (scanPrice k w) hhi)
  exact ⟨t+u+1,by omega,ticks_join (ticks_join hc hs) (ticks_one rfl)⟩
end SharpSparseBases.Algorithm.Binary.GridRootMachine
