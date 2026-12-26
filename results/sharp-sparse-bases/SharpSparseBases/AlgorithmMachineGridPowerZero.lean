module
public import SharpSparseBases.AlgorithmMachineFixedPower
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FixedPower
open Turing ConditionalTM2
theorem rounds_general (w x y n:ℕ) (hy:y<2^w) (hfit:∀j≤n,x*y^j<2^w):
    ∃ t≤n*roundClock w,Ticks (TM2.step machine) t
      (cfg (some .next) none (bits w x).reverse (bits w y) [] (List.replicate n false) [])
      (cfg (some .next) none (bits w (x*y^n)).reverse (bits w y) [] [] []):=by
  induction n generalizing x with
  | zero=>exact ⟨0,by simp,by simpa [pow_zero] using (Ticks.nil (cfg (some .next) none (bits w x).reverse (bits w y) [] [] []))⟩
  | succ n ih=>
    have hx:x<2^w:=by simpa using hfit 0 (by omega)
    have hxy:x*y<2^w:=by simpa using hfit 1 (by omega)
    obtain ⟨a,ha,h1⟩:=oneRound w x y hx hy hxy false (List.replicate n false)
    obtain ⟨b,hb,h2⟩:=ih (x*y) (by intro j hj;simpa [pow_succ',Nat.mul_assoc] using hfit (j+1) (by omega))
    refine ⟨a+b,by rw [Nat.succ_mul];omega,?_⟩
    simpa [List.replicate_succ,pow_succ',Nat.mul_assoc] using ticks_join h1 h2
theorem encoded_power_general (w x y n:ℕ) (hy:y<2^w) (hfit:∀j≤n,x*y^j<2^w):
    ∃ t≤clock w n,Ticks (TM2.step machine) t (input w x y n) (output w (x*y^n) y):=by
  have h1:=initialRun [] (bits w y) (List.replicate n false) (bits w x) none
  simp only [List.append_nil,bits_length] at h1
  obtain ⟨t,ht,h2⟩:=rounds_general w x y n hy hfit
  have hstep:TM2.step machine (cfg (some .next) none (bits w (x*y^n)).reverse (bits w y) [] [] [])=
      some (cfg (some .finish) none (bits w (x*y^n)).reverse (bits w y) [] [] []) :=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,count,go]
  have h3:=ticks_one hstep
  have h4:=finishRun (bits w (x*y^n)).reverse (bits w y) [] none
  simp only [List.append_nil,List.length_reverse,bits_length,List.reverse_reverse] at h4
  exact ⟨w+1+t+1+(w+2),by unfold clock;omega,ticks_join (ticks_join (ticks_join h1 h2) h3) h4⟩
theorem encoded_pure_power (w y n:ℕ) (hy:y<2^w) (h1:1<2^w) (hfit:y^n<2^w):
    ∃ t≤clock w n,Ticks (TM2.step machine) t (input w 1 y n) (output w (y^n) y):=by
  rw [←Nat.one_mul (y^n)]
  apply encoded_power_general w 1 y n hy
  intro j hj
  simp only [Nat.one_mul]
  by_cases h:y=0
  · subst y;cases j <;> simp_all
  · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) hj).trans_lt hfit
end SharpSparseBases.Algorithm.Binary.FixedPower
