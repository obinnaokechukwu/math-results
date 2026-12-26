module
public import SharpSparseBases.AlgorithmMachineLocalOdometer
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalOdometer
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)

def advanceFrom {K:ℕ} (i:Fin K) (L H:Banks K) : Bool×Banks K×Banks K :=
  match H i with
  | x::xs=>(false,Function.update L i (x::L i),Function.update H i xs)
  | []=>
    let L':=Function.update L i []
    let H':=Function.update H i (L i).reverse
    if h:i.val+1<K then advanceFrom ⟨i.val+1,h⟩ L' H' else (true,L',H')
termination_by K-i.val
decreasing_by omega

def advance {K:ℕ} (L H:Banks K):Bool×Banks K×Banks K :=
  if h:0<K then advanceFrom ⟨0,h⟩ L H else (true,L,H)

theorem advanceFrom_encoded {K:ℕ} (i:Fin K) (r:Reg) (L H:Banks K) (U:ℕ)
    (hL:∀j,(L j).length≤U):
    ∃ t≤(K-i.val)*(U+2)+1,Ticks (TM2.step machine) t (cfg (.trial i) r L H)
      (haltCfg (advanceFrom i L H).1 (advanceFrom i L H).2.1 (advanceFrom i L H).2.2) := by
  classical
  unfold advanceFrom
  split
  next x xs h=>
    refine ⟨2,?_,advance_one i r L H x xs h⟩
    have hi : 1≤K-i.val:=by omega
    have hm:=Nat.mul_le_mul_right (U+2) hi
    omega
  next h=>
    let L':=Function.update L i []
    let H':=Function.update H i (L i).reverse
    have hc:=carry_one i r L H h
    by_cases hi:i.val+1<K
    · have he:nextPhase i=.trial ⟨i.val+1,hi⟩:=by simp [nextPhase,hi]
      rw [he] at hc
      have hL':∀j,(L' j).length≤U:=by
        intro j
        by_cases hj:j=i <;> simp [L',hj,hL]
      obtain ⟨t,ht,hr⟩:=advanceFrom_encoded ⟨i.val+1,hi⟩ none L' H' U hL'
      change t≤(K-(i.val+1))*(U+2)+1 at ht
      have hm : K-i.val=(K-(i.val+1))+1:=by omega
      have hh:=hL i
      refine ⟨(L i).length+2+t,?_,?_⟩
      · rw [hm,Nat.add_mul,Nat.one_mul]
        exact (Nat.add_le_add (Nat.add_le_add_right hh 2) ht).trans_eq (by omega)
      · rw [dite_eq_left hi]
        exact ticks_join hc hr
    · have he:nextPhase i=.done true:=by simp [nextPhase,hi]
      rw [he] at hc
      have hi':K-i.val=1:=by omega
      refine ⟨(L i).length+3,?_,?_⟩
      · rw [hi',Nat.one_mul]
        have hh:=hL i
        omega
      · rw [dite_eq_right hi]
        have hh:=ticks_join hc (ticks_one (finish true none L' H'))
        convert hh using 1
termination_by K-i.val
decreasing_by omega

theorem advance_encoded {K:ℕ} (r:Reg) (L H:Banks K) (U:ℕ) (hL:∀j,(L j).length≤U):
    ∃ t≤K*(U+2)+1,Ticks (TM2.step machine) t (cfg (firstPhase K) r L H)
      (haltCfg (advance L H).1 (advance L H).2.1 (advance L H).2.2) := by
  by_cases h:0<K
  · simp only [firstPhase,advance,dite_eq_left h]
    have hh:=advanceFrom_encoded ⟨0,h⟩ r L H U hL
    simpa using hh
  · have he:K=0:=by omega
    simp only [firstPhase,advance,dite_eq_right h]
    exact ⟨1,by rw [he];simp,ticks_one (finish true r L H)⟩

end SharpSparseBases.Algorithm.Binary.LocalOdometer
