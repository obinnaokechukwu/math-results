module
public import SharpSparseBases.AlgorithmMachineUnaryTupleLoop
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryTupleLoop
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
private theorem prod_bound (s:List ℕ) (U:ℕ) (h:∀ x∈s,x≤U):s.prod≤U^s.length:=by
  induction s with
  | nil=>simp
  | cons x s ih=>
    simp only [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun x hx=>h x (by simp [hx])))
theorem capacity_bound {K:ℕ} (rad:Fin K→ℕ) (hr:∀ i,0<rad i) (U:ℕ) (hU:∀ i,rad i≤U):
    LocalOdometer.capacity (LocalOdometer.initialState rad)≤U^K:=by
  rw [LocalOdometer.initial_capacity rad hr]
  have h:=prod_bound (List.ofFn rad) U (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hU i)
  simpa using h
def bound (K U:ℕ):ℕ:=U^K*stepBound K U+1
theorem encoded_polynomial {K:ℕ} (hK:0<K) (rad:Fin K→ℕ) (hr:∀i,0<rad i) (U:ℕ)
    (hU:∀i,rad i≤U) (out:List Bool):
    let Cn:=LocalOdometer.capacity (LocalOdometer.initialState rad)
    let f:=fun m=>UnaryTupleEmit.payload (LocalOdometer.iterate (LocalOdometer.initialState rad) m).1
    ∃ t≤bound K U,Ticks (TM2.step machine) t (input rad out)
      (cfg none none (LocalOdometer.iterate (LocalOdometer.initialState rad) Cn) (emitN f 0 Cn out)):=by
  intro Cn f
  obtain ⟨t,ht,h⟩:=encoded hK rad hr U hU out
  exact ⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (capacity_bound rad hr U hU)) _),h⟩
private theorem stmt_support {K:ℕ} (q:Stmt K):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
theorem finite_support (K:ℕ):∃ S,TM1.Supports (tr (@machine K)) S:=by
  have h:TM2.Supports (@machine K) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
theorem input_bound {K:ℕ} (rad:Fin K→ℕ) (U:ℕ) (hU:∀i,rad i≤U) (out:List Bool):
    Bounded (input rad out).stk (U+out.length):=by
  intro k
  cases k with
  | out=>change out.length≤_;omega
  | work=>exact Nat.zero_le _
  | od k=>cases k with
    | lo j=>exact Nat.zero_le _
    | hi j=>change (List.replicate (rad j-1) false).length≤_;simp;have h:=hU j;omega
def ordinaryBound (K U L:ℕ):ℕ:=let t:=bound K U;t*(1+3*(2*(L+t*3)+3))
theorem encoded_one_tape_related {K:ℕ} (hK:0<K) (rad:Fin K→ℕ) (hr:∀i,0<rad i) (U:ℕ)
    (hU:∀i,rad i≤U) (out:List Bool) (z:TapeCfg (@Alphabet K) (Phase K) Register)
    (hz:TrCfg (input rad out) z):
    let Cn:=LocalOdometer.capacity (LocalOdometer.initialState rad)
    let f:=fun m=>UnaryTupleEmit.payload (LocalOdometer.iterate (LocalOdometer.initialState rad) m).1
    ∃ z',∃ t≤ordinaryBound K U (U+out.length),
      TrCfg (cfg none none (LocalOdometer.iterate (LocalOdometer.initialState rad) Cn) (emitN f 0 Cn out)) z' ∧
        Ticks (TM1.step (tr (@machine K))) t z z' :=by
  intro Cn f
  obtain ⟨n,hn,h⟩:=encoded_polynomial hK rad hr U hU out
  obtain ⟨z',t,ht,hr',hs⟩:=translate_run (@machine K) h hz _ 3 (input_bound rad U hU out) stack_calls
  exact ⟨z',t,ht.trans (by unfold ordinaryBound;dsimp only;gcongr),hr',hs⟩
end SharpSparseBases.Algorithm.Binary.UnaryTupleLoop
